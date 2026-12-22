module

public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quasimatrices in Hilbert Spaces

Foundational numerical analysis infrastructure for column-indexed quasimatrices `U : ι → H` in
real inner product spaces (Trefethen's quasimatrix calculus for reduced-order modeling, POD, and
dynamical low-rank approximation):

1. **Cross-Gram inner product**: `quasimatrixInner` ($U^{\mathsf{T}} V$), transpose symmetry,
   bilinearity, self-Gram symmetry/Hermiticity/quadratic-form/PSD, orthonormality ($U^{\mathsf{T}} U
   = I$) and linear-independence ($U^{\mathsf{T}} U$ PD / $\det \neq 0$) characterizations,
   Sirovich correlation matrix bridge, and Euclidean realization `euclideanQuasimatrix`.
2. **Vector pairing and linear synthesis**: `quasimatrixVecInner` ($U^{\mathsf{T}} v$) and
   `quasimatrixMulVec` ($U b$), bilinearity, basis extraction, Euclidean bridges, adjointness
   $\langle U b, v \rangle = b \cdot (U^{\mathsf{T}} v)$, isometric synthesis $\|U b\|^2 = b \cdot
   b$, and POD projection factorization $\Pi^d(U) v = U (U^{\mathsf{T}} v)$.
3. **Right matrix action**: `quasimatrixMul` ($U A$), module and associativity laws $(U A) B = U (A
   B)$, vector compatibility, cross-Gram equivariance, commutation with $\mathbb{R}$-linear maps,
   Euclidean realization, orthonormality preservation, and POD subspace/projection invariance.
4. **Frobenius norm and POD Pythagorean decomposition**: `quasimatrixFrobNormSq` and
   `quasimatrixFrobNorm` ($\|U\|_{\mathrm{F}}$), Gram-trace identity, polarization, trace
   Cauchy–Schwarz and triangle inequalities, orthonormal/co-isometric norm identities, and the
   exact POD Pythagorean decomposition for $\|V - U Y^{\mathsf{T}}\|_{\mathrm{F}}^2$.
5. **Time-derivative calculus and tangential skew-symmetry**: product rules
   `hasDerivAt_quasimatrixMul` and `hasDerivAt_quasimatrixInner`, tangential skew-symmetry
   $\dot{U}^{\mathsf{T}} U(t_0) + U(t_0)^{\mathsf{T}} \dot{U} = 0$ along locally orthonormal
   trajectories, and `EuclideanSpace ℝ (Fin 2)` witnesses.

## Main declarations (in `PaperLib.ReducedOrder`)

- `quasimatrixInner`, `transpose_quasimatrixInner`, `isSymm_quasimatrixInner_self`,
  `isHermitian_quasimatrixInner_self`, `dotProduct_mulVec_quasimatrixInner_self`,
  `posSemidef_quasimatrixInner_self`, `orthonormal_iff_quasimatrixInner_eq_one`,
  `orthonormal_quasimatrixInner_self`, `linearIndependent_iff_posDef_quasimatrixInner`,
  `linearIndependent_iff_det_quasimatrixInner_ne_zero`,
  `snapshotCorrelationMatrix_eq_smul_quasimatrixInner`, `euclideanQuasimatrix`,
  `quasimatrixInner_euclideanQuasimatrix`.
- `quasimatrixVecInner`, `quasimatrixVecInner_euclideanQuasimatrix`, `quasimatrixMulVec`,
  `quasimatrixMulVec_single`, `ofLp_quasimatrixMulVec_euclideanQuasimatrix`,
  `inner_quasimatrixMulVec_left`, `inner_quasimatrixMulVec_right`,
  `inner_quasimatrixMulVec_quasimatrixMulVec`, `orthonormal_norm_quasimatrixMulVec_sq`,
  `podProject_eq_quasimatrixMulVec`.
- `quasimatrixMul`, `quasimatrixMul_mul`, `quasimatrixMulVec_quasimatrixMul`,
  `quasimatrixVecInner_quasimatrixMul`, `quasimatrixInner_quasimatrixMul_left`,
  `quasimatrixInner_quasimatrixMul_right`, `comp_quasimatrixMul`,
  `quasimatrixMul_euclideanQuasimatrix`, `orthonormal_quasimatrixMul`,
  `quasimatrixMul_quasimatrixInner_apply`, `podProject_quasimatrixMul`,
  `podSubspace_quasimatrixMul_eq`.
- `quasimatrixFrobNormSq`, `quasimatrixFrobNorm`, `quasimatrixFrobNormSq_eq_trace`,
  `quasimatrixFrobNormSq_add`, `quasimatrixFrobNormSq_sub`, `abs_trace_quasimatrixInner_le`,
  `quasimatrixFrobNorm_add_le`, `quasimatrixFrobNorm_sub_le`, `abs_quasimatrixFrobNorm_sub_le`,
  `orthonormal_quasimatrixFrobNormSq`, `orthonormal_quasimatrixFrobNormSq_quasimatrixMul`,
  `orthonormal_quasimatrixFrobNormSq_quasimatrixMul_eq_sum`,
  `quasimatrixFrobNormSq_quasimatrixMul_of_mul_transpose_eq_one`,
  `orthonormal_quasimatrixFrobNormSq_sub_quasimatrixMul_transpose`,
  `orthonormal_quasimatrixFrobNormSq_sub_quasimatrixMul_quasimatrixInner`,
  `orthonormal_sum_norm_sub_podProject_sq_le_quasimatrixFrobNormSq`.
- `hasDerivAt_quasimatrixMul`, `hasDerivAt_quasimatrixInner`,
  `quasimatrixInner_add_eq_zero_of_eventually_orthonormal`,
  `transpose_quasimatrixInner_eq_neg_of_eventually_orthonormal`,
  `inner_self_deriv_eq_zero_of_eventually_orthonormal`,
  `exists_orthonormal_and_not_orthonormal_quasimatrix_fin_two`.

## References

* V. Druskin, S. Moskow, M. Zaslavsky, *ROM inversion of monostatic data lifted to full MIMO*,
  arXiv:2407.00822 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace PaperLib.ReducedOrder

/-! ### 1. Quasimatrix Cross-Gram Inner Product -/

section QuasimatrixInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι κ : Type*}

/-- The cross-Gram matrix $U^{\mathsf{T}} V \in \mathbb{R}^{\iota \times \kappa}$ of two
quasimatrices `U : ι → H` and `V : κ → H`, with entries `(Uᵀ V)_{i j} = ⟪U i, V j⟫_ℝ`. -/
def quasimatrixInner (U : ι → H) (V : κ → H) : Matrix ι κ ℝ := Matrix.of fun i j ↦ ⟪U i, V j⟫_ℝ

theorem quasimatrixInner_def (U : ι → H) (V : κ → H) :
    quasimatrixInner U V = Matrix.of fun i j ↦ ⟪U i, V j⟫_ℝ := by rfl

@[simp, grind =] theorem quasimatrixInner_apply (U : ι → H) (V : κ → H) (i : ι) (j : κ) :
    quasimatrixInner U V i j = ⟪U i, V j⟫_ℝ := by rfl

/-- Self-inner product of a quasimatrix coincides with `Matrix.gram ℝ U`. -/
theorem quasimatrixInner_self_eq_gram (U : ι → H) :
    quasimatrixInner U U = Matrix.gram ℝ U := by rfl

/-- Transposing a quasimatrix inner product swaps the two column families: `(Uᵀ V)ᵀ = Vᵀ U`. -/
@[simp, grind =] theorem transpose_quasimatrixInner (U : ι → H) (V : κ → H) :
    (quasimatrixInner U V)ᵀ = quasimatrixInner V U := by ext i j; simp [real_inner_comm]

@[simp, grind =] theorem quasimatrixInner_zero_left (V : κ → H) :
    quasimatrixInner (0 : ι → H) V = 0 := by ext i j; simp

@[simp, grind =] theorem quasimatrixInner_zero_right (U : ι → H) :
    quasimatrixInner U (0 : κ → H) = 0 := by ext i j; simp

/-- Left additivity of the quasimatrix cross-Gram inner product. -/
theorem quasimatrixInner_add_left (U₁ U₂ : ι → H) (V : κ → H) :
    quasimatrixInner (U₁ + U₂) V = quasimatrixInner U₁ V + quasimatrixInner U₂ V := by
  ext i j; simp [inner_add_left]

/-- Right additivity of the quasimatrix cross-Gram inner product. -/
theorem quasimatrixInner_add_right (U : ι → H) (V₁ V₂ : κ → H) :
    quasimatrixInner U (V₁ + V₂) = quasimatrixInner U V₁ + quasimatrixInner U V₂ := by
  ext i j; simp [inner_add_right]

@[simp, grind =] theorem quasimatrixInner_neg_left (U : ι → H) (V : κ → H) :
    quasimatrixInner (-U) V = -quasimatrixInner U V := by ext i j; simp

@[simp, grind =] theorem quasimatrixInner_neg_right (U : ι → H) (V : κ → H) :
    quasimatrixInner U (-V) = -quasimatrixInner U V := by ext i j; simp

/-- Left subtraction linearity of the quasimatrix cross-Gram inner product. -/
theorem quasimatrixInner_sub_left (U₁ U₂ : ι → H) (V : κ → H) :
    quasimatrixInner (U₁ - U₂) V = quasimatrixInner U₁ V - quasimatrixInner U₂ V := by
  ext i j; simp [inner_sub_left]

/-- Right subtraction linearity of the quasimatrix cross-Gram inner product. -/
theorem quasimatrixInner_sub_right (U : ι → H) (V₁ V₂ : κ → H) :
    quasimatrixInner U (V₁ - V₂) = quasimatrixInner U V₁ - quasimatrixInner U V₂ := by
  ext i j; simp [inner_sub_right]

@[simp, grind =] theorem quasimatrixInner_smul_left (c : ℝ) (U : ι → H) (V : κ → H) :
    quasimatrixInner (c • U) V = c • quasimatrixInner U V := by
  ext i j; simp [real_inner_smul_left]

@[simp, grind =] theorem quasimatrixInner_smul_right (c : ℝ) (U : ι → H) (V : κ → H) :
    quasimatrixInner U (c • V) = c • quasimatrixInner U V := by
  ext i j; simp [real_inner_smul_right]

/-- The self-Gram matrix `quasimatrixInner U U` is symmetric. -/
theorem isSymm_quasimatrixInner_self (U : ι → H) : (quasimatrixInner U U).IsSymm :=
  transpose_quasimatrixInner U U

/-- The self-Gram matrix `quasimatrixInner U U` is Hermitian. -/
theorem isHermitian_quasimatrixInner_self (U : ι → H) : (quasimatrixInner U U).IsHermitian :=
  Matrix.isHermitian_gram ℝ U

/-- Quadratic form identity for a finite quasimatrix Gram matrix:
`x ⬝ᵥ (quasimatrixInner U U *ᵥ x) = ‖∑ i, x i • U i‖ ^ 2`. -/
theorem dotProduct_mulVec_quasimatrixInner_self [Fintype ι] (U : ι → H) (x : ι → ℝ) :
    x ⬝ᵥ (quasimatrixInner U U *ᵥ x) = ‖∑ i : ι, x i • U i‖ ^ 2 := by
  rw [quasimatrixInner_self_eq_gram, ← real_inner_self_eq_norm_sq]
  simpa using Matrix.star_dotProduct_gram_mulVec U x x

private lemma finsupp_quadForm_quasimatrixInner_self (U : ι → H) (x : ι →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * quasimatrixInner U U i j * xj) =
      ‖Finsupp.linearCombination ℝ U x‖ ^ 2 := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, ← real_inner_self_eq_norm_sq,
    sum_inner, inner_sum, star_trivial, quasimatrixInner_apply, real_inner_smul_left,
    real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_comm (U j)]; ring

/-- The self-Gram matrix `quasimatrixInner U U` is positive semidefinite for any index type `ι`. -/
theorem posSemidef_quasimatrixInner_self (U : ι → H) : (quasimatrixInner U U).PosSemidef :=
  ⟨isHermitian_quasimatrixInner_self U, fun x ↦ by
    rw [finsupp_quadForm_quasimatrixInner_self]; exact sq_nonneg _⟩

/-- A family `U : ι → H` is orthonormal if and only if `quasimatrixInner U U = 1`. -/
theorem orthonormal_iff_quasimatrixInner_eq_one [DecidableEq ι] {U : ι → H} :
    Orthonormal ℝ U ↔ quasimatrixInner U U = 1 :=
  (Matrix.gram_eq_one_iff_orthonormal (𝕜 := ℝ) (v := U)).symm

/-- For an orthonormal family `U : ι → H`, the self-Gram matrix equals the identity matrix `1`. -/
theorem orthonormal_quasimatrixInner_self [DecidableEq ι] {U : ι → H}
    (hU : Orthonormal ℝ U) : quasimatrixInner U U = 1 :=
  orthonormal_iff_quasimatrixInner_eq_one.mp hU

/-- A family `U : ι → H` is linearly independent over `ℝ` if and only if its Gram matrix
`quasimatrixInner U U` is positive definite. -/
theorem linearIndependent_iff_posDef_quasimatrixInner {U : ι → H} :
    LinearIndependent ℝ U ↔ (quasimatrixInner U U).PosDef := by
  rw [linearIndependent_iff]
  refine ⟨fun hli ↦ ⟨isHermitian_quasimatrixInner_self U, fun x hx ↦ ?_⟩, fun hpd x hx ↦ ?_⟩
  · rw [finsupp_quadForm_quasimatrixInner_self]
    exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr (mt (hli x) hx))
  · by_contra hx0
    have hpos := hpd.2 hx0
    rw [finsupp_quadForm_quasimatrixInner_self, hx, norm_zero, sq, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- For a finite family `U : ι → H`, linear independence over `ℝ` is equivalent to nonvanishing
of the Gram determinant `(quasimatrixInner U U).det ≠ 0`. -/
theorem linearIndependent_iff_det_quasimatrixInner_ne_zero [Fintype ι] [DecidableEq ι]
    {U : ι → H} : LinearIndependent ℝ U ↔ (quasimatrixInner U U).det ≠ 0 := by
  rw [quasimatrixInner_self_eq_gram, Matrix.det_gram_ne_zero_iff_linearIndependent]

/-- Bridge to Sirovich's method of snapshots: `snapshotCorrelationMatrix U` equals `(M : ℝ)⁻¹`
times the quasimatrix Gram matrix `quasimatrixInner U U`. -/
theorem snapshotCorrelationMatrix_eq_smul_quasimatrixInner {M : ℕ} (U : Fin M → H) :
    snapshotCorrelationMatrix U = (M : ℝ)⁻¹ • quasimatrixInner U U := by
  ext i j; simp [snapshotCorrelationMatrix_apply]

end QuasimatrixInner

section EuclideanQuasimatrix

variable {ι κ : Type*}

/-- Discrete Euclidean quasimatrix in `EuclideanSpace ℝ (Fin n)` formed from the columns of a
matrix `A : Matrix (Fin n) ι ℝ`. -/
def euclideanQuasimatrix {n : ℕ} (A : Matrix (Fin n) ι ℝ) : ι → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ WithLp.toLp 2 (fun x ↦ A x i)

theorem euclideanQuasimatrix_def {n : ℕ} (A : Matrix (Fin n) ι ℝ) :
    euclideanQuasimatrix A = fun i ↦ WithLp.toLp 2 (fun x ↦ A x i) := by rfl

@[simp, grind =] theorem euclideanQuasimatrix_apply {n : ℕ} (A : Matrix (Fin n) ι ℝ) (i : ι)
    (x : Fin n) : euclideanQuasimatrix A i x = A x i := by rfl

@[simp, grind =] theorem ofLp_euclideanQuasimatrix {n : ℕ} (A : Matrix (Fin n) ι ℝ) (i : ι) :
    (euclideanQuasimatrix A i).ofLp = fun x ↦ A x i := by rfl

/-- The quasimatrix cross-Gram inner product of two Euclidean quasimatrices coincides with the
ordinary matrix product `Aᵀ * B`. -/
@[simp, grind =] theorem quasimatrixInner_euclideanQuasimatrix {n : ℕ} (A : Matrix (Fin n) ι ℝ)
    (B : Matrix (Fin n) κ ℝ) :
    quasimatrixInner (euclideanQuasimatrix A) (euclideanQuasimatrix B) = Aᵀ * B := by
  ext i j; simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

end EuclideanQuasimatrix

/-! ### 2. Quasimatrix–Vector Inner Product and Linear Combination -/

section QuasimatrixVecInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

/-- Quasimatrix–vector inner product `Uᵀ v : ι → ℝ` with coordinates `(Uᵀ v)_i = ⟪U i, v⟫_ℝ`. -/
def quasimatrixVecInner (U : ι → H) (v : H) : ι → ℝ := fun i ↦ ⟪U i, v⟫_ℝ

theorem quasimatrixVecInner_def (U : ι → H) (v : H) :
    quasimatrixVecInner U v = fun i ↦ ⟪U i, v⟫_ℝ := by rfl

@[simp, grind =] theorem quasimatrixVecInner_apply (U : ι → H) (v : H) (i : ι) :
    quasimatrixVecInner U v i = ⟪U i, v⟫_ℝ := by rfl

@[simp, grind =] theorem quasimatrixVecInner_zero_left (v : H) :
    quasimatrixVecInner (0 : ι → H) v = 0 := by ext i; simp

@[simp, grind =] theorem quasimatrixVecInner_zero_right (U : ι → H) :
    quasimatrixVecInner U 0 = 0 := by ext i; simp

/-- Left additivity of `quasimatrixVecInner`. -/
theorem quasimatrixVecInner_add_left (U₁ U₂ : ι → H) (v : H) :
    quasimatrixVecInner (U₁ + U₂) v = quasimatrixVecInner U₁ v + quasimatrixVecInner U₂ v := by
  ext i; simp [inner_add_left]

/-- Right additivity of `quasimatrixVecInner`. -/
theorem quasimatrixVecInner_add_right (U : ι → H) (v₁ v₂ : H) :
    quasimatrixVecInner U (v₁ + v₂) = quasimatrixVecInner U v₁ + quasimatrixVecInner U v₂ := by
  ext i; simp [inner_add_right]

@[simp, grind =] theorem quasimatrixVecInner_neg_left (U : ι → H) (v : H) :
    quasimatrixVecInner (-U) v = -quasimatrixVecInner U v := by ext i; simp

@[simp, grind =] theorem quasimatrixVecInner_neg_right (U : ι → H) (v : H) :
    quasimatrixVecInner U (-v) = -quasimatrixVecInner U v := by ext i; simp

/-- Left subtraction linearity of `quasimatrixVecInner`. -/
theorem quasimatrixVecInner_sub_left (U₁ U₂ : ι → H) (v : H) :
    quasimatrixVecInner (U₁ - U₂) v = quasimatrixVecInner U₁ v - quasimatrixVecInner U₂ v := by
  ext i; simp [inner_sub_left]

/-- Right subtraction linearity of `quasimatrixVecInner`. -/
theorem quasimatrixVecInner_sub_right (U : ι → H) (v₁ v₂ : H) :
    quasimatrixVecInner U (v₁ - v₂) = quasimatrixVecInner U v₁ - quasimatrixVecInner U v₂ := by
  ext i; simp [inner_sub_right]

@[simp, grind =] theorem quasimatrixVecInner_smul_left (c : ℝ) (U : ι → H) (v : H) :
    quasimatrixVecInner (c • U) v = c • quasimatrixVecInner U v := by
  ext i; simp [real_inner_smul_left]

@[simp, grind =] theorem quasimatrixVecInner_smul_right (c : ℝ) (U : ι → H) (v : H) :
    quasimatrixVecInner U (c • v) = c • quasimatrixVecInner U v := by
  ext i; simp [real_inner_smul_right]

/-- For a Euclidean quasimatrix `euclideanQuasimatrix A`, the vector inner product coincides with
`Aᵀ *ᵥ v.ofLp`. -/
@[simp, grind =] theorem quasimatrixVecInner_euclideanQuasimatrix {n : ℕ}
    (A : Matrix (Fin n) ι ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    quasimatrixVecInner (euclideanQuasimatrix A) v = Aᵀ *ᵥ v.ofLp := by
  ext i; simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

end QuasimatrixVecInner

section QuasimatrixMulVecModule

variable {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*} [Fintype ι]

/-- Linear synthesis `U b = ∑ i, b i • U i` of the columns of a finite quasimatrix `U : ι → H`
with coefficient vector `b : ι → ℝ`. -/
def quasimatrixMulVec (U : ι → H) (b : ι → ℝ) : H := ∑ i : ι, b i • U i

theorem quasimatrixMulVec_def (U : ι → H) (b : ι → ℝ) :
    quasimatrixMulVec U b = ∑ i : ι, b i • U i := by rfl

@[simp, grind =] theorem quasimatrixMulVec_zero_left (b : ι → ℝ) :
    quasimatrixMulVec (0 : ι → H) b = 0 := by simp [quasimatrixMulVec_def]

@[simp, grind =] theorem quasimatrixMulVec_zero_right (U : ι → H) :
    quasimatrixMulVec U 0 = 0 := by simp [quasimatrixMulVec_def]

/-- Left additivity of `quasimatrixMulVec`. -/
theorem quasimatrixMulVec_add_left (U₁ U₂ : ι → H) (b : ι → ℝ) :
    quasimatrixMulVec (U₁ + U₂) b = quasimatrixMulVec U₁ b + quasimatrixMulVec U₂ b := by
  simp only [quasimatrixMulVec_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Right additivity of `quasimatrixMulVec`. -/
theorem quasimatrixMulVec_add_right (U : ι → H) (b₁ b₂ : ι → ℝ) :
    quasimatrixMulVec U (b₁ + b₂) = quasimatrixMulVec U b₁ + quasimatrixMulVec U b₂ := by
  simp only [quasimatrixMulVec_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

@[simp, grind =] theorem quasimatrixMulVec_smul_left (c : ℝ) (U : ι → H) (b : ι → ℝ) :
    quasimatrixMulVec (c • U) b = c • quasimatrixMulVec U b := by
  simp only [quasimatrixMulVec_def, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]

@[simp, grind =] theorem quasimatrixMulVec_smul_right (c : ℝ) (U : ι → H) (b : ι → ℝ) :
    quasimatrixMulVec U (c • b) = c • quasimatrixMulVec U b := by
  simp only [quasimatrixMulVec_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Applying `quasimatrixMulVec U` to `Pi.single i c` extracts `c • U i`. -/
@[simp, grind =] theorem quasimatrixMulVec_single [DecidableEq ι] (U : ι → H) (i : ι) (c : ℝ) :
    quasimatrixMulVec U (Pi.single i c) = c • U i := by
  rw [quasimatrixMulVec_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end QuasimatrixMulVecModule

section QuasimatrixMulVecGroup

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {ι : Type*} [Fintype ι]

@[simp, grind =] theorem quasimatrixMulVec_neg_left (U : ι → H) (b : ι → ℝ) :
    quasimatrixMulVec (-U) b = -quasimatrixMulVec U b := by
  simp only [quasimatrixMulVec_def, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

@[simp, grind =] theorem quasimatrixMulVec_neg_right (U : ι → H) (b : ι → ℝ) :
    quasimatrixMulVec U (-b) = -quasimatrixMulVec U b := by
  simp only [quasimatrixMulVec_def, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- Left subtraction linearity of `quasimatrixMulVec`. -/
theorem quasimatrixMulVec_sub_left (U₁ U₂ : ι → H) (b : ι → ℝ) :
    quasimatrixMulVec (U₁ - U₂) b = quasimatrixMulVec U₁ b - quasimatrixMulVec U₂ b := by
  simp only [quasimatrixMulVec_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `quasimatrixMulVec`. -/
theorem quasimatrixMulVec_sub_right (U : ι → H) (b₁ b₂ : ι → ℝ) :
    quasimatrixMulVec U (b₁ - b₂) = quasimatrixMulVec U b₁ - quasimatrixMulVec U b₂ := by
  simp only [quasimatrixMulVec_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

end QuasimatrixMulVecGroup

section QuasimatrixMulVecInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι κ : Type*} [Fintype ι]

/-- Underlying coordinate vector of `quasimatrixMulVec (euclideanQuasimatrix A) b` is `A *ᵥ b`. -/
@[simp, grind =] theorem ofLp_quasimatrixMulVec_euclideanQuasimatrix {n : ℕ}
    (A : Matrix (Fin n) ι ℝ) (b : ι → ℝ) :
    (quasimatrixMulVec (euclideanQuasimatrix A) b).ofLp = A *ᵥ b := by
  ext x; simp [quasimatrixMulVec_def, Matrix.mulVec, dotProduct, mul_comm]

/-- Euclidean realization of `quasimatrixMulVec`: synthesis with `euclideanQuasimatrix A` equals
`WithLp.toLp 2 (A *ᵥ b)`. -/
theorem quasimatrixMulVec_euclideanQuasimatrix {n : ℕ} (A : Matrix (Fin n) ι ℝ) (b : ι → ℝ) :
    quasimatrixMulVec (euclideanQuasimatrix A) b = WithLp.toLp 2 (A *ᵥ b) := by
  ext x; exact congr_fun (ofLp_quasimatrixMulVec_euclideanQuasimatrix A b) x

/-- Hilbert-space adjointness on the left: `⟪quasimatrixMulVec U b, v⟫_ℝ = b ⬝ᵥ (Uᵀ v)`. -/
theorem inner_quasimatrixMulVec_left (U : ι → H) (b : ι → ℝ) (v : H) :
    ⟪quasimatrixMulVec U b, v⟫_ℝ = b ⬝ᵥ quasimatrixVecInner U v := by
  simp only [quasimatrixMulVec_def, sum_inner, real_inner_smul_left, dotProduct,
    quasimatrixVecInner_apply]

/-- Hilbert-space adjointness on the right: `⟪v, quasimatrixMulVec U b⟫_ℝ = (Uᵀ v) ⬝ᵥ b`. -/
theorem inner_quasimatrixMulVec_right (v : H) (U : ι → H) (b : ι → ℝ) :
    ⟪v, quasimatrixMulVec U b⟫_ℝ = quasimatrixVecInner U v ⬝ᵥ b := by
  rw [real_inner_comm, inner_quasimatrixMulVec_left, dotProduct_comm]

/-- Inner product of two quasimatrix linear syntheses via the cross-Gram matrix:
`⟪U a, V b⟫_ℝ = a ⬝ᵥ (quasimatrixInner U V *ᵥ b)`. -/
theorem inner_quasimatrixMulVec_quasimatrixMulVec [Fintype κ] (U : ι → H) (V : κ → H)
    (a : ι → ℝ) (b : κ → ℝ) :
    ⟪quasimatrixMulVec U a, quasimatrixMulVec V b⟫_ℝ =
      a ⬝ᵥ (quasimatrixInner U V *ᵥ b) := by
  rw [inner_quasimatrixMulVec_left]; congr 1; ext i
  simp only [quasimatrixVecInner_apply, quasimatrixMulVec_def, inner_sum, real_inner_smul_right,
    Matrix.mulVec, dotProduct, quasimatrixInner_apply, mul_comm]

/-- Isometric synthesis identity for an orthonormal quasimatrix `U`:
`‖quasimatrixMulVec U b‖ ^ 2 = b ⬝ᵥ b`. -/
theorem orthonormal_norm_quasimatrixMulVec_sq {U : ι → H} (hU : Orthonormal ℝ U)
    (b : ι → ℝ) : ‖quasimatrixMulVec U b‖ ^ 2 = b ⬝ᵥ b := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_quasimatrixMulVec_quasimatrixMulVec,
    orthonormal_quasimatrixInner_self hU, Matrix.one_mulVec]

/-- Factorization of the $d$-mode POD projection as synthesis after analysis:
`podProject U v = quasimatrixMulVec U (quasimatrixVecInner U v)`. -/
theorem podProject_eq_quasimatrixMulVec {d : ℕ} (U : Fin d → H) (v : H) :
    podProject U v = quasimatrixMulVec U (quasimatrixVecInner U v) := by
  rw [podProject_def, quasimatrixMulVec_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [quasimatrixVecInner_apply, real_inner_comm]

end QuasimatrixMulVecInner

/-! ### 3. Quasimatrix–Matrix Right Multiplication -/

section QuasimatrixMulModule

variable {H H' : Type*} [AddCommMonoid H] [Module ℝ H] [AddCommMonoid H'] [Module ℝ H']
variable {ι κ μ : Type*} [Fintype ι]

/-- Right multiplication `U A : κ → H` of a finite quasimatrix `U : ι → H` by a real matrix
`A : Matrix ι κ ℝ`, with columns `(U A)_j = ∑ i, A i j • U i`. -/
def quasimatrixMul (U : ι → H) (A : Matrix ι κ ℝ) : κ → H := fun j ↦ ∑ i : ι, A i j • U i

theorem quasimatrixMul_def (U : ι → H) (A : Matrix ι κ ℝ) :
    quasimatrixMul U A = fun j ↦ ∑ i : ι, A i j • U i := by rfl

@[simp, grind =] theorem quasimatrixMul_apply (U : ι → H) (A : Matrix ι κ ℝ) (j : κ) :
    quasimatrixMul U A j = ∑ i : ι, A i j • U i := by rfl

/-- Columnwise identification of `quasimatrixMul U A` with `quasimatrixMulVec U`. -/
theorem quasimatrixMul_eq_quasimatrixMulVec (U : ι → H) (A : Matrix ι κ ℝ) :
    quasimatrixMul U A = fun j ↦ quasimatrixMulVec U (fun i ↦ A i j) := by rfl

@[simp, grind =] theorem quasimatrixMul_one [DecidableEq ι] (U : ι → H) :
    quasimatrixMul U (1 : Matrix ι ι ℝ) = U := by
  ext j; rw [quasimatrixMul_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Matrix.one_apply_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp, grind =] theorem quasimatrixMul_zero (U : ι → H) :
    quasimatrixMul U (0 : Matrix ι κ ℝ) = 0 := by ext j; simp

@[simp, grind =] theorem zero_quasimatrixMul (A : Matrix ι κ ℝ) :
    quasimatrixMul (0 : ι → H) A = 0 := by ext j; simp

/-- Right additivity of `quasimatrixMul` in the matrix argument. -/
theorem quasimatrixMul_add (U : ι → H) (A B : Matrix ι κ ℝ) :
    quasimatrixMul U (A + B) = quasimatrixMul U A + quasimatrixMul U B := by
  ext j; simp only [quasimatrixMul_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib,
    Pi.add_apply]

/-- Left additivity of `quasimatrixMul` in the quasimatrix argument. -/
theorem add_quasimatrixMul (U₁ U₂ : ι → H) (A : Matrix ι κ ℝ) :
    quasimatrixMul (U₁ + U₂) A = quasimatrixMul U₁ A + quasimatrixMul U₂ A := by
  ext j; simp only [quasimatrixMul_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem quasimatrixMul_smul (U : ι → H) (c : ℝ) (A : Matrix ι κ ℝ) :
    quasimatrixMul U (c • A) = c • quasimatrixMul U A := by
  ext j; simp only [quasimatrixMul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum, Pi.smul_apply]

@[simp, grind =] theorem smul_quasimatrixMul (c : ℝ) (U : ι → H) (A : Matrix ι κ ℝ) :
    quasimatrixMul (c • U) A = c • quasimatrixMul U A := by
  ext j; simp only [quasimatrixMul_apply, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]

/-- Associativity of right matrix multiplication on quasimatrices:
`quasimatrixMul (quasimatrixMul U A) B = quasimatrixMul U (A * B)`. -/
theorem quasimatrixMul_mul [Fintype κ] (U : ι → H) (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    quasimatrixMul (quasimatrixMul U A) B = quasimatrixMul U (A * B) := by
  ext m; simp only [quasimatrixMul_apply, Finset.smul_sum, smul_smul, Matrix.mul_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

/-- Compatibility between `quasimatrixMulVec` and `quasimatrixMul`:
`quasimatrixMulVec (quasimatrixMul U A) b = quasimatrixMulVec U (A *ᵥ b)`. -/
theorem quasimatrixMulVec_quasimatrixMul [Fintype κ] (U : ι → H) (A : Matrix ι κ ℝ)
    (b : κ → ℝ) :
    quasimatrixMulVec (quasimatrixMul U A) b = quasimatrixMulVec U (A *ᵥ b) := by
  simp only [quasimatrixMulVec_def, quasimatrixMul_apply, Finset.smul_sum, smul_smul,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

/-- Every `ℝ`-linear map `L : H →ₗ[ℝ] H'` commutes with right matrix multiplication:
`L ∘ quasimatrixMul U A = quasimatrixMul (L ∘ U) A`. -/
theorem comp_quasimatrixMul (L : H →ₗ[ℝ] H') (U : ι → H) (A : Matrix ι κ ℝ) :
    L ∘ quasimatrixMul U A = quasimatrixMul (L ∘ U) A := by
  ext j; simp [Function.comp_apply, quasimatrixMul_apply, map_sum, map_smul]

end QuasimatrixMulModule

section QuasimatrixMulGroup

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {ι κ : Type*} [Fintype ι]

/-- Right subtraction linearity of `quasimatrixMul` in the matrix argument. -/
theorem quasimatrixMul_sub (U : ι → H) (A B : Matrix ι κ ℝ) :
    quasimatrixMul U (A - B) = quasimatrixMul U A - quasimatrixMul U B := by
  ext j; simp only [quasimatrixMul_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib,
    Pi.sub_apply]

/-- Left subtraction linearity of `quasimatrixMul` in the quasimatrix argument. -/
theorem sub_quasimatrixMul (U₁ U₂ : ι → H) (A : Matrix ι κ ℝ) :
    quasimatrixMul (U₁ - U₂) A = quasimatrixMul U₁ A - quasimatrixMul U₂ A := by
  ext j; simp only [quasimatrixMul_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

@[simp, grind =] theorem quasimatrixMul_neg (U : ι → H) (A : Matrix ι κ ℝ) :
    quasimatrixMul U (-A) = -quasimatrixMul U A := by
  ext j; simp only [quasimatrixMul_apply, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib,
    Pi.neg_apply]

@[simp, grind =] theorem neg_quasimatrixMul (U : ι → H) (A : Matrix ι κ ℝ) :
    quasimatrixMul (-U) A = -quasimatrixMul U A := by
  ext j; simp only [quasimatrixMul_apply, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

end QuasimatrixMulGroup

section QuasimatrixMulInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι κ μ : Type*}

/-- Compatibility of `quasimatrixVecInner` with right matrix multiplication:
`(U A)ᵀ v = Aᵀ *ᵥ (Uᵀ v)`. -/
theorem quasimatrixVecInner_quasimatrixMul [Fintype ι] (U : ι → H) (A : Matrix ι κ ℝ) (v : H) :
    quasimatrixVecInner (quasimatrixMul U A) v = Aᵀ *ᵥ quasimatrixVecInner U v := by
  ext j; simp [quasimatrixVecInner_apply, quasimatrixMul_apply, sum_inner, real_inner_smul_left,
    Matrix.mulVec, dotProduct]

/-- Left cross-Gram equivariance: `(U A)ᵀ V = Aᵀ * (Uᵀ V)`. -/
@[simp, grind =] theorem quasimatrixInner_quasimatrixMul_left [Fintype ι] (U : ι → H)
    (A : Matrix ι μ ℝ) (V : κ → H) :
    quasimatrixInner (quasimatrixMul U A) V = Aᵀ * quasimatrixInner U V := by
  ext i j; simp [quasimatrixInner_apply, quasimatrixMul_apply, sum_inner, real_inner_smul_left,
    Matrix.mul_apply]

/-- Right cross-Gram equivariance: `Uᵀ (V B) = (Uᵀ V) * B`. -/
@[simp, grind =] theorem quasimatrixInner_quasimatrixMul_right [Fintype κ] (U : ι → H)
    (V : κ → H) (B : Matrix κ μ ℝ) :
    quasimatrixInner U (quasimatrixMul V B) = quasimatrixInner U V * B := by
  ext i j; simp only [quasimatrixInner_apply, quasimatrixMul_apply, inner_sum,
    real_inner_smul_right, Matrix.mul_apply, mul_comm]

/-- Right multiplication of a Euclidean quasimatrix `euclideanQuasimatrix A` by `B` realizes the
Euclidean quasimatrix of the matrix product `A * B`. -/
@[simp, grind =] theorem quasimatrixMul_euclideanQuasimatrix [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) ι ℝ) (B : Matrix ι κ ℝ) :
    quasimatrixMul (euclideanQuasimatrix A) B = euclideanQuasimatrix (A * B) := by
  ext j x; simp [quasimatrixMul_apply, Matrix.mul_apply, mul_comm]

/-- Right multiplication of an orthonormal quasimatrix `U` by a matrix `R` with orthonormal
columns (`Rᵀ * R = 1`) preserves orthonormality in `H`. -/
theorem orthonormal_quasimatrixMul [Fintype ι] [DecidableEq κ] {U : ι → H}
    (hU : Orthonormal ℝ U) {R : Matrix ι κ ℝ} (hR : Rᵀ * R = 1) :
    Orthonormal ℝ (quasimatrixMul U R) := by
  classical
  rw [orthonormal_iff_quasimatrixInner_eq_one, quasimatrixInner_quasimatrixMul_left,
    quasimatrixInner_quasimatrixMul_right, orthonormal_quasimatrixInner_self hU, Matrix.one_mul, hR]

/-- Columnwise POD projection formula: `(U (Uᵀ W))_j = podProject U (W j)`. -/
theorem quasimatrixMul_quasimatrixInner_apply {r : ℕ} (U : Fin r → H) (W : κ → H) (j : κ) :
    quasimatrixMul U (quasimatrixInner U W) j = podProject U (W j) := by
  rw [quasimatrixMul_apply, podProject_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [quasimatrixInner_apply, real_inner_comm]

/-- Quasimatrix POD projection formula: `quasimatrixMul U (quasimatrixInner U W)` projects each
column of `W` via `podProject U`. -/
theorem quasimatrixMul_quasimatrixInner {r : ℕ} (U : Fin r → H) (W : κ → H) :
    quasimatrixMul U (quasimatrixInner U W) = fun j ↦ podProject U (W j) :=
  funext (quasimatrixMul_quasimatrixInner_apply U W)

/-- Invariance of the POD projection operator under co-isometric right transformations
(`R * Rᵀ = 1`) of the mode family `U : Fin r → H`. -/
theorem podProject_quasimatrixMul {r : ℕ} (U : Fin r → H) {R : Matrix (Fin r) (Fin r) ℝ}
    (hR : R * Rᵀ = 1) (v : H) :
    podProject (quasimatrixMul U R) v = podProject U v := by
  rw [podProject_eq_quasimatrixMulVec, quasimatrixVecInner_quasimatrixMul,
    quasimatrixMulVec_quasimatrixMul, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec,
    ← podProject_eq_quasimatrixMulVec]

/-- Every right-multiplied mode family `quasimatrixMul U A` spans a subspace of `podSubspace U`. -/
theorem podSubspace_quasimatrixMul_le {r : ℕ} (U : Fin r → H) (A : Matrix (Fin r) (Fin r) ℝ) :
    podSubspace (quasimatrixMul U A) ≤ podSubspace U := by
  rw [podSubspace_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  rw [podSubspace_def, quasimatrixMul_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Co-isometric right transformations (`R * Rᵀ = 1`) preserve `podSubspace U`. -/
theorem podSubspace_quasimatrixMul_eq {r : ℕ} (U : Fin r → H) {R : Matrix (Fin r) (Fin r) ℝ}
    (hR : R * Rᵀ = 1) : podSubspace (quasimatrixMul U R) = podSubspace U := by
  refine le_antisymm (podSubspace_quasimatrixMul_le U R) ?_
  have hU : U = quasimatrixMul (quasimatrixMul U R) Rᵀ := by
    rw [quasimatrixMul_mul, hR, quasimatrixMul_one]
  conv_lhs => rw [hU]
  exact podSubspace_quasimatrixMul_le (quasimatrixMul U R) Rᵀ

end QuasimatrixMulInner

/-! ### 4. Quasimatrix Frobenius Norm and POD Pythagorean Decomposition -/

section QuasimatrixFrobNormBasic

variable {H : Type*} [NormedAddCommGroup H] {ι : Type*} [Fintype ι]

/-- Squared Frobenius (Hilbert–Schmidt) norm `∑ i, ‖U i‖ ^ 2` of a quasimatrix `U : ι → H`. -/
def quasimatrixFrobNormSq (U : ι → H) : ℝ := ∑ i : ι, ‖U i‖ ^ 2

theorem quasimatrixFrobNormSq_def (U : ι → H) :
    quasimatrixFrobNormSq U = ∑ i : ι, ‖U i‖ ^ 2 := by rfl

/-- Frobenius (Hilbert–Schmidt) norm `√(∑ i, ‖U i‖ ^ 2)` of a finite quasimatrix `U : ι → H`. -/
noncomputable def quasimatrixFrobNorm (U : ι → H) : ℝ := Real.sqrt (quasimatrixFrobNormSq U)

theorem quasimatrixFrobNorm_def (U : ι → H) :
    quasimatrixFrobNorm U = Real.sqrt (quasimatrixFrobNormSq U) := by rfl

/-- Nonnegativity of `quasimatrixFrobNormSq`. -/
theorem quasimatrixFrobNormSq_nonneg (U : ι → H) : 0 ≤ quasimatrixFrobNormSq U :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `quasimatrixFrobNorm`. -/
theorem quasimatrixFrobNorm_nonneg (U : ι → H) : 0 ≤ quasimatrixFrobNorm U := Real.sqrt_nonneg _

@[simp, grind =] theorem sq_quasimatrixFrobNorm (U : ι → H) :
    quasimatrixFrobNorm U ^ 2 = quasimatrixFrobNormSq U :=
  Real.sq_sqrt (quasimatrixFrobNormSq_nonneg U)

@[simp, grind =] theorem quasimatrixFrobNormSq_zero :
    quasimatrixFrobNormSq (0 : ι → H) = 0 := by simp [quasimatrixFrobNormSq_def]

@[simp, grind =] theorem quasimatrixFrobNorm_zero :
    quasimatrixFrobNorm (0 : ι → H) = 0 := by simp [quasimatrixFrobNorm_def]

@[simp, grind =] theorem quasimatrixFrobNormSq_eq_zero_iff {U : ι → H} :
    quasimatrixFrobNormSq U = 0 ↔ U = 0 := by
  rw [quasimatrixFrobNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    funext_iff]
  simp

@[simp, grind =] theorem quasimatrixFrobNorm_eq_zero_iff {U : ι → H} :
    quasimatrixFrobNorm U = 0 ↔ U = 0 := by
  rw [quasimatrixFrobNorm_def, Real.sqrt_eq_zero (quasimatrixFrobNormSq_nonneg U),
    quasimatrixFrobNormSq_eq_zero_iff]

@[simp, grind =] theorem quasimatrixFrobNormSq_neg (U : ι → H) :
    quasimatrixFrobNormSq (-U) = quasimatrixFrobNormSq U := by simp [quasimatrixFrobNormSq_def]

@[simp, grind =] theorem quasimatrixFrobNorm_neg (U : ι → H) :
    quasimatrixFrobNorm (-U) = quasimatrixFrobNorm U := by simp [quasimatrixFrobNorm_def]

@[simp, grind =] theorem quasimatrixFrobNormSq_smul [NormedSpace ℝ H] (c : ℝ) (U : ι → H) :
    quasimatrixFrobNormSq (c • U) = c ^ 2 * quasimatrixFrobNormSq U := by
  simp only [quasimatrixFrobNormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, Finset.mul_sum]

@[simp, grind =] theorem quasimatrixFrobNorm_smul [NormedSpace ℝ H] (c : ℝ) (U : ι → H) :
    quasimatrixFrobNorm (c • U) = |c| * quasimatrixFrobNorm U := by
  rw [quasimatrixFrobNorm_def, quasimatrixFrobNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, quasimatrixFrobNorm_def]

end QuasimatrixFrobNormBasic

section QuasimatrixFrobNormInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι κ : Type*}

/-- Trace representation of the squared Frobenius norm:
`quasimatrixFrobNormSq U = (quasimatrixInner U U).trace`. -/
theorem quasimatrixFrobNormSq_eq_trace [Fintype ι] (U : ι → H) :
    quasimatrixFrobNormSq U = (quasimatrixInner U U).trace := by
  rw [quasimatrixFrobNormSq_def, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq (U i)).symm

/-- Polarization identity for the squared Frobenius norm of a sum of quasimatrices. -/
theorem quasimatrixFrobNormSq_add [Fintype ι] (U V : ι → H) :
    quasimatrixFrobNormSq (U + V) =
      quasimatrixFrobNormSq U + 2 * (quasimatrixInner U V).trace + quasimatrixFrobNormSq V := by
  simp only [quasimatrixFrobNormSq_def, Pi.add_apply, norm_add_sq_real, Finset.sum_add_distrib,
    ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, quasimatrixInner_apply]

/-- Polarization identity for the squared Frobenius norm of a difference of quasimatrices. -/
theorem quasimatrixFrobNormSq_sub [Fintype ι] (U V : ι → H) :
    quasimatrixFrobNormSq (U - V) =
      quasimatrixFrobNormSq U - 2 * (quasimatrixInner U V).trace + quasimatrixFrobNormSq V := by
  simp only [quasimatrixFrobNormSq_def, Pi.sub_apply, norm_sub_sq_real, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply,
    quasimatrixInner_apply]

/-- Trace Cauchy–Schwarz inequality for finite quasimatrices:
`|(quasimatrixInner U V).trace| ≤ quasimatrixFrobNorm U * quasimatrixFrobNorm V`. -/
theorem abs_trace_quasimatrixInner_le [Fintype ι] (U V : ι → H) :
    |(quasimatrixInner U V).trace| ≤ quasimatrixFrobNorm U * quasimatrixFrobNorm V := by
  have h1 : |(quasimatrixInner U V).trace| ≤ ∑ i : ι, ‖U i‖ * ‖V i‖ := by
    rw [Matrix.trace]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (U i) (V i))
  have h2 : (∑ i : ι, ‖U i‖ * ‖V i‖) ^ 2 ≤
      (quasimatrixFrobNorm U * quasimatrixFrobNorm V) ^ 2 := by
    rw [mul_pow, sq_quasimatrixFrobNorm, sq_quasimatrixFrobNorm, quasimatrixFrobNormSq_def,
      quasimatrixFrobNormSq_def]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖U i‖) (fun i ↦ ‖V i‖)
  have hsum_nn : 0 ≤ ∑ i : ι, ‖U i‖ * ‖V i‖ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hrhs_nn : 0 ≤ quasimatrixFrobNorm U * quasimatrixFrobNorm V :=
    mul_nonneg (quasimatrixFrobNorm_nonneg U) (quasimatrixFrobNorm_nonneg V)
  refine h1.trans ?_
  nlinarith

/-- Minkowski triangle inequality for the quasimatrix Frobenius norm of `U + V`. -/
theorem quasimatrixFrobNorm_add_le [Fintype ι] (U V : ι → H) :
    quasimatrixFrobNorm (U + V) ≤ quasimatrixFrobNorm U + quasimatrixFrobNorm V := by
  have hsq : quasimatrixFrobNormSq (U + V) ≤
      (quasimatrixFrobNorm U + quasimatrixFrobNorm V) ^ 2 := by
    rw [quasimatrixFrobNormSq_add, add_sq, sq_quasimatrixFrobNorm, sq_quasimatrixFrobNorm]
    linarith [(le_abs_self _).trans (abs_trace_quasimatrixInner_le U V)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (quasimatrixFrobNorm_nonneg U) (quasimatrixFrobNorm_nonneg V)))

/-- Triangle inequality for the quasimatrix Frobenius norm of `U - V`. -/
theorem quasimatrixFrobNorm_sub_le [Fintype ι] (U V : ι → H) :
    quasimatrixFrobNorm (U - V) ≤ quasimatrixFrobNorm U + quasimatrixFrobNorm V := by
  simpa [sub_eq_add_neg] using quasimatrixFrobNorm_add_le U (-V)

/-- Reverse triangle inequality for the quasimatrix Frobenius norm. -/
theorem abs_quasimatrixFrobNorm_sub_le [Fintype ι] (U V : ι → H) :
    |quasimatrixFrobNorm U - quasimatrixFrobNorm V| ≤ quasimatrixFrobNorm (U - V) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := quasimatrixFrobNorm_add_le (U - V) V; rw [sub_add_cancel] at h; linarith
  · have h := quasimatrixFrobNorm_add_le (V - U) U
    rw [sub_add_cancel, ← neg_sub U V, quasimatrixFrobNorm_neg] at h; linarith

/-- The squared Frobenius norm of an orthonormal quasimatrix equals its column count `card ι`. -/
theorem orthonormal_quasimatrixFrobNormSq [Fintype ι] {U : ι → H}
    (hU : Orthonormal ℝ U) : quasimatrixFrobNormSq U = Fintype.card ι := by
  simp [quasimatrixFrobNormSq_def, hU.1]

/-- Isometric Frobenius trace identity: for orthonormal `U`,
`quasimatrixFrobNormSq (quasimatrixMul U B) = (Bᵀ * B).trace`. -/
theorem orthonormal_quasimatrixFrobNormSq_quasimatrixMul [Fintype ι] [Fintype κ]
    {U : ι → H} (hU : Orthonormal ℝ U) (B : Matrix ι κ ℝ) :
    quasimatrixFrobNormSq (quasimatrixMul U B) = (Bᵀ * B).trace := by
  classical
  rw [quasimatrixFrobNormSq_eq_trace, quasimatrixInner_quasimatrixMul_left,
    quasimatrixInner_quasimatrixMul_right, orthonormal_quasimatrixInner_self hU, Matrix.one_mul]

/-- Entrywise sum-of-squares formula for `quasimatrixFrobNormSq (quasimatrixMul U B)` when `U` is
orthonormal. -/
theorem orthonormal_quasimatrixFrobNormSq_quasimatrixMul_eq_sum [Fintype ι] [Fintype κ]
    {U : ι → H} (hU : Orthonormal ℝ U) (B : Matrix ι κ ℝ) :
    quasimatrixFrobNormSq (quasimatrixMul U B) = ∑ i : ι, ∑ j : κ, B i j ^ 2 := by
  rw [orthonormal_quasimatrixFrobNormSq_quasimatrixMul hU, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Right multiplication by a co-isometric matrix (`Q * Qᵀ = 1`) preserves
`quasimatrixFrobNormSq`. -/
theorem quasimatrixFrobNormSq_quasimatrixMul_of_mul_transpose_eq_one [Fintype ι] [Fintype κ]
    [DecidableEq ι] (V : ι → H) {Q : Matrix ι κ ℝ} (hQ : Q * Qᵀ = 1) :
    quasimatrixFrobNormSq (quasimatrixMul V Q) = quasimatrixFrobNormSq V := by
  rw [quasimatrixFrobNormSq_eq_trace, quasimatrixInner_quasimatrixMul_left,
    quasimatrixInner_quasimatrixMul_right, Matrix.trace_mul_comm, Matrix.mul_assoc, hQ,
    Matrix.mul_one, ← quasimatrixFrobNormSq_eq_trace]

/-- Right multiplication by a co-isometric matrix (`Q * Qᵀ = 1`) preserves `quasimatrixFrobNorm`. -/
theorem quasimatrixFrobNorm_quasimatrixMul_of_mul_transpose_eq_one [Fintype ι] [Fintype κ]
    [DecidableEq ι] (V : ι → H) {Q : Matrix ι κ ℝ} (hQ : Q * Qᵀ = 1) :
    quasimatrixFrobNorm (quasimatrixMul V Q) = quasimatrixFrobNorm V := by
  rw [quasimatrixFrobNorm_def,
    quasimatrixFrobNormSq_quasimatrixMul_of_mul_transpose_eq_one V hQ, ← quasimatrixFrobNorm_def]

/-- **Quasimatrix POD Pythagorean decomposition**: for an orthonormal mode family `U : Fin r → H`,
any finite quasimatrix `V : κ → H`, and any coefficient matrix `Y : Matrix κ (Fin r) ℝ`, the
squared Frobenius error `quasimatrixFrobNormSq (V - quasimatrixMul U Yᵀ)` splits orthogonally into
the minimal POD projection residual plus the squared coefficient mismatch from `Vᵀ U`. -/
theorem orthonormal_quasimatrixFrobNormSq_sub_quasimatrixMul_transpose {r : ℕ}
    [Fintype κ] {U : Fin r → H} (hU : Orthonormal ℝ U) (V : κ → H) (Y : Matrix κ (Fin r) ℝ) :
    quasimatrixFrobNormSq (V - quasimatrixMul U Yᵀ) =
      (∑ j : κ, ‖V j - podProject U (V j)‖ ^ 2) +
        ∑ j : κ, ∑ i : Fin r, (⟪V j, U i⟫_ℝ - Y j i) ^ 2 := by
  rw [quasimatrixFrobNormSq_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [Pi.sub_apply, quasimatrixMul_apply, Matrix.transpose_apply] using
    norm_sub_sum_smul_sq hU (V j) (fun i ↦ Y j i)

/-- At the optimal coefficient matrix `Y = quasimatrixInner V U` (`Yᵀ = quasimatrixInner U V`),
`quasimatrixFrobNormSq (V - quasimatrixMul U (quasimatrixInner U V))` equals the total squared POD
projection residual. -/
theorem orthonormal_quasimatrixFrobNormSq_sub_quasimatrixMul_quasimatrixInner {r : ℕ}
    [Fintype κ] {U : Fin r → H} (hU : Orthonormal ℝ U) (V : κ → H) :
    quasimatrixFrobNormSq (V - quasimatrixMul U (quasimatrixInner U V)) =
      ∑ j : κ, ‖V j - podProject U (V j)‖ ^ 2 := by
  rw [← transpose_quasimatrixInner V U,
    orthonormal_quasimatrixFrobNormSq_sub_quasimatrixMul_transpose hU]
  simp

/-- Best-approximation Frobenius optimality of POD projection over all coefficient matrices
`Y : Matrix κ (Fin r) ℝ`. -/
theorem orthonormal_sum_norm_sub_podProject_sq_le_quasimatrixFrobNormSq {r : ℕ}
    [Fintype κ] {U : Fin r → H} (hU : Orthonormal ℝ U) (V : κ → H) (Y : Matrix κ (Fin r) ℝ) :
    ∑ j : κ, ‖V j - podProject U (V j)‖ ^ 2 ≤
      quasimatrixFrobNormSq (V - quasimatrixMul U Yᵀ) := by
  rw [orthonormal_quasimatrixFrobNormSq_sub_quasimatrixMul_transpose hU]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
    Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (⟪V j, U i⟫_ℝ - Y j i)]

end QuasimatrixFrobNormInner

/-! ### 5. Time-Derivative Calculus, Tangential Skew-Symmetry, and Witnesses -/

section QuasimatrixDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι κ : Type*}

/-- Leibniz product rule for time-dependent quasimatrix–matrix right multiplication:
$(d/dt)(U(t) A(t))_j\rvert_{t=t_0} = (\dot{U} A(t_0))_j + (U(t_0) \dot{A})_j$. -/
theorem hasDerivAt_quasimatrixMul [Fintype ι] {U : ℝ → ι → H} {Udot : ι → H}
    {A : ℝ → Matrix ι κ ℝ} {Adot : Matrix ι κ ℝ} {t₀ : ℝ}
    (hU : ∀ i, HasDerivAt (fun t ↦ U t i) (Udot i) t₀)
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (Adot i j) t₀) (j : κ) :
    HasDerivAt (fun t ↦ quasimatrixMul (U t) (A t) j)
      (quasimatrixMul Udot (A t₀) j + quasimatrixMul (U t₀) Adot j) t₀ := by
  have hsum : HasDerivAt (fun t ↦ ∑ i ∈ (Finset.univ : Finset ι), A t i j • U t i)
      (∑ i ∈ (Finset.univ : Finset ι), (A t₀ i j • Udot i + Adot i j • U t₀ i)) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ (hA i j).smul (hU i)
  simpa only [quasimatrixMul_apply, Finset.sum_add_distrib] using hsum

/-- Leibniz product rule for time-dependent quasimatrix cross-Gram inner products:
$(d/dt)(U(t)^{\mathsf{T}} V(t))_{i j}\rvert_{t=t_0} =
(\dot{U}^{\mathsf{T}} V(t_0))_{i j} + (U(t_0)^{\mathsf{T}} \dot{V})_{i j}$. -/
theorem hasDerivAt_quasimatrixInner {U : ℝ → ι → H} {Udot : ι → H}
    {V : ℝ → κ → H} {Vdot : κ → H} {t₀ : ℝ}
    (hU : ∀ i, HasDerivAt (fun t ↦ U t i) (Udot i) t₀)
    (hV : ∀ j, HasDerivAt (fun t ↦ V t j) (Vdot j) t₀) (i : ι) (j : κ) :
    HasDerivAt (fun t ↦ quasimatrixInner (U t) (V t) i j)
      (quasimatrixInner Udot (V t₀) i j + quasimatrixInner (U t₀) Vdot i j) t₀ := by
  have h := (hU i).inner ℝ (hV j)
  rw [add_comm] at h
  exact h

/-- Along any trajectory `U : ℝ → ι → H` that is orthonormal in a neighborhood of `t₀`,
`quasimatrixInner Udot (U t₀) + quasimatrixInner (U t₀) Udot = 0`. -/
theorem quasimatrixInner_add_eq_zero_of_eventually_orthonormal {U : ℝ → ι → H} {Udot : ι → H}
    {t₀ : ℝ} (horth : ∀ᶠ t in nhds t₀, Orthonormal ℝ (U t))
    (hU : ∀ i, HasDerivAt (fun t ↦ U t i) (Udot i) t₀) :
    quasimatrixInner Udot (U t₀) + quasimatrixInner (U t₀) Udot = 0 := by
  classical
  ext i j
  have hconst : (fun t ↦ quasimatrixInner (U t) (U t) i j) =ᶠ[nhds t₀]
      fun _ ↦ if i = j then (1 : ℝ) else 0 :=
    horth.mono fun t ht ↦ orthonormal_iff_ite.mp ht i j
  have hd0 : HasDerivAt (fun t ↦ quasimatrixInner (U t) (U t) i j) 0 t₀ :=
    (hasDerivAt_const t₀ (if i = j then (1 : ℝ) else 0)).congr_of_eventuallyEq hconst
  have hd1 := hasDerivAt_quasimatrixInner hU hU i j
  simpa only [Matrix.add_apply, Matrix.zero_apply] using hd1.unique hd0

/-- Tangential skew-symmetry: along any trajectory `U : ℝ → ι → H` orthonormal near `t₀`, the
projected velocity matrix `quasimatrixInner (U t₀) Udot` is skew-symmetric. -/
theorem transpose_quasimatrixInner_eq_neg_of_eventually_orthonormal {U : ℝ → ι → H}
    {Udot : ι → H} {t₀ : ℝ} (horth : ∀ᶠ t in nhds t₀, Orthonormal ℝ (U t))
    (hU : ∀ i, HasDerivAt (fun t ↦ U t i) (Udot i) t₀) :
    (quasimatrixInner (U t₀) Udot)ᵀ = -quasimatrixInner (U t₀) Udot := by
  rw [transpose_quasimatrixInner]
  exact eq_neg_of_add_eq_zero_left
    (quasimatrixInner_add_eq_zero_of_eventually_orthonormal horth hU)

/-- Pointwise orthogonality `⟪U t₀ i, Udot i⟫_ℝ = 0` of each mode to its time derivative along a
locally orthonormal trajectory. -/
theorem inner_self_deriv_eq_zero_of_eventually_orthonormal {U : ℝ → ι → H} {Udot : ι → H}
    {t₀ : ℝ} (horth : ∀ᶠ t in nhds t₀, Orthonormal ℝ (U t))
    (hU : ∀ i, HasDerivAt (fun t ↦ U t i) (Udot i) t₀) (i : ι) :
    ⟪U t₀ i, Udot i⟫_ℝ = 0 := by
  have hskew := congr_fun (congr_fun
    (transpose_quasimatrixInner_eq_neg_of_eventually_orthonormal horth hU) i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply, quasimatrixInner_apply] at hskew
  linarith

end QuasimatrixDeriv

section Witnesses

/-- Non-vacuity witness on any nontrivial real inner product space `H`: exhibits a `Fin 2 → H`
quasimatrix `U` with nonzero columns and a `2 × 2` matrix `A` such that `quasimatrixInner U U` has
explicit nonzero entries, `quasimatrixMul U A` has nonzero columns, and `quasimatrixFrobNorm U =
Real.sqrt 5 > 0`. -/
private theorem exists_quasimatrix_nontrivial_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (U : Fin 2 → H) (A : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i : Fin 2, U i ≠ 0) ∧
      (∀ j : Fin 2, quasimatrixMul U A j ≠ 0) ∧
      quasimatrixInner U U 0 1 = 2 ∧
      quasimatrixFrobNorm U = Real.sqrt 5 ∧
      0 < quasimatrixFrobNorm U ∧
      ¬ (quasimatrixInner U U).PosDef := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : H := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  let U : Fin 2 → H := fun i ↦ if i = 0 then u else (2 : ℝ) • u
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hU_ne : ∀ i : Fin 2, U i ≠ 0 := fun i ↦ by
    fin_cases i
    · simpa [U] using hu_ne
    · simpa [U] using smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hu_ne
  have hUA_ne : ∀ j : Fin 2, quasimatrixMul U A j ≠ 0 := fun j ↦ by
    rw [quasimatrixMul_apply, Fin.sum_univ_two]
    have hsum : A 0 j • U 0 + A 1 j • U 1 = (3 : ℝ) • u := by
      simp only [A, U, Matrix.of_apply, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
        one_smul]
      calc u + (2 : ℝ) • u = (1 : ℝ) • u + (2 : ℝ) • u := by rw [one_smul]
        _ = ((1 : ℝ) + 2) • u := (add_smul 1 2 u).symm
        _ = (3 : ℝ) • u := by norm_num
    rw [hsum]
    exact smul_ne_zero (by norm_num) hu_ne
  have hinner01 : quasimatrixInner U U 0 1 = 2 := by
    simp only [quasimatrixInner_apply, U, Fin.isValue, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
    norm_num
  have hfrobSq : quasimatrixFrobNormSq U = 5 := by
    rw [quasimatrixFrobNormSq_def, Fin.sum_univ_two]
    simp only [U, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, norm_smul,
      Real.norm_ofNat, hu_norm]
    norm_num
  have hfrob : quasimatrixFrobNorm U = Real.sqrt 5 := by rw [quasimatrixFrobNorm_def, hfrobSq]
  have hnot_pd : ¬ (quasimatrixInner U U).PosDef := by
    rw [← linearIndependent_iff_posDef_quasimatrixInner, Fintype.linearIndependent_iff]
    push Not
    refine ⟨fun i ↦ if i = 0 then (2 : ℝ) else -1, ?_, ⟨0, by simp⟩⟩
    rw [Fin.sum_univ_two]
    simp only [U, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, smul_smul]
    norm_num
  exact ⟨U, A, hU_ne, hUA_ne, hinner01, hfrob,
    by rw [hfrob]; exact Real.sqrt_pos.mpr (by norm_num), hnot_pd⟩

/-- Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` for orthonormality, Gram positive
definiteness, and tangential skew-symmetry along a rotating orthonormal frame. -/
theorem exists_orthonormal_and_not_orthonormal_quasimatrix_fin_two :
    ∃ (U₁ U₂ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (Urot : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (Udot : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ U₁ ∧
      ¬ Orthonormal ℝ U₂ ∧
      (quasimatrixInner U₂ U₂).PosDef ∧
      (∀ t : ℝ, Orthonormal ℝ (Urot t)) ∧
      (∀ i : Fin 2, HasDerivAt (fun t ↦ Urot t i) (Udot i) 0) ∧
      quasimatrixInner (Urot 0) Udot ≠ 0 ∧
      (quasimatrixInner (Urot 0) Udot)ᵀ = -quasimatrixInner (Urot 0) Udot := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  let U₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then (2 : ℝ) • e 0 else e 1
  have hnot_orth : ¬ Orthonormal ℝ U₂ := fun h ↦ by
    have h0 := h.1 0; simp [U₂, norm_smul, he.1 0] at h0
  have hpd₂ : (quasimatrixInner U₂ U₂).PosDef := by
    rw [← linearIndependent_iff_posDef_quasimatrixInner, Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hg
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hg
    rw [Fin.sum_univ_two] at h0 h1; simp [U₂, e] at h0 h1
    fin_cases i <;> assumption
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos t else -Real.sin t)
      else (if j = 0 then Real.sin t else Real.cos t)
  let Urot : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun t ↦ quasimatrixMul e (R t)
  have hR_orth : ∀ t : ℝ, (R t)ᵀ * R t = 1 := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
    · linarith [Real.cos_sq_add_sin_sq t]
    · ring
    · ring
    · linarith [Real.sin_sq_add_cos_sq t]
  have hUrot_orth : ∀ t : ℝ, Orthonormal ℝ (Urot t) := fun t ↦
    orthonormal_quasimatrixMul he (hR_orth t)
  let Rdot : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)
  have hR_deriv : ∀ i j : Fin 2, HasDerivAt (fun t ↦ R t i j) (Rdot i j) 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simpa [R, Rdot] using Real.hasDerivAt_cos 0
    · simpa [R, Rdot] using (Real.hasDerivAt_sin 0).fun_neg
    · simpa [R, Rdot] using Real.hasDerivAt_sin 0
    · simpa [R, Rdot] using Real.hasDerivAt_cos 0
  let Udot : Fin 2 → EuclideanSpace ℝ (Fin 2) := quasimatrixMul e Rdot
  have hU_deriv : ∀ j : Fin 2, HasDerivAt (fun t ↦ Urot t j) (Udot j) 0 := fun j ↦ by
    simpa [Urot, Udot] using hasDerivAt_quasimatrixMul (U := fun _ ↦ e) (Udot := 0)
      (fun i ↦ hasDerivAt_const 0 (e i)) hR_deriv j
  have hU0 : Urot 0 = e := by
    have hR0 : R 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [R]
    simp [Urot, hR0]
  have hne0 : quasimatrixInner (Urot 0) Udot ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun (congr_fun h0 0) 1
    rw [hU0, quasimatrixInner_quasimatrixMul_right, orthonormal_quasimatrixInner_self he,
      Matrix.one_mul] at h01
    simp [Rdot] at h01
  have hskew := transpose_quasimatrixInner_eq_neg_of_eventually_orthonormal
    (Filter.Eventually.of_forall hUrot_orth) hU_deriv
  exact ⟨e, U₂, Urot, Udot, he, hnot_orth, hpd₂, hUrot_orth, hU_deriv, hne0, hskew⟩

end Witnesses

end PaperLib.ReducedOrder
