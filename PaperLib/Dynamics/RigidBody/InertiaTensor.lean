module

public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.CoordinateRotation

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Inertia Tensor and Principal Axes in $\mathrm{SO}(3)$

For a finite system of particles indexed by `ι` with masses `m : ι → ℝ` and positions
`q : ι → Fin 3 → ℝ` in $\mathbb{R}^3$, this module develops the algebraic, spectral, geometric,
and energetic theory of the $3 \times 3$ inertia tensor
$$I(m, q) = \sum_{i \in \iota} m_i \bigl((q_i \cdot q_i) I_3 - q_i q_i^\mathsf{T}\bigr).$$

Reusing `TauCeti.crossProductMatrix` from `TauCeti.LinearAlgebra.Matrix.CrossProduct`,
`Mathlib`'s real spectral theorem (`Matrix.IsHermitian.eigenvectorUnitary`), and the signed
permutations and reflections from `TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic` and
`TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.CoordinateRotation`, we establish:

1. **Algebraic API & $\mathrm{O}(3)$-equivariance**: explicit diagonal and off-diagonal entries,
   symmetry and positive semidefiniteness for nonnegative masses, the action $I(m, q)\Omega =
   \sum_i m_i\, q_i \times (\Omega \times q_i)$ and quadratic form $\Omega \cdot I(m, q)\Omega =
   \sum_i m_i |\Omega \times q_i|^2$, representation via `TauCeti.crossProductMatrix`, and
   equivariance under $\mathrm{O}(3)$ and $\mathrm{SO}(3)$.
2. **$\mathrm{SO}(3)$ principal-axis diagonalization**: every real symmetric $3 \times 3$ matrix
   is diagonalized with sorted eigenvalues $I_0 \le I_1 \le I_2$ by a matrix in $\mathrm{SO}(3)$,
   yielding sorted principal moments of inertia in a rotated body frame; axis swaps in
   $\mathrm{SO}(3)$ via `TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation`.
3. **Principal moments geometry & energetic bounds**: triangle identities and inequalities,
   collinearity and equality of the remaining two moments when one principal moment vanishes,
   positivity under strict ordering, nonvanishing coordinate criteria, and the classical energy /
   angular-momentum bounds $I_0 (2K) \le |C|^2 \le I_2 (2K)$.
4. **Nontrivial witnesses**: an asymmetric three-body configuration with $0 < I_0 < I_1 < I_2$
   and a collinear two-body configuration with $I_2 = 0$ and $I_0 = I_1 > 0$.

## Main declarations

- **Definition & algebraic API**: `Dynamics.inertiaTensor`, `Dynamics.inertiaTensor_def`,
  `Dynamics.inertiaTensor_apply`, `Dynamics.inertiaTensor_zero_mass`,
  `Dynamics.inertiaTensor_zero_pos`, `Dynamics.inertiaTensor_smul_mass`,
  `Dynamics.inertiaTensor_add_mass`, `Dynamics.inertiaTensor_smul_pos`,
  `Dynamics.inertiaTensor_comp_equiv`, `Dynamics.inertiaTensor_diag_apply`,
  `Dynamics.inertiaTensor_diag_zero`, `Dynamics.inertiaTensor_diag_one`,
  `Dynamics.inertiaTensor_diag_two`, `Dynamics.inertiaTensor_off_diag`,
  `Dynamics.inertiaTensor_transpose`, `Dynamics.isSymm_inertiaTensor`,
  `Dynamics.isHermitian_inertiaTensor`,
  `Dynamics.inertiaTensor_eq_sum_transpose_mul_crossProductMatrix`,
  `Dynamics.inertiaTensor_eq_neg_sum_sq_crossProductMatrix`, `Dynamics.inertiaTensor_mulVec`,
  `Dynamics.dotProduct_inertiaTensor_mulVec`, `Dynamics.dotProduct_inertiaTensor_mulVec_nonneg`,
  `Dynamics.inertiaTensor_posSemidef`, `Dynamics.inertiaTensor_congr_orthogonal`,
  `Dynamics.inertiaTensor_comp_orthogonal`,
  `Dynamics.mulVec_inertiaTensor_of_mem_specialOrthogonalGroup`.
- **$\mathrm{SO}(3)$ spectral diagonalization**:
  `Dynamics.exists_specialOrthogonal_diagonal_sorted`,
  `Dynamics.diagonal_conj_coordinateRotation`, `Dynamics.coordinateRotation_conj_diagonal`,
  `Dynamics.exists_principalAxes_inertiaTensor`,
  `Dynamics.exists_principalAxes_inertiaTensor_nonneg`.
- **Principal moments geometry & energetic bounds**: `Dynamics.principalMoment_eq_diag_apply`,
  `Dynamics.principalMoment_eq_diag_zero`, `Dynamics.principalMoment_eq_diag_one`,
  `Dynamics.principalMoment_eq_diag_two`, `Dynamics.principalMoment_eq_diag`,
  `Dynamics.principalMoment_nonneg`,
  `Dynamics.principalMoment_triangle_zero`, `Dynamics.principalMoment_triangle_one`,
  `Dynamics.principalMoment_triangle_two`, `Dynamics.principalMoment_le_add_zero`,
  `Dynamics.principalMoment_le_add_one`, `Dynamics.principalMoment_le_add_two`,
  `Dynamics.principalMoment_eq_zero_eq_other`, `Dynamics.principalMoment_eq_zero_imp`,
  `Dynamics.principalMoment_eq_zero_collinear`, `Dynamics.principalMoment_eq_zero_cross_eq_zero`,
  `Dynamics.principalMoment_two_eq_zero_imp`, `Dynamics.principalMoment_zero_eq_zero_imp`,
  `Dynamics.principalMoment_zero_pos_of_ne`, `Dynamics.principalMoment_pos_of_strictMono`,
  `Dynamics.principalMoment_triangle_one_pos_of_lt`,
  `Dynamics.exists_coord_one_ne_zero_of_lt`, `Dynamics.exists_coord_zero_ne_zero_of_lt`,
  `Dynamics.exists_coord_zero_or_one_ne_zero_of_two_pos`, `Dynamics.exists_coord_ne_zero_of_pos`,
  `Dynamics.dotProduct_diagonal_mulVec`, `Dynamics.diagonal_mulVec_dotProduct_self`,
  `Dynamics.normSq_angularMomentum_sub_mul_zero`,
  `Dynamics.mul_two_kineticEnergy_sub_normSq_angularMomentum`,
  `Dynamics.normSq_angularMomentum_sub_mul_one`,
  `Dynamics.kineticEnergy_mul_le_normSq_angularMomentum`,
  `Dynamics.eq_zero_of_normSq_angularMomentum_eq_mul_zero`,
  `Dynamics.eq_zero_of_normSq_angularMomentum_eq_mul_two`,
  `Dynamics.eq_zero_of_kineticEnergy_eq_mid`,
  `Dynamics.eq_zero_of_normSq_angularMomentum_eq_mul_one`,
  `Dynamics.sq_zero_eq_of_energy_angularMomentum`,
  `Dynamics.sq_two_eq_of_energy_angularMomentum`.
- **Nontrivial witnesses**: `Dynamics.inertiaTensor_unit_asymmetric_witness`,
  `Dynamics.exists_inertiaTensor_diagonal_strictMono_pos`,
  `Dynamics.inertiaTensor_unit_collinear_witness`,
  `Dynamics.exists_inertiaTensor_diagonal_two_eq_zero`.

## References

* Toshiaki Fujiwara, Ernesto Pérez-Chavela, Shuqiang Zhu, *Equivalence of Rigid Motions and
  Relative Equilibria in the N-Body Problem on the Two-Sphere*, arXiv:2409.16545 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open scoped Matrix

/-! ### Inertia tensor definition and algebraic API -/

section InertiaTensor

variable {ι : Type*} [Fintype ι]

/-- The $3 \times 3$ inertia tensor of a finite system of particles with masses `m : ι → ℝ`
and positions `q : ι → Fin 3 → ℝ` in $\mathbb{R}^3$:
$$I(m, q) = \sum_{i \in \iota} m_i \bigl((q_i \cdot q_i) I_3 - q_i q_i^\mathsf{T}\bigr).$$ -/
def inertiaTensor (m : ι → ℝ) (q : ι → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : ι, m i • ((q i ⬝ᵥ q i) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec (q i) (q i))

/-- Definitional expansion of `Dynamics.inertiaTensor`. -/
theorem inertiaTensor_def (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor m q =
      ∑ i : ι,
        m i • ((q i ⬝ᵥ q i) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec (q i) (q i)) :=
  rfl

/-- Entry `(a, b)` of `Dynamics.inertiaTensor m q`. -/
@[simp, grind =]
theorem inertiaTensor_apply (m : ι → ℝ) (q : ι → Fin 3 → ℝ) (a b : Fin 3) :
    inertiaTensor m q a b =
      ∑ i : ι, m i * ((if a = b then q i ⬝ᵥ q i else 0) - q i a * q i b) := by
  simp only [inertiaTensor_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The inertia tensor of a massless system vanishes. -/
@[simp]
theorem inertiaTensor_zero_mass (q : ι → Fin 3 → ℝ) :
    inertiaTensor (0 : ι → ℝ) q = 0 := by
  simp [inertiaTensor_def]

/-- The inertia tensor of particles all located at the origin vanishes. -/
@[simp]
theorem inertiaTensor_zero_pos (m : ι → ℝ) :
    inertiaTensor m (0 : ι → Fin 3 → ℝ) = 0 := by
  simp [inertiaTensor_def]

/-- Scaling all masses by `c : ℝ` scales the inertia tensor by `c`. -/
@[simp]
theorem inertiaTensor_smul_mass (c : ℝ) (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor (c • m) q = c • inertiaTensor m q := by
  simp only [inertiaTensor_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

/-- The inertia tensor is additive in the mass distribution `m`. -/
@[simp]
theorem inertiaTensor_add_mass (m₁ m₂ : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor (m₁ + m₂) q = inertiaTensor m₁ q + inertiaTensor m₂ q := by
  simp only [inertiaTensor_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Uniform spatial scaling by `c : ℝ` scales the inertia tensor by `c ^ 2`. -/
theorem inertiaTensor_smul_pos (c : ℝ) (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor m (fun i ↦ c • q i) = c ^ 2 • inertiaTensor m q := by
  ext a b
  simp only [inertiaTensor_apply, Matrix.smul_apply, smul_eq_mul, dotProduct_smul, smul_dotProduct,
    Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Reindexing particles along a finite equivalence preserves the inertia tensor. -/
theorem inertiaTensor_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor (m ∘ e) (q ∘ e) = inertiaTensor m q := by
  simpa [inertiaTensor_def, Function.comp_apply] using
    Equiv.sum_comp e fun i ↦
      m i • ((q i ⬝ᵥ q i) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec (q i) (q i))

/-- General diagonal entry formula for `Dynamics.inertiaTensor`. -/
theorem inertiaTensor_diag_apply (m : ι → ℝ) (q : ι → Fin 3 → ℝ) (a : Fin 3) :
    inertiaTensor m q a a = ∑ i : ι, m i * (q i ⬝ᵥ q i - q i a ^ 2) := by
  simp [sq]

/-- The `(0, 0)` diagonal entry of `Dynamics.inertiaTensor m q`. -/
theorem inertiaTensor_diag_zero (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor m q 0 0 = ∑ i : ι, m i * (q i 1 ^ 2 + q i 2 ^ 2) := by
  simp only [inertiaTensor_diag_apply, dotProduct, Fin.sum_univ_three]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The `(1, 1)` diagonal entry of `Dynamics.inertiaTensor m q`. -/
theorem inertiaTensor_diag_one (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor m q 1 1 = ∑ i : ι, m i * (q i 0 ^ 2 + q i 2 ^ 2) := by
  simp only [inertiaTensor_diag_apply, dotProduct, Fin.sum_univ_three]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The `(2, 2)` diagonal entry of `Dynamics.inertiaTensor m q`. -/
theorem inertiaTensor_diag_two (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor m q 2 2 = ∑ i : ι, m i * (q i 0 ^ 2 + q i 1 ^ 2) := by
  simp only [inertiaTensor_diag_apply, dotProduct, Fin.sum_univ_three]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Off-diagonal entry `(a, b)` (`a ≠ b`) of `Dynamics.inertiaTensor m q`. -/
theorem inertiaTensor_off_diag (m : ι → ℝ) (q : ι → Fin 3 → ℝ) {a b : Fin 3} (hab : a ≠ b) :
    inertiaTensor m q a b = -∑ i : ι, m i * (q i a * q i b) := by
  simp [hab, Finset.sum_neg_distrib]

/-- The inertia tensor is equal to its transpose. -/
@[simp]
theorem inertiaTensor_transpose (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    (inertiaTensor m q)ᵀ = inertiaTensor m q := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab, ne_comm.mp hab, mul_comm]

/-- The inertia tensor is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_inertiaTensor (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    (inertiaTensor m q).IsSymm :=
  inertiaTensor_transpose m q

/-- The inertia tensor is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_inertiaTensor (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    (inertiaTensor m q).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_inertiaTensor m q)

private lemma rankOne_perp_eq_crossProductMatrix_sq_aux (u : Fin 3 → ℝ) :
    (u ⬝ᵥ u) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec u u =
      (TauCeti.crossProductMatrix ℝ u)ᵀ * TauCeti.crossProductMatrix ℝ u := by
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← Matrix.mulVec_mulVec, TauCeti.transpose_crossProductMatrix, Matrix.neg_mulVec,
    TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, cross_cross_eq_smul_sub_smul']
  abel

/-- Representation of the inertia tensor via `TauCeti.crossProductMatrix`:
$I(m, q) = \sum_i m_i \widehat{q_i}^\mathsf{T} \widehat{q_i}$. -/
theorem inertiaTensor_eq_sum_transpose_mul_crossProductMatrix (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor m q =
      ∑ i : ι,
        m i • ((TauCeti.crossProductMatrix ℝ (q i))ᵀ * TauCeti.crossProductMatrix ℝ (q i)) := by
  rw [inertiaTensor_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rankOne_perp_eq_crossProductMatrix_sq_aux]

/-- Representation of the inertia tensor as $-\sum_i m_i \widehat{q_i}^2$. -/
theorem inertiaTensor_eq_neg_sum_sq_crossProductMatrix (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    inertiaTensor m q = -∑ i : ι, m i • (TauCeti.crossProductMatrix ℝ (q i)) ^ 2 := by
  rw [inertiaTensor_eq_sum_transpose_mul_crossProductMatrix, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.transpose_crossProductMatrix, neg_mul, pow_two, smul_neg]

/-- Action of the inertia tensor on an angular velocity vector `Ω`:
$I(m, q)\Omega = \sum_i m_i\, q_i \times (\Omega \times q_i)$. -/
theorem inertiaTensor_mulVec (m : ι → ℝ) (q : ι → Fin 3 → ℝ) (Ω : Fin 3 → ℝ) :
    inertiaTensor m q *ᵥ Ω = ∑ i : ι, m i • (q i ⨯₃ (Ω ⨯₃ q i)) := by
  rw [inertiaTensor_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, cross_cross_eq_smul_sub_smul',
    dotProduct_comm Ω (q i)]

/-- Quadratic form of the inertia tensor:
$\Omega \cdot I(m, q)\Omega = \sum_i m_i (\Omega \times q_i) \cdot (\Omega \times q_i)$. -/
theorem dotProduct_inertiaTensor_mulVec (m : ι → ℝ) (q : ι → Fin 3 → ℝ) (Ω : Fin 3 → ℝ) :
    Ω ⬝ᵥ (inertiaTensor m q *ᵥ Ω) = ∑ i : ι, m i * ((Ω ⨯₃ q i) ⬝ᵥ (Ω ⨯₃ q i)) := by
  rw [inertiaTensor_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, triple_product_permutation (Ω ⨯₃ q i) Ω (q i)]

/-- For nonnegative masses, the inertia quadratic form is nonnegative everywhere. -/
theorem dotProduct_inertiaTensor_mulVec_nonneg {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (q : ι → Fin 3 → ℝ) (Ω : Fin 3 → ℝ) :
    0 ≤ Ω ⬝ᵥ (inertiaTensor m q *ᵥ Ω) := by
  rw [dotProduct_inertiaTensor_mulVec]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) ?_
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

/-- For nonnegative masses, `Dynamics.inertiaTensor m q` is positive semidefinite. -/
theorem inertiaTensor_posSemidef {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (q : ι → Fin 3 → ℝ) :
    (inertiaTensor m q).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_inertiaTensor m q) fun Ω ↦ by
    simpa only [star_trivial] using dotProduct_inertiaTensor_mulVec_nonneg hm q Ω

/-- Orthogonal congruence on the inertia tensor corresponds to rotating particle positions by
`Rᵀ`: $R^\mathsf{T} I(m, q) R = I(m, i \mapsto R^\mathsf{T} q_i)$. -/
theorem inertiaTensor_congr_orthogonal {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    Rᵀ * inertiaTensor m q * R = inertiaTensor m (fun i ↦ Rᵀ *ᵥ q i) := by
  have hR' : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR
  have hR'' : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hR
  rw [inertiaTensor_def, inertiaTensor_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : (Rᵀ *ᵥ q i) ⬝ᵥ (Rᵀ *ᵥ q i) = q i ⬝ᵥ q i := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hR'',
      Matrix.one_mulVec]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hR', Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, hdot]

/-- Orthogonal conjugation `R * I(m, q) * Rᵀ` equals `I(m, i ↦ R *ᵥ q i)`. -/
theorem inertiaTensor_comp_orthogonal {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    R * inertiaTensor m q * Rᵀ = inertiaTensor m (fun i ↦ R *ᵥ q i) := by
  have hRt : Rᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 <| by
      rw [Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hR
  have hcongr := inertiaTensor_congr_orthogonal hRt m q
  simpa only [Matrix.transpose_transpose] using hcongr

/-- Equivariance of the inertia operator under $\mathrm{SO}(3)$:
$R (I(m, q)\Omega) = I(m, R q)(R\Omega)$. -/
theorem mulVec_inertiaTensor_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : ι → ℝ) (q : ι → Fin 3 → ℝ)
    (Ω : Fin 3 → ℝ) :
    R *ᵥ (inertiaTensor m q *ᵥ Ω) = inertiaTensor m (fun i ↦ R *ᵥ q i) *ᵥ (R *ᵥ Ω) := by
  rw [inertiaTensor_mulVec, inertiaTensor_mulVec, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR]

end InertiaTensor

/-! ### `SO(3)` spectral theorem and sorting of principal moments -/

section SpectralDiagonalization

private lemma exists_perm_monotone_fin_three (f : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
  obtain ⟨τ₁, h01⟩ : ∃ τ₁ : Equiv.Perm (Fin 3), f (τ₁ 0) ≤ f (τ₁ 1) := by
    rcases le_total (f 0) (f 1) with h | h
    · exact ⟨1, h⟩
    · exact ⟨Equiv.swap 0 1, by simpa using h⟩
  let g : Fin 3 → ℝ := f ∘ τ₁
  obtain ⟨τ₂, hg01, hg12⟩ :
      ∃ τ₂ : Equiv.Perm (Fin 3), g (τ₂ 0) ≤ g (τ₂ 1) ∧ g (τ₂ 1) ≤ g (τ₂ 2) := by
    rcases le_total (g 1) (g 2) with h12 | h21
    · exact ⟨1, h01, h12⟩
    · rcases le_total (g 0) (g 2) with h02 | h20
      · have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
        have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
        have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
        exact ⟨Equiv.swap 1 2, by rw [hs0, hs1]; exact h02, by rw [hs1, hs2]; exact h21⟩
      · let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
        have hp0 : ρ 0 = 2 := by decide
        have hp1 : ρ 1 = 0 := by decide
        have hp2 : ρ 2 = 1 := by decide
        exact ⟨ρ, by rw [hp0, hp1]; exact h20, by rw [hp1, hp2]; exact h01⟩
  exact ⟨τ₁ * τ₂, by simpa [g, Equiv.Perm.mul_apply] using And.intro hg01 hg12⟩

private lemma permMatrix_transpose_mul_diagonal_mul_permMatrix {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] (σ : Equiv.Perm n) (d : n → R) :
    (σ.permMatrix R)ᵀ * Matrix.diagonal d * σ.permMatrix R =
      Matrix.diagonal (d ∘ (σ⁻¹ : Equiv.Perm n)) := by
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.transpose_permMatrix,
    Matrix.permMatrix_mulVec]
  ext i
  simp [Matrix.permMatrix_mulVec, Matrix.mulVec_diagonal]

/-- **$\mathrm{SO}(3)$ spectral theorem with sorted eigenvalues**: every real Hermitian $3 \times 3$
matrix `A` can be conjugated to a diagonal matrix `Matrix.diagonal ![I₀, I₁, I₂]` with
$I_0 \le I_1 \le I_2$ by a special orthogonal matrix
`R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem exists_specialOrthogonal_diagonal_sorted
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ I₀ I₁ I₂ : ℝ, I₀ ≤ I₁ ∧ I₁ ≤ I₂ ∧ Rᵀ * A * R = Matrix.diagonal ![I₀, I₁, I₂] := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hA.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hUU := (Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hUU
  have hU_diag : Uᵀ * A * U = Matrix.diagonal hA.eigenvalues := by
    have hspec := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using hspec
  obtain ⟨τ, h01, h12⟩ := exists_perm_monotone_fin_three hA.eigenvalues
  let P : Matrix (Fin 3) (Fin 3) ℝ := τ⁻¹.permMatrix ℝ
  have hP_orth : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Matrix.permMatrix_mem_orthogonalGroup ℝ τ⁻¹
  let Q : Matrix (Fin 3) (Fin 3) ℝ := U * P
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := Submonoid.mul_mem _ hU_orth hP_orth
  have hQ_diag : Qᵀ * A * Q = Matrix.diagonal (hA.eigenvalues ∘ τ) := by
    calc
      Qᵀ * A * Q = Pᵀ * (Uᵀ * A * U) * P := by
        simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * Matrix.diagonal hA.eigenvalues * P := by rw [hU_diag]
      _ = Matrix.diagonal (hA.eigenvalues ∘ τ) := by
        simpa [P, inv_inv] using
          permMatrix_transpose_mul_diagonal_mul_permMatrix τ⁻¹ hA.eigenvalues
  let d : Fin 3 → ℝ := ![hA.eigenvalues (τ 0), hA.eigenvalues (τ 1), hA.eigenvalues (τ 2)]
  have hd_eq : hA.eigenvalues ∘ τ = d := by
    ext i
    fin_cases i <;> rfl
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hQ_orth with hdet | hdet
  · refine ⟨Q, ⟨hQ_orth, hdet⟩, hA.eigenvalues (τ 0), hA.eigenvalues (τ 1),
      hA.eigenvalues (τ 2), h01, h12, ?_⟩
    rwa [hd_eq] at hQ_diag
  · let J : Matrix (Fin 3) (Fin 3) ℝ :=
      (TauCeti.orthogonalDiagonalReflection ℝ (0 : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ)
    have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (TauCeti.orthogonalDiagonalReflection ℝ (0 : Fin 3)).property
    have hJ_det : J.det = -1 := TauCeti.det_orthogonalDiagonalReflection ℝ (0 : Fin 3)
    have hJ_diag : Jᵀ * Matrix.diagonal (hA.eigenvalues ∘ τ) * J =
        Matrix.diagonal (hA.eigenvalues ∘ τ) := by
      have hJ_coe : J = Matrix.diagonal (Function.update 1 (0 : Fin 3) (-1)) :=
        TauCeti.coe_orthogonalDiagonalReflection ℝ (0 : Fin 3)
      rw [hJ_coe, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      fin_cases i <;> simp
    refine ⟨Q * J, (Matrix.mem_specialOrthogonalGroup_iff).2
      ⟨Submonoid.mul_mem _ hQ_orth hJ_orth, ?_⟩,
      hA.eigenvalues (τ 0), hA.eigenvalues (τ 1), hA.eigenvalues (τ 2), h01, h12, ?_⟩
    · rw [Matrix.det_mul, hdet, hJ_det]
      ring
    · calc
        (Q * J)ᵀ * A * (Q * J) = Jᵀ * (Qᵀ * A * Q) * J := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Jᵀ * Matrix.diagonal (hA.eigenvalues ∘ τ) * J := by rw [hQ_diag]
        _ = Matrix.diagonal (hA.eigenvalues ∘ τ) := hJ_diag
        _ = Matrix.diagonal d := by rw [hd_eq]

/-- Conjugating a diagonal matrix by `TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation`
swaps the two selected diagonal entries while staying inside $\mathrm{SO}(n)$. -/
theorem diagonal_conj_coordinateRotation {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (a b : n) (hab : a ≠ b) (d : n → R) :
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := R) a b hab : Matrix n n R)ᵀ *
        Matrix.diagonal d *
        (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation
          (R := R) a b hab : Matrix n n R) =
      Matrix.diagonal (d ∘ Equiv.swap a b) := by
  let C : Matrix n n R :=
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := R) a b hab : Matrix n n R)
  have hC_orth : Cᵀ * C = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n R).1
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := R) a b hab).property.1
  have hcomm : Matrix.diagonal d * C = C * Matrix.diagonal (d ∘ Equiv.swap a b) := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    ext k
    simp only [Matrix.mulVec_diagonal,
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation_mulVec, C, Function.comp_apply]
    by_cases hka : k = a
    · subst hka
      simp [Pi.single_apply]
    · by_cases hkb : k = b
      · subst hkb
        simp [Ne.symm hab, Pi.single_apply]
      · simp [hka, hkb, Pi.single_apply, Equiv.swap_apply_of_ne_of_ne hka hkb]
  calc
    Cᵀ * Matrix.diagonal d * C = Cᵀ * (Matrix.diagonal d * C) := Matrix.mul_assoc _ _ _
    _ = Cᵀ * (C * Matrix.diagonal (d ∘ Equiv.swap a b)) := by rw [hcomm]
    _ = (Cᵀ * C) * Matrix.diagonal (d ∘ Equiv.swap a b) := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.diagonal (d ∘ Equiv.swap a b) := by rw [hC_orth, Matrix.one_mul]

/-- Reverse-side conjugation `C * diagonal d * Cᵀ` by a coordinate rotation also swaps
`a` and `b`. -/
theorem coordinateRotation_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (a b : n) (hab : a ≠ b) (d : n → R) :
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := R) a b hab : Matrix n n R) *
        Matrix.diagonal d *
        (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation
          (R := R) a b hab : Matrix n n R)ᵀ =
      Matrix.diagonal (d ∘ Equiv.swap a b) := by
  let C : Matrix n n R :=
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := R) a b hab : Matrix n n R)
  have hC_orth : C * Cᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff n R).1
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := R) a b hab).property.1
  have hconj := diagonal_conj_coordinateRotation (R := R) a b hab (d ∘ Equiv.swap a b)
  have hinv : (d ∘ Equiv.swap a b) ∘ Equiv.swap a b = d := by
    ext k
    simp [Function.comp_apply]
  rw [hinv] at hconj
  calc
    C * Matrix.diagonal d * Cᵀ = C * (Cᵀ * Matrix.diagonal (d ∘ Equiv.swap a b) * C) * Cᵀ := by
      rw [hconj]
    _ = (C * Cᵀ) * Matrix.diagonal (d ∘ Equiv.swap a b) * (C * Cᵀ) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (d ∘ Equiv.swap a b) := by rw [hC_orth, Matrix.one_mul, Matrix.mul_one]

/-- Existence of a positively oriented principal-axis frame `R ∈ SO(3)` bringing the inertia
tensor to sorted diagonal form $I_0 \le I_1 \le I_2$. -/
theorem exists_principalAxes_inertiaTensor {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ I₀ I₁ I₂ : ℝ, I₀ ≤ I₁ ∧ I₁ ≤ I₂ ∧
        inertiaTensor m (fun i ↦ Rᵀ *ᵥ q i) = Matrix.diagonal ![I₀, I₁, I₂] := by
  obtain ⟨R, hR, I₀, I₁, I₂, h01, h12, hdiag⟩ :=
    exists_specialOrthogonal_diagonal_sorted (isHermitian_inertiaTensor m q)
  refine ⟨R, hR, I₀, I₁, I₂, h01, h12, ?_⟩
  rw [← inertiaTensor_congr_orthogonal hR.1 m q, hdiag]

/-- For nonnegative masses, a positively oriented principal-axis frame `R ∈ SO(3)` yields
nonnegative sorted principal moments $0 \le I_0 \le I_1 \le I_2$. -/
theorem exists_principalAxes_inertiaTensor_nonneg {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (q : ι → Fin 3 → ℝ) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ I₀ I₁ I₂ : ℝ, 0 ≤ I₀ ∧ I₀ ≤ I₁ ∧ I₁ ≤ I₂ ∧
        inertiaTensor m (fun i ↦ Rᵀ *ᵥ q i) = Matrix.diagonal ![I₀, I₁, I₂] := by
  obtain ⟨R, hR, I₀, I₁, I₂, h01, h12, hdiag⟩ := exists_principalAxes_inertiaTensor m q
  have h0 : 0 ≤ I₀ := by
    have hpsd := (inertiaTensor_posSemidef hm (fun i ↦ Rᵀ *ᵥ q i)).diag_nonneg (i := (0 : Fin 3))
    rw [hdiag, Matrix.diagonal_apply_eq] at hpsd
    exact hpsd
  exact ⟨R, hR, I₀, I₁, I₂, h0, h01, h12, hdiag⟩

end SpectralDiagonalization

/-! ### Principal moments geometry, triangle identities, and energetic bounds -/

section PrincipalMoments

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {Q : ι → Fin 3 → ℝ} {I : Fin 3 → ℝ}

/-- General formula for any principal moment `I a` in a principal-axis frame. -/
theorem principalMoment_eq_diag_apply (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (a : Fin 3) :
    I a = ∑ i : ι, m i * (Q i ⬝ᵥ Q i - Q i a ^ 2) := by
  simpa only [Matrix.diagonal_apply_eq] using
    (congrFun₂ hdiag a a).symm.trans (inertiaTensor_diag_apply m Q a)

/-- Explicit formula for the zeroth principal moment `I 0` in a principal-axis frame. -/
theorem principalMoment_eq_diag_zero (hdiag : inertiaTensor m Q = Matrix.diagonal I) :
    I 0 = ∑ i : ι, m i * (Q i 1 ^ 2 + Q i 2 ^ 2) := by
  simpa only [Matrix.diagonal_apply_eq] using
    (congrFun₂ hdiag 0 0).symm.trans (inertiaTensor_diag_zero m Q)

/-- Explicit formula for the first principal moment `I 1` in a principal-axis frame. -/
theorem principalMoment_eq_diag_one (hdiag : inertiaTensor m Q = Matrix.diagonal I) :
    I 1 = ∑ i : ι, m i * (Q i 0 ^ 2 + Q i 2 ^ 2) := by
  simpa only [Matrix.diagonal_apply_eq] using
    (congrFun₂ hdiag 1 1).symm.trans (inertiaTensor_diag_one m Q)

/-- Explicit formula for the second principal moment `I 2` in a principal-axis frame. -/
theorem principalMoment_eq_diag_two (hdiag : inertiaTensor m Q = Matrix.diagonal I) :
    I 2 = ∑ i : ι, m i * (Q i 0 ^ 2 + Q i 1 ^ 2) := by
  simpa only [Matrix.diagonal_apply_eq] using
    (congrFun₂ hdiag 2 2).symm.trans (inertiaTensor_diag_two m Q)

/-- Explicit formulas for all three principal moments `(I 0, I 1, I 2)`. -/
theorem principalMoment_eq_diag (hdiag : inertiaTensor m Q = Matrix.diagonal I) :
    I 0 = ∑ i : ι, m i * (Q i 1 ^ 2 + Q i 2 ^ 2) ∧
      I 1 = ∑ i : ι, m i * (Q i 0 ^ 2 + Q i 2 ^ 2) ∧
      I 2 = ∑ i : ι, m i * (Q i 0 ^ 2 + Q i 1 ^ 2) :=
  ⟨principalMoment_eq_diag_zero hdiag, principalMoment_eq_diag_one hdiag,
    principalMoment_eq_diag_two hdiag⟩

/-- For nonnegative masses, every principal moment is nonnegative. -/
theorem principalMoment_nonneg (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (a : Fin 3) : 0 ≤ I a := by
  have hpsd := (inertiaTensor_posSemidef hm Q).diag_nonneg (i := a)
  rwa [hdiag, Matrix.diagonal_apply_eq] at hpsd

/-- Exact triangle identity $I_1 + I_2 - I_0 = 2 \sum_i m_i Q_{i, 0}^2$. -/
theorem principalMoment_triangle_zero (hdiag : inertiaTensor m Q = Matrix.diagonal I) :
    I 1 + I 2 - I 0 = 2 * ∑ i : ι, m i * Q i 0 ^ 2 := by
  rw [principalMoment_eq_diag_zero hdiag, principalMoment_eq_diag_one hdiag,
    principalMoment_eq_diag_two hdiag, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact triangle identity $I_2 + I_0 - I_1 = 2 \sum_i m_i Q_{i, 1}^2$. -/
theorem principalMoment_triangle_one (hdiag : inertiaTensor m Q = Matrix.diagonal I) :
    I 2 + I 0 - I 1 = 2 * ∑ i : ι, m i * Q i 1 ^ 2 := by
  rw [principalMoment_eq_diag_zero hdiag, principalMoment_eq_diag_one hdiag,
    principalMoment_eq_diag_two hdiag, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact triangle identity $I_0 + I_1 - I_2 = 2 \sum_i m_i Q_{i, 2}^2$. -/
theorem principalMoment_triangle_two (hdiag : inertiaTensor m Q = Matrix.diagonal I) :
    I 0 + I 1 - I 2 = 2 * ∑ i : ι, m i * Q i 2 ^ 2 := by
  rw [principalMoment_eq_diag_zero hdiag, principalMoment_eq_diag_one hdiag,
    principalMoment_eq_diag_two hdiag, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Triangle inequality $I_0 \le I_1 + I_2$ for nonnegative masses. -/
theorem principalMoment_le_add_zero (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) : I 0 ≤ I 1 + I 2 := by
  have hnonneg : 0 ≤ I 1 + I 2 - I 0 := by
    rw [principalMoment_triangle_zero hdiag]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (sq_nonneg _))
  linarith

/-- Triangle inequality $I_1 \le I_0 + I_2$ for nonnegative masses. -/
theorem principalMoment_le_add_one (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) : I 1 ≤ I 0 + I 2 := by
  have hnonneg : 0 ≤ I 2 + I 0 - I 1 := by
    rw [principalMoment_triangle_one hdiag]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (sq_nonneg _))
  linarith

/-- Triangle inequality $I_2 \le I_0 + I_1$ for nonnegative masses. -/
theorem principalMoment_le_add_two (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) : I 2 ≤ I 0 + I 1 := by
  have hnonneg : 0 ≤ I 0 + I 1 - I 2 := by
    rw [principalMoment_triangle_two hdiag]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (sq_nonneg _))
  linarith

private lemma dotProduct_sub_sq_eq_sum_erase (v : Fin 3 → ℝ) (a : Fin 3) :
    v ⬝ᵥ v - v a ^ 2 = ∑ k ∈ Finset.univ.erase a, v k ^ 2 := by
  have hsum : v ⬝ᵥ v = ∑ k : Fin 3, v k ^ 2 := by
    simp only [dotProduct, sq]
  rw [hsum, Finset.sum_erase_eq_sub (Finset.mem_univ a)]

private lemma mul_sq_eq_zero_of_principalMoment_eq_zero (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) {a b : Fin 3} (ha : I a = 0)
    (hba : b ≠ a) (i : ι) : m i * Q i b ^ 2 = 0 := by
  have hsum : ∑ j : ι, m j * (Q j ⬝ᵥ Q j - Q j a ^ 2) = 0 :=
    (principalMoment_eq_diag_apply hdiag a).symm.trans ha
  have hnonneg : ∀ j, 0 ≤ m j * (Q j ⬝ᵥ Q j - Q j a ^ 2) := fun j ↦ by
    rw [dotProduct_sub_sq_eq_sum_erase]
    exact mul_nonneg (hm j) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm : m i * (Q i ⬝ᵥ Q i - Q i a ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hsum i (Finset.mem_univ i)
  have hle : Q i b ^ 2 ≤ Q i ⬝ᵥ Q i - Q i a ^ 2 := by
    rw [dotProduct_sub_sq_eq_sum_erase]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (Q i k))
      (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
  have h0 : 0 ≤ m i * Q i b ^ 2 := mul_nonneg (hm i) (sq_nonneg _)
  have hle' : m i * Q i b ^ 2 ≤ m i * (Q i ⬝ᵥ Q i - Q i a ^ 2) :=
    mul_le_mul_of_nonneg_left hle (hm i)
  linarith

/-- For nonnegative masses, if one principal moment `I a` vanishes then the other two principal
moments are equal. -/
theorem principalMoment_eq_zero_eq_other (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) {a b c : Fin 3}
    (ha : I a = 0) (hb : b ≠ a) (hc : c ≠ a) : I b = I c := by
  rw [principalMoment_eq_diag_apply hdiag b, principalMoment_eq_diag_apply hdiag c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmb := mul_sq_eq_zero_of_principalMoment_eq_zero hm hdiag ha hb i
  have hmc := mul_sq_eq_zero_of_principalMoment_eq_zero hm hdiag ha hc i
  linarith

/-- For strictly positive masses, if a principal moment `I a` vanishes then all particles lie along
the `a`-th coordinate axis (`Q i b = 0` for `b ≠ a`) and the remaining two principal moments are
equal. -/
theorem principalMoment_eq_zero_imp (hm : ∀ i, 0 < m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) {a : Fin 3} (ha : I a = 0) :
    (∀ i, ∀ b, b ≠ a → Q i b = 0) ∧ (∀ b c, b ≠ a → c ≠ a → I b = I c) := by
  have hm0 : ∀ i, 0 ≤ m i := fun i ↦ (hm i).le
  refine ⟨fun i b hba ↦ ?_, fun b c hb hc ↦ principalMoment_eq_zero_eq_other hm0 hdiag ha hb hc⟩
  have hmul := mul_sq_eq_zero_of_principalMoment_eq_zero hm0 hdiag ha hba i
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (hm i).ne')

/-- For strictly positive masses, vanishing of `I a` forces every particle vector `Q i` to be a
scalar multiple of the `a`-th standard basis vector. -/
theorem principalMoment_eq_zero_collinear (hm : ∀ i, 0 < m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) {a : Fin 3} (ha : I a = 0) (i : ι) :
    Q i = Q i a • Pi.single a 1 := by
  have hcoord := (principalMoment_eq_zero_imp hm hdiag ha).1 i
  ext b
  by_cases hba : b = a
  · subst hba
    simp
  · simp [hba, hcoord b hba]

/-- For strictly positive masses, vanishing of `I a` forces all pairwise cross products
`Q i ⨯₃ Q j` to vanish. -/
theorem principalMoment_eq_zero_cross_eq_zero (hm : ∀ i, 0 < m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) {a : Fin 3} (ha : I a = 0) (i j : ι) :
    Q i ⨯₃ Q j = 0 := by
  rw [principalMoment_eq_zero_collinear hm hdiag ha i,
    principalMoment_eq_zero_collinear hm hdiag ha j, LinearMap.map_smul, LinearMap.map_smul₂,
    cross_self, smul_zero, smul_zero]

/-- Specialization of `Dynamics.principalMoment_eq_zero_imp` to `I 2 = 0`:
$Q_{i, 0} = Q_{i, 1} = 0$ for all $i$, and $I_0 = I_1$. -/
theorem principalMoment_two_eq_zero_imp (hm : ∀ i, 0 < m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h2 : I 2 = 0) :
    (∀ i, Q i 0 = 0 ∧ Q i 1 = 0) ∧ I 0 = I 1 := by
  obtain ⟨hc, he⟩ := principalMoment_eq_zero_imp hm hdiag h2
  exact ⟨fun i ↦ ⟨hc i 0 (by decide), hc i 1 (by decide)⟩, he 0 1 (by decide) (by decide)⟩

/-- Specialization of `Dynamics.principalMoment_eq_zero_imp` to `I 0 = 0`:
$Q_{i, 1} = Q_{i, 2} = 0$ for all $i$, and $I_1 = I_2$. -/
theorem principalMoment_zero_eq_zero_imp (hm : ∀ i, 0 < m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h0 : I 0 = 0) :
    (∀ i, Q i 1 = 0 ∧ Q i 2 = 0) ∧ I 1 = I 2 := by
  obtain ⟨hc, he⟩ := principalMoment_eq_zero_imp hm hdiag h0
  exact ⟨fun i ↦ ⟨hc i 1 (by decide), hc i 2 (by decide)⟩, he 1 2 (by decide) (by decide)⟩

/-- For nonnegative masses, if `I 1 ≠ I 2` then `0 < I 0`. -/
theorem principalMoment_zero_pos_of_ne (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h12 : I 1 ≠ I 2) : 0 < I 0 := by
  refine lt_of_le_of_ne (principalMoment_nonneg hm hdiag 0) ?_
  intro h0
  exact h12 (principalMoment_eq_zero_eq_other hm hdiag h0.symm (by decide) (by decide))

/-- For nonnegative masses, strictly increasing principal moments $I_0 < I_1 < I_2$ are all
strictly positive: $0 < I_0$, $0 < I_1$, and $0 < I_2$. -/
theorem principalMoment_pos_of_strictMono (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h01 : I 0 < I 1) (h12 : I 1 < I 2) :
    0 < I 0 ∧ 0 < I 1 ∧ 0 < I 2 := by
  have h0 : 0 < I 0 := principalMoment_zero_pos_of_ne hm hdiag h12.ne
  have h1 : 0 < I 1 := h0.trans h01
  exact ⟨h0, h1, h1.trans h12⟩

/-- For nonnegative masses, $I_1 < I_2$ implies $0 < I_0 + I_2 - I_1$. -/
theorem principalMoment_triangle_one_pos_of_lt (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h12 : I 1 < I 2) :
    0 < I 0 + I 2 - I 1 := by
  have h0 : 0 ≤ I 0 := principalMoment_nonneg hm hdiag 0
  linarith

/-- For nonnegative masses, $I_1 < I_2$ forces some particle to have nonzero `1`-coordinate. -/
theorem exists_coord_one_ne_zero_of_lt (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h12 : I 1 < I 2) :
    ∃ i, Q i 1 ≠ 0 := by
  by_contra hall
  push Not at hall
  have htri : I 2 + I 0 - I 1 = 0 := by
    rw [principalMoment_triangle_one hdiag]
    simp [hall]
  have hpos := principalMoment_triangle_one_pos_of_lt hm hdiag h12
  linarith

/-- For nonnegative masses, $I_0 < I_1$ forces some particle to have nonzero `0`-coordinate. -/
theorem exists_coord_zero_ne_zero_of_lt (hm : ∀ i, 0 ≤ m i)
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h01 : I 0 < I 1) :
    ∃ i, Q i 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  have htri : I 1 + I 2 - I 0 = 0 := by
    rw [principalMoment_triangle_zero hdiag]
    simp [hall]
  have h2 : 0 ≤ I 2 := principalMoment_nonneg hm hdiag 2
  linarith

/-- If `0 < I 2`, some particle has nonzero `0`- or `1`-coordinate. -/
theorem exists_coord_zero_or_one_ne_zero_of_two_pos
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h2 : 0 < I 2) :
    ∃ i, Q i 0 ≠ 0 ∨ Q i 1 ≠ 0 := by
  by_contra hall
  push Not at hall
  have hI2 : I 2 = 0 := by
    rw [principalMoment_eq_diag_two hdiag]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [(hall i).1, (hall i).2]
  linarith

/-- If any principal moment `I a` is positive, some particle has a nonzero coordinate `b ≠ a`. -/
theorem exists_coord_ne_zero_of_pos (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    {a : Fin 3} (ha : 0 < I a) : ∃ i, ∃ b, b ≠ a ∧ Q i b ≠ 0 := by
  by_contra hall
  push Not at hall
  have hIa : I a = 0 := by
    rw [principalMoment_eq_diag_apply hdiag a]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [dotProduct_sub_sq_eq_sum_erase]
    have hsum0 : ∑ k ∈ Finset.univ.erase a, Q i k ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hall i k (Finset.mem_erase.mp hk).1]
    rw [hsum0, mul_zero]
  linarith

end PrincipalMoments

/-! ### Kinetic energy and angular momentum bounds -/

section EnergeticBounds

/-- Twice the rotational kinetic energy in principal axes:
$\Omega \cdot (\mathrm{diag}(I)\Omega) = I_0 \Omega_0^2 + I_1 \Omega_1^2 + I_2 \Omega_2^2$. -/
theorem dotProduct_diagonal_mulVec (I Ω : Fin 3 → ℝ) :
    Ω ⬝ᵥ (Matrix.diagonal I *ᵥ Ω) = I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  ring

/-- Squared norm of angular momentum in principal axes:
$|\mathrm{diag}(I)\Omega|^2 = I_0^2 \Omega_0^2 + I_1^2 \Omega_1^2 + I_2^2 \Omega_2^2$. -/
theorem diagonal_mulVec_dotProduct_self (I Ω : Fin 3 → ℝ) :
    (Matrix.diagonal I *ᵥ Ω) ⬝ᵥ (Matrix.diagonal I *ᵥ Ω) =
      I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  ring

/-- Exact identity for $|C|^2 - I_0 (2K)$ in principal axes. -/
theorem normSq_angularMomentum_sub_mul_zero (I Ω : Fin 3 → ℝ) :
    (I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2) -
        I 0 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2) =
      I 1 * (I 1 - I 0) * Ω 1 ^ 2 + I 2 * (I 2 - I 0) * Ω 2 ^ 2 := by
  ring

/-- Exact identity for $I_2 (2K) - |C|^2$ in principal axes. -/
theorem mul_two_kineticEnergy_sub_normSq_angularMomentum (I Ω : Fin 3 → ℝ) :
    I 2 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2) -
        (I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2) =
      I 0 * (I 2 - I 0) * Ω 0 ^ 2 + I 1 * (I 2 - I 1) * Ω 1 ^ 2 := by
  ring

/-- Exact identity for $|C|^2 - I_1 (2K)$ in principal axes. -/
theorem normSq_angularMomentum_sub_mul_one (I Ω : Fin 3 → ℝ) :
    (I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2) -
        I 1 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2) =
      I 2 * (I 2 - I 1) * Ω 2 ^ 2 - I 0 * (I 1 - I 0) * Ω 0 ^ 2 := by
  ring

/-- Fundamental kinetic-energy vs. angular-momentum inequality for sorted nonnegative principal
moments $0 \le I_0 \le I_1 \le I_2$: $I_0 (2K) \le |C|^2 \le I_2 (2K)$. -/
theorem kineticEnergy_mul_le_normSq_angularMomentum
    {I : Fin 3 → ℝ} (h0 : 0 ≤ I 0) (h01 : I 0 ≤ I 1) (h12 : I 1 ≤ I 2) (Ω : Fin 3 → ℝ) :
    I 0 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2) ≤
        I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2 ∧
      I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2 ≤
        I 2 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2) := by
  have h1 : 0 ≤ I 1 := h0.trans h01
  have h2 : 0 ≤ I 2 := h1.trans h12
  have hlow : 0 ≤ I 1 * (I 1 - I 0) * Ω 1 ^ 2 + I 2 * (I 2 - I 0) * Ω 2 ^ 2 :=
    add_nonneg
      (mul_nonneg (mul_nonneg h1 (sub_nonneg.mpr h01)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg h2 (sub_nonneg.mpr (h01.trans h12))) (sq_nonneg _))
  have hhigh : 0 ≤ I 0 * (I 2 - I 0) * Ω 0 ^ 2 + I 1 * (I 2 - I 1) * Ω 1 ^ 2 :=
    add_nonneg
      (mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr (h01.trans h12))) (sq_nonneg _))
      (mul_nonneg (mul_nonneg h1 (sub_nonneg.mpr h12)) (sq_nonneg _))
  rw [← normSq_angularMomentum_sub_mul_zero] at hlow
  rw [← mul_two_kineticEnergy_sub_normSq_angularMomentum] at hhigh
  exact ⟨sub_nonneg.mp hlow, sub_nonneg.mp hhigh⟩

/-- Lower-endpoint rigidity: for $0 < I_0 < I_1 < I_2$, equality $|C|^2 = I_0 (2K)$ forces
$\Omega_1 = \Omega_2 = 0$. -/
theorem eq_zero_of_normSq_angularMomentum_eq_mul_zero
    {I Ω : Fin 3 → ℝ} (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heq : I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2 =
      I 0 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2)) :
    Ω 1 = 0 ∧ Ω 2 = 0 := by
  have h1 : 0 < I 1 := h0.trans h01
  have h2 : 0 < I 2 := h1.trans h12
  have hsum : I 1 * (I 1 - I 0) * Ω 1 ^ 2 + I 2 * (I 2 - I 0) * Ω 2 ^ 2 = 0 := by
    rw [← normSq_angularMomentum_sub_mul_zero, heq, sub_self]
  have ht1 : 0 ≤ I 1 * (I 1 - I 0) * Ω 1 ^ 2 :=
    mul_nonneg (mul_nonneg h1.le (sub_nonneg.mpr h01.le)) (sq_nonneg _)
  have ht2 : 0 ≤ I 2 * (I 2 - I 0) * Ω 2 ^ 2 :=
    mul_nonneg (mul_nonneg h2.le (sub_nonneg.mpr (h01.trans h12).le)) (sq_nonneg _)
  have hz1 : I 1 * (I 1 - I 0) * Ω 1 ^ 2 = 0 := by linarith
  have hz2 : I 2 * (I 2 - I 0) * Ω 2 ^ 2 = 0 := by linarith
  have hne1 : I 1 * (I 1 - I 0) ≠ 0 := mul_ne_zero h1.ne' (sub_pos.mpr h01).ne'
  have hne2 : I 2 * (I 2 - I 0) ≠ 0 := mul_ne_zero h2.ne' (sub_pos.mpr (h01.trans h12)).ne'
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hne1),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hne2)⟩

/-- Upper-endpoint rigidity: for $0 < I_0 < I_1 < I_2$, equality $|C|^2 = I_2 (2K)$ forces
$\Omega_0 = \Omega_1 = 0$. -/
theorem eq_zero_of_normSq_angularMomentum_eq_mul_two
    {I Ω : Fin 3 → ℝ} (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heq : I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2 =
      I 2 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2)) :
    Ω 0 = 0 ∧ Ω 1 = 0 := by
  have h1 : 0 < I 1 := h0.trans h01
  have hsum : I 0 * (I 2 - I 0) * Ω 0 ^ 2 + I 1 * (I 2 - I 1) * Ω 1 ^ 2 = 0 := by
    rw [← mul_two_kineticEnergy_sub_normSq_angularMomentum, heq, sub_self]
  have ht0 : 0 ≤ I 0 * (I 2 - I 0) * Ω 0 ^ 2 :=
    mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr (h01.trans h12).le)) (sq_nonneg _)
  have ht1 : 0 ≤ I 1 * (I 2 - I 1) * Ω 1 ^ 2 :=
    mul_nonneg (mul_nonneg h1.le (sub_nonneg.mpr h12.le)) (sq_nonneg _)
  have hz0 : I 0 * (I 2 - I 0) * Ω 0 ^ 2 = 0 := by linarith
  have hz1 : I 1 * (I 2 - I 1) * Ω 1 ^ 2 = 0 := by linarith
  have hne0 : I 0 * (I 2 - I 0) ≠ 0 := mul_ne_zero h0.ne' (sub_pos.mpr (h01.trans h12)).ne'
  have hne1 : I 1 * (I 2 - I 1) ≠ 0 := mul_ne_zero h1.ne' (sub_pos.mpr h12).ne'
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left hne0),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hne1)⟩

/-- Middle-axis equilibrium from kinetic energy alone: for positive `I 0` and `I 2`, if
$2K = I_1 \Omega_1^2$ then $\Omega_0 = \Omega_2 = 0$. -/
theorem eq_zero_of_kineticEnergy_eq_mid
    {I Ω : Fin 3 → ℝ} (h0 : 0 < I 0) (h2 : 0 < I 2)
    (heqK : I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2 = I 1 * Ω 1 ^ 2) :
    Ω 0 = 0 ∧ Ω 2 = 0 := by
  have hsum : I 0 * Ω 0 ^ 2 + I 2 * Ω 2 ^ 2 = 0 := by linarith
  have ht0 : 0 ≤ I 0 * Ω 0 ^ 2 := mul_nonneg h0.le (sq_nonneg _)
  have ht2 : 0 ≤ I 2 * Ω 2 ^ 2 := mul_nonneg h2.le (sq_nonneg _)
  have hz0 : I 0 * Ω 0 ^ 2 = 0 := by linarith
  have hz2 : I 2 * Ω 2 ^ 2 = 0 := by linarith
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left h0.ne'),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left h2.ne')⟩

/-- Middle-axis equilibrium rigidity: for nonzero `I 0` and `I 2`, if $|C|^2 = I_1 (2K)$ and
$2K = I_1 \Omega_1^2$, then $\Omega_0 = \Omega_2 = 0$. -/
theorem eq_zero_of_normSq_angularMomentum_eq_mul_one
    {I Ω : Fin 3 → ℝ} (h0 : I 0 ≠ 0) (h2 : I 2 ≠ 0)
    (heqC : I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2 =
      I 1 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2))
    (heqK : I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2 = I 1 * Ω 1 ^ 2) :
    Ω 0 = 0 ∧ Ω 2 = 0 := by
  have hsq : (I 0 * Ω 0) ^ 2 + (I 2 * Ω 2) ^ 2 = 0 := by
    have hmul : I 1 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2) = I 1 ^ 2 * Ω 1 ^ 2 := by
      rw [heqK]
      ring
    linarith
  have hz0 : (I 0 * Ω 0) ^ 2 = 0 := by linarith [sq_nonneg (I 0 * Ω 0), sq_nonneg (I 2 * Ω 2)]
  have hz2 : (I 2 * Ω 2) ^ 2 = 0 := by linarith [sq_nonneg (I 0 * Ω 0), sq_nonneg (I 2 * Ω 2)]
  exact ⟨(mul_eq_zero.mp (sq_eq_zero_iff.mp hz0)).resolve_left h0,
    (mul_eq_zero.mp (sq_eq_zero_iff.mp hz2)).resolve_left h2⟩

/-- Elimination of $\Omega_0^2$ in terms of $2K$, $|C|^2$, and $\Omega_1^2$. -/
theorem sq_zero_eq_of_energy_angularMomentum (I Ω : Fin 3 → ℝ) :
    I 0 * (I 2 - I 0) * Ω 0 ^ 2 =
      I 2 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2) -
        (I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2) -
        I 1 * (I 2 - I 1) * Ω 1 ^ 2 := by
  linarith [mul_two_kineticEnergy_sub_normSq_angularMomentum I Ω]

/-- Elimination of $\Omega_2^2$ in terms of $2K$, $|C|^2$, and $\Omega_1^2$. -/
theorem sq_two_eq_of_energy_angularMomentum (I Ω : Fin 3 → ℝ) :
    I 2 * (I 2 - I 0) * Ω 2 ^ 2 =
      (I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2) -
        I 0 * (I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2) -
        I 1 * (I 1 - I 0) * Ω 1 ^ 2 := by
  linarith [normSq_angularMomentum_sub_mul_zero I Ω]

end EnergeticBounds

/-! ### Positive and negative nontrivial witnesses -/

section Witnesses

/-- Positive witness: unit-mass particles at `(3, 0, 0)`, `(0, 2, 0)`, and `(0, 0, 1)` yield the
diagonal inertia tensor `Matrix.diagonal ![5, 10, 13]`. -/
theorem inertiaTensor_unit_asymmetric_witness :
    inertiaTensor (fun _ : Fin 3 ↦ (1 : ℝ)) ![ ![3, 0, 0], ![0, 2, 0], ![0, 0, 1] ] =
      Matrix.diagonal ![5, 10, 13] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [inertiaTensor_apply, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Positive nontrivial witness: a unit-mass three-body system with diagonal inertia tensor
having strictly positive, strictly increasing principal moments $0 < I_0 < I_1 < I_2$. -/
theorem exists_inertiaTensor_diagonal_strictMono_pos :
    ∃ (m : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (I : Fin 3 → ℝ),
      (∀ i, 0 < m i) ∧ inertiaTensor m q = Matrix.diagonal I ∧
        0 < I 0 ∧ I 0 < I 1 ∧ I 1 < I 2 := by
  refine ⟨fun _ ↦ 1, ![ ![3, 0, 0], ![0, 2, 0], ![0, 0, 1] ], ![5, 10, 13],
    fun _ ↦ zero_lt_one, inertiaTensor_unit_asymmetric_witness, ?_⟩
  norm_num

/-- Negative witness: unit-mass collinear particles at `(0, 0, 1)` and `(0, 0, -1)` yield the
diagonal inertia tensor `Matrix.diagonal ![2, 2, 0]`. -/
theorem inertiaTensor_unit_collinear_witness :
    inertiaTensor (fun _ : Fin 2 ↦ (1 : ℝ)) ![ ![0, 0, 1], ![0, 0, -1] ] =
      Matrix.diagonal ![2, 2, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [inertiaTensor_apply, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Negative nontrivial witness: a nontrivial unit-mass collinear two-body system whose
principal inertia tensor has $I_2 = 0$, $\neg (0 < I_2)$, and $I_0 = I_1$. -/
theorem exists_inertiaTensor_diagonal_two_eq_zero :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → Fin 3 → ℝ) (I : Fin 3 → ℝ),
      (∀ i, 0 < m i) ∧ (∃ i, q i ≠ 0) ∧ inertiaTensor m q = Matrix.diagonal I ∧
        I 2 = 0 ∧ ¬ 0 < I 2 ∧ I 0 = I 1 := by
  refine ⟨fun _ ↦ 1, ![ ![0, 0, 1], ![0, 0, -1] ], ![2, 2, 0], fun _ ↦ zero_lt_one, ⟨0, ?_⟩,
    inertiaTensor_unit_collinear_witness, ?_⟩
  · intro h
    have h2 := congrFun h 2
    simp at h2
  · norm_num

end Witnesses

end Dynamics
