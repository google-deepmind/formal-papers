module

public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Frobenius Projection onto Symmetric Fixed-Determinant $2 \times 2$ Matrices

This module develops the exact Frobenius metric projection theory onto the $2 \times 2$ real
symmetric fixed-determinant hyperbola `Matrix.detHyperbolaSet C = {P | P.IsSymm ∧ P.det = C}` and
its symmetric positive-definite branch
`Matrix.spdDetHyperbolaSet C = {P | P.PosDef ∧ P.det = C}`.

We prove closedness, nonemptiness characterizations, orthogonal conjugation invariance of
constraint sets and Frobenius projections, the symmetric-part Pythagorean decomposition reducing
arbitrary $D$ to `Matrix.symmPart D`, planar rotation diagonalization via `Matrix.rot2` with the
exact squared-Frobenius eigenbasis formula, global minimization, quartic first-order stationarity,
and off-axis uniqueness for the 1D hyperbola objective `Matrix.hyperbolaObj`. We then establish
both the unconditional existential-eigenbasis diagonalization theorem for arbitrary symmetric $D$,
the universal-eigenbasis diagonalization theorem when $\lambda_1 \neq \lambda_2$, singleton
uniqueness whenever $|\lambda_1| \neq |\lambda_2|$ (and $\lambda_1 \neq \lambda_2$ on the SPD
branch), and an explicit repeated-eigenvalue counterexample at $D = 10 I_2$, $C = 1$ exhibiting a
non-diagonal projection in the standard eigenbasis.

## Main declarations

* Constraint sets: `Matrix.detHyperbolaSet`, `Matrix.spdDetHyperbolaSet`,
  `Matrix.spdDetHyperbolaSet_subset_detHyperbolaSet`, `Matrix.isClosed_detHyperbolaSet`,
  `Matrix.isClosed_spdDetHyperbolaSet`, `Matrix.detHyperbolaSet_nonempty`,
  `Matrix.spdDetHyperbolaSet_nonempty_iff`, `Matrix.exists_notMem_detHyperbolaSet`,
  `Matrix.neg_one_notMem_spdDetHyperbolaSet`.
* Orthogonal conjugation & symmetric-part decomposition: `Matrix.frobenius_norm_conj_orthogonal`,
  `Matrix.orthogonal_conj_mem_detHyperbolaSet_iff`,
  `Matrix.orthogonal_conj_mem_spdDetHyperbolaSet_iff`,
  `Matrix.orthogonal_conj_mem_metricProjSet_detHyperbolaSet_iff`,
  `Matrix.orthogonal_conj_mem_metricProjSet_spdDetHyperbolaSet_iff`, `Matrix.symmPart`,
  `Matrix.frobenius_dist_sq_eq_symmPart_add`, `Matrix.frobenius_dist_sq_eq_symmPart_add_fin2`,
  `Matrix.metricProjSet_detHyperbolaSet_eq_symmPart`,
  `Matrix.metricProjSet_spdDetHyperbolaSet_eq_symmPart`.
* Planar rotations & 1D hyperbola objective: `Matrix.rot2`, `Matrix.rot2_mem_orthogonalGroup`,
  `Matrix.IsSymm.exists_rot2_diagonal`, `Matrix.hyperbolaObj`,
  `Matrix.frobenius_norm_sq_rot2_diagonal_sub_diagonal`,
  `Matrix.frobenius_norm_sq_rot2_detHyperbola_sub_diagonal`,
  `Matrix.exists_isMinOn_hyperbolaObj_ne_zero`, `Matrix.exists_isMinOn_hyperbolaObj_pos`,
  `Matrix.hasDerivAt_hyperbolaObj`, `Matrix.quartic_eq_zero_of_isLocalMinOn_hyperbolaObj_ne_zero`,
  `Matrix.isMinOn_hyperbolaObj_ne_zero_unique`, `Matrix.isMinOn_hyperbolaObj_pos_unique`.
* Matrix projection diagonalization, existence, uniqueness, and counterexample:
  `Matrix.metricProjSet_detHyperbolaSet_nonempty`,
  `Matrix.metricProjSet_spdDetHyperbolaSet_nonempty`,
  `Matrix.orthogonal_diagonal_mem_metricProjSet_detHyperbolaSet`,
  `Matrix.exists_orthogonal_diagonal_of_mem_metricProjSet_detHyperbolaSet`,
  `Matrix.exists_diagonal_of_mem_metricProjSet_detHyperbolaSet_of_ne`,
  `Matrix.exists_orthogonal_diagonal_of_mem_metricProjSet_spdDetHyperbolaSet`,
  `Matrix.exists_diagonal_of_mem_metricProjSet_spdDetHyperbolaSet_of_ne`,
  `Matrix.exists_metricProjSet_detHyperbolaSet_eq_singleton`,
  `Matrix.exists_metricProjSet_spdDetHyperbolaSet_eq_singleton`,
  `Matrix.repeatedEigenvalue_nonDiagonal_mem_metricProjSet_detHyperbolaSet`.

## References

* G. V. Carvalho, M. J. H. Anthonissen, J. H. M. ten Thije Boonkkamp, L. Kusch, K. Mitra, et
  al., *A Mixed Elliptic--Hyperbolic Monge--Ampère Problem: Modeling and a Least-Squares
  Solver*, arXiv:2610.23544 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Fixed-determinant symmetric and SPD constraint sets -/

section ConstraintSets

/-- The set of real $2 \times 2$ symmetric matrices with determinant equal to `C`:
$\{P \in \mathbb{R}^{2 \times 2} \mid P^\top = P,\ \det P = C\}$. -/
def detHyperbolaSet (C : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {P | P.IsSymm ∧ P.det = C}

/-- Definitional expansion of `Matrix.detHyperbolaSet`. -/
theorem detHyperbolaSet_def (C : ℝ) :
    detHyperbolaSet C = {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = C} := rfl

/-- Membership criterion for `Matrix.detHyperbolaSet`. -/
@[simp, grind =]
theorem mem_detHyperbolaSet_iff {C : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} :
    P ∈ detHyperbolaSet C ↔ P.IsSymm ∧ P.det = C := Iff.rfl

/-- The set of real $2 \times 2$ symmetric positive-definite matrices with determinant equal to `C`:
$\{P \in \mathbb{R}^{2 \times 2} \mid P \succ 0,\ \det P = C\}$. -/
def spdDetHyperbolaSet (C : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {P | P.PosDef ∧ P.det = C}

/-- Definitional expansion of `Matrix.spdDetHyperbolaSet`. -/
theorem spdDetHyperbolaSet_def (C : ℝ) :
    spdDetHyperbolaSet C = {P : Matrix (Fin 2) (Fin 2) ℝ | P.PosDef ∧ P.det = C} := rfl

/-- Membership criterion for `Matrix.spdDetHyperbolaSet`. -/
@[simp, grind =]
theorem mem_spdDetHyperbolaSet_iff {C : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} :
    P ∈ spdDetHyperbolaSet C ↔ P.PosDef ∧ P.det = C := Iff.rfl

/-- Every positive-definite matrix in `spdDetHyperbolaSet C` belongs to `detHyperbolaSet C`. -/
theorem spdDetHyperbolaSet_subset_detHyperbolaSet (C : ℝ) :
    spdDetHyperbolaSet C ⊆ detHyperbolaSet C :=
  fun _ ⟨hP, hdet⟩ ↦
    ⟨by rw [IsSymm]; simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian, hdet⟩

/-- `Matrix.detHyperbolaSet C` is closed in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isClosed_detHyperbolaSet (C : ℝ) : IsClosed (detHyperbolaSet C) := by
  have hsymm : IsClosed {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm} := by
    rw [show {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm} =
        (fun P : Matrix (Fin 2) (Fin 2) ℝ ↦ Pᵀ - P) ⁻¹' {0} by
      ext P; simp [IsSymm, sub_eq_zero]]
    exact isClosed_singleton.preimage (continuous_id.matrix_transpose.sub continuous_id)
  exact hsymm.inter (isClosed_singleton.preimage continuous_id.matrix_det)

/-- For `C > 0`, a symmetric $2 \times 2$ matrix with determinant `C` is positive definite if and
only if its `(0, 0)` entry is nonnegative (equivalently strictly positive). -/
theorem mem_spdDetHyperbolaSet_iff_mem_detHyperbolaSet_and_nonneg {C : ℝ} (hC : 0 < C)
    {P : Matrix (Fin 2) (Fin 2) ℝ} :
    P ∈ spdDetHyperbolaSet C ↔ P ∈ detHyperbolaSet C ∧ 0 ≤ P 0 0 := by
  refine ⟨fun hP ↦ ⟨spdDetHyperbolaSet_subset_detHyperbolaSet C hP, ?_⟩,
    fun ⟨⟨hSymm, hdet⟩, h00⟩ ↦ ⟨?_, hdet⟩⟩
  · have hpos := (posDef_iff_dotProduct_mulVec.mp hP.1).2 (x := Pi.single (0 : Fin 2) (1 : ℝ))
      (by intro h; have := congr_fun h 0; simp at this)
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using hpos.le
  · have h10 : P 1 0 = P 0 1 := by simpa [transpose_apply] using congr_fun (congr_fun hSymm 0) 1
    have hdet' : P 0 0 * P 1 1 - P 0 1 ^ 2 = C := by
      rw [det_fin_two, h10, ← sq] at hdet; exact hdet
    have h00_pos : 0 < P 0 0 := lt_of_le_of_ne h00 fun h0 ↦ by
      rw [← h0, zero_mul, zero_sub] at hdet'; nlinarith [sq_nonneg (P 0 1)]
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hSymm.eq, fun x hx ↦ ?_⟩
    have hquad : P 0 0 * (star x ⬝ᵥ P *ᵥ x) =
        (P 0 0 * x 0 + P 0 1 * x 1) ^ 2 + C * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, h10]; nlinarith [hdet']
    have hpos_prod : 0 < P 0 0 * (star x ⬝ᵥ P *ᵥ x) := by
      rw [hquad]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
        rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero h00_pos.ne' hx0)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hC (sq_pos_of_ne_zero hx1))
    exact pos_of_mul_pos_right hpos_prod h00_pos.le

/-- For `C > 0`, `Matrix.spdDetHyperbolaSet C` is closed in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isClosed_spdDetHyperbolaSet {C : ℝ} (hC : 0 < C) : IsClosed (spdDetHyperbolaSet C) := by
  rw [show spdDetHyperbolaSet C =
      detHyperbolaSet C ∩ (fun P : Matrix (Fin 2) (Fin 2) ℝ ↦ P 0 0) ⁻¹' Set.Ici 0 by
    ext P; simp [mem_spdDetHyperbolaSet_iff_mem_detHyperbolaSet_and_nonneg hC]]
  exact (isClosed_detHyperbolaSet C).inter
    (isClosed_Ici.preimage ((continuous_apply 0).comp (continuous_apply 0)))

/-- `Matrix.detHyperbolaSet C` is always nonempty (witnessed by `!![1, 0; 0, C]`). -/
theorem detHyperbolaSet_nonempty (C : ℝ) : (detHyperbolaSet C).Nonempty :=
  ⟨!![1, 0; 0, C], by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp [det_fin_two]⟩

/-- `Matrix.spdDetHyperbolaSet C` is nonempty if and only if `0 < C`. -/
theorem spdDetHyperbolaSet_nonempty_iff (C : ℝ) :
    (spdDetHyperbolaSet C).Nonempty ↔ 0 < C :=
  ⟨fun ⟨_, hP, hdet⟩ ↦ hdet ▸ hP.det_pos, fun hC ↦
    ⟨!![1, 0; 0, C], (mem_spdDetHyperbolaSet_iff_mem_detHyperbolaSet_and_nonneg hC).mpr
      ⟨⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp [det_fin_two]⟩, by simp⟩⟩⟩

/-- Negative witness: for every `C`, there exists a matrix outside `detHyperbolaSet C`. -/
theorem exists_notMem_detHyperbolaSet (C : ℝ) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P ∉ detHyperbolaSet C :=
  ⟨!![0, 1; 0, 0], fun ⟨hSymm, _⟩ ↦ by have h := congr_fun (congr_fun hSymm 0) 1; simp at h⟩

/-- Negative witness: `-1` never belongs to `spdDetHyperbolaSet C`. -/
theorem neg_one_notMem_spdDetHyperbolaSet (C : ℝ) :
    (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ spdDetHyperbolaSet C := by
  rintro ⟨hP, _⟩
  have h := (posDef_iff_dotProduct_mulVec.mp hP).2 (x := Pi.single (0 : Fin 2) (1 : ℝ))
    (by intro h0; have := congr_fun h0 0; simp at this)
  simp [dotProduct, mulVec, Fin.sum_univ_two] at h
  norm_num at h

end ConstraintSets

/-! ### 2. Orthogonal conjugation invariance -/

section OrthogonalInvariance

open scoped Matrix.Norms.Frobenius

private lemma isSymm_orthogonal_conj {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (U : Matrix n n ℝ) : (Uᵀ * P * U).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]

private lemma isSymm_orthogonal_conj_right {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.IsSymm) (U : Matrix n n ℝ) : (U * P * Uᵀ).IsSymm := by
  simpa only [transpose_transpose] using isSymm_orthogonal_conj hP Uᵀ

/-- Orthogonal conjugation `Uᵀ * P * U` preserves symmetry (equivalence form). -/
theorem orthogonal_conj_isSymm_iff {n : Type*} [Fintype n] [DecidableEq n] {U P : Matrix n n ℝ}
    (hU : U ∈ orthogonalGroup n ℝ) : (Uᵀ * P * U).IsSymm ↔ P.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ isSymm_orthogonal_conj h U⟩
  have hUt : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU
  have hrec : U * (Uᵀ * P * U) * Uᵀ = P := by
    simp only [Matrix.mul_assoc, hUt, Matrix.mul_one, ← Matrix.mul_assoc U Uᵀ, Matrix.one_mul]
  exact hrec ▸ isSymm_orthogonal_conj_right h U

/-- Orthogonal conjugation preserves determinant. -/
theorem det_orthogonal_conj {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℝ}
    (hU : U ∈ orthogonalGroup n ℝ) (P : Matrix n n ℝ) : (Uᵀ * P * U).det = P.det := by
  have hUl : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, hUl, det_one, one_mul]

/-- Right-transpose orthogonal conjugation preserves determinant. -/
theorem det_orthogonal_conj_right {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℝ}
    (hU : U ∈ orthogonalGroup n ℝ) (P : Matrix n n ℝ) : (U * P * Uᵀ).det = P.det := by
  have hUr : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, hUr, det_one, one_mul]

/-- Orthogonal conjugation preserves positive definiteness. -/
theorem orthogonal_conj_posDef_iff {n : Type*} [Fintype n] [DecidableEq n] {U P : Matrix n n ℝ}
    (hU : U ∈ orthogonalGroup n ℝ) : (Uᵀ * P * U).PosDef ↔ P.PosDef := by
  have hunit : IsUnit U := Unitary.isUnit_coe (U := (⟨U, hU⟩ : unitaryGroup n ℝ))
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Matrix.IsUnit.posDef_star_left_conjugate_iff hunit (x := P)

/-- Right-transpose orthogonal conjugation preserves positive definiteness. -/
theorem orthogonal_conj_right_posDef_iff {n : Type*} [Fintype n] [DecidableEq n]
    {U P : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) : (U * P * Uᵀ).PosDef ↔ P.PosDef := by
  have hunit : IsUnit U := Unitary.isUnit_coe (U := (⟨U, hU⟩ : unitaryGroup n ℝ))
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Matrix.IsUnit.posDef_star_right_conjugate_iff hunit (x := P)

/-- Orthogonal conjugation preserves the squared real Frobenius norm. -/
theorem frobenius_norm_sq_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (A : Matrix n n ℝ) :
    ‖Uᵀ * A * U‖ ^ 2 = ‖A‖ ^ 2 := by
  have hUr : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU
  have hnorm (B : Matrix n n ℝ) : ‖B‖ ^ 2 = (Bᵀ * B).trace := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      frobenius_inner_eq_trace_conjTranspose_mul B B
  rw [hnorm, hnorm]
  have hmul : (Uᵀ * A * U)ᵀ * (Uᵀ * A * U) = Uᵀ * (Aᵀ * A) * U := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᵀ, hUr, Matrix.one_mul]
  rw [hmul, trace_mul_cycle, hUr, Matrix.one_mul]

/-- Orthogonal conjugation preserves the real Frobenius norm. -/
theorem frobenius_norm_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (A : Matrix n n ℝ) :
    ‖Uᵀ * A * U‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_conj_orthogonal hU A)

/-- Right-transpose orthogonal conjugation preserves the real Frobenius norm. -/
theorem frobenius_norm_conj_orthogonal_right {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (A : Matrix n n ℝ) :
    ‖U * A * Uᵀ‖ = ‖A‖ := by
  have hUt : Uᵀ ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp hU
  simpa only [transpose_transpose] using frobenius_norm_conj_orthogonal hUt A

/-- Orthogonal conjugation preserves the Frobenius distance `‖P - D‖`. -/
theorem frobenius_dist_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (P D : Matrix n n ℝ) :
    ‖Uᵀ * P * U - Uᵀ * D * U‖ = ‖P - D‖ := by
  rw [show Uᵀ * P * U - Uᵀ * D * U = Uᵀ * (P - D) * U by rw [Matrix.mul_sub, Matrix.sub_mul],
    frobenius_norm_conj_orthogonal hU]

/-- Orthogonal conjugation preserves membership in `detHyperbolaSet C`. -/
theorem orthogonal_conj_mem_detHyperbolaSet_iff {C : ℝ} {U P : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : U ∈ orthogonalGroup (Fin 2) ℝ) :
    Uᵀ * P * U ∈ detHyperbolaSet C ↔ P ∈ detHyperbolaSet C := by
  simp only [mem_detHyperbolaSet_iff, orthogonal_conj_isSymm_iff hU, det_orthogonal_conj hU]

/-- Orthogonal conjugation preserves membership in `spdDetHyperbolaSet C`. -/
theorem orthogonal_conj_mem_spdDetHyperbolaSet_iff {C : ℝ} {U P : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : U ∈ orthogonalGroup (Fin 2) ℝ) :
    Uᵀ * P * U ∈ spdDetHyperbolaSet C ↔ P ∈ spdDetHyperbolaSet C := by
  simp only [mem_spdDetHyperbolaSet_iff, orthogonal_conj_posDef_iff hU, det_orthogonal_conj hU]

private lemma orthogonal_conj_mem_metricProjSet_iff_of_inv {S : Set (Matrix (Fin 2) (Fin 2) ℝ)}
    {U P D : Matrix (Fin 2) (Fin 2) ℝ} (hU : U ∈ orthogonalGroup (Fin 2) ℝ)
    (hS : ∀ Z, Uᵀ * Z * U ∈ S ↔ Z ∈ S) :
    Uᵀ * P * U ∈ NormedSpace.metricProjSet S (Uᵀ * D * U) ↔
      P ∈ NormedSpace.metricProjSet S D := by
  by_cases hne : S.Nonempty
  · have hUl : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne,
      NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne, hS P]
    refine and_congr_right fun _ ↦ ⟨fun h Z hZ ↦ ?_, fun h Z hZ ↦ ?_⟩
    · have hle := h (Uᵀ * Z * U) ((hS Z).mpr hZ)
      rwa [frobenius_dist_conj_orthogonal hU D P, frobenius_dist_conj_orthogonal hU D Z] at hle
    · have hrec : Uᵀ * (U * Z * Uᵀ) * U = Z := by
        simp only [Matrix.mul_assoc, hUl, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U, Matrix.one_mul]
      have hdZ : ‖Uᵀ * D * U - Z‖ = ‖D - U * Z * Uᵀ‖ := by
        conv_lhs => rw [← hrec]
        exact frobenius_dist_conj_orthogonal hU D (U * Z * Uᵀ)
      rw [frobenius_dist_conj_orthogonal hU D P, hdZ]
      exact h (U * Z * Uᵀ) ((hS (U * Z * Uᵀ)).mp (hrec.symm ▸ hZ))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Orthogonal conjugation equivariance of Frobenius metric projection onto `detHyperbolaSet C`. -/
theorem orthogonal_conj_mem_metricProjSet_detHyperbolaSet_iff {C : ℝ}
    {U P D : Matrix (Fin 2) (Fin 2) ℝ} (hU : U ∈ orthogonalGroup (Fin 2) ℝ) :
    Uᵀ * P * U ∈ NormedSpace.metricProjSet (detHyperbolaSet C) (Uᵀ * D * U) ↔
      P ∈ NormedSpace.metricProjSet (detHyperbolaSet C) D :=
  orthogonal_conj_mem_metricProjSet_iff_of_inv hU
    (fun _ ↦ orthogonal_conj_mem_detHyperbolaSet_iff hU)

/-- Orthogonal conjugation equivariance of Frobenius metric projection onto
`spdDetHyperbolaSet C`. -/
theorem orthogonal_conj_mem_metricProjSet_spdDetHyperbolaSet_iff {C : ℝ}
    {U P D : Matrix (Fin 2) (Fin 2) ℝ} (hU : U ∈ orthogonalGroup (Fin 2) ℝ) :
    Uᵀ * P * U ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet C) (Uᵀ * D * U) ↔
      P ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet C) D :=
  orthogonal_conj_mem_metricProjSet_iff_of_inv hU
    (fun _ ↦ orthogonal_conj_mem_spdDetHyperbolaSet_iff hU)

end OrthogonalInvariance

/-! ### 3. Symmetric-part Pythagorean decomposition -/

section SymmPart

open scoped Matrix.Norms.Frobenius

/-- The symmetric part $\frac{1}{2}(D + D^\top)$ of a square real matrix `D`. -/
noncomputable def symmPart {n : Type*} (D : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (D + Dᵀ)

/-- Definitional expansion of `Matrix.symmPart`. -/
theorem symmPart_def {n : Type*} (D : Matrix n n ℝ) :
    symmPart D = (1 / 2 : ℝ) • (D + Dᵀ) := rfl

/-- Entrywise formula for `Matrix.symmPart`. -/
@[simp, grind =]
theorem symmPart_apply {n : Type*} (D : Matrix n n ℝ) (i j : n) :
    symmPart D i j = (1 / 2 : ℝ) * (D i j + D j i) := rfl

/-- `Matrix.symmPart D` is always symmetric. -/
@[simp]
theorem isSymm_symmPart {n : Type*} (D : Matrix n n ℝ) : (symmPart D).IsSymm := by
  ext i j; simp [symmPart_apply, add_comm]

/-- A symmetric matrix equals its own symmetric part. -/
@[simp]
theorem symmPart_eq_self_of_isSymm {n : Type*} {D : Matrix n n ℝ} (hD : D.IsSymm) :
    symmPart D = D := by
  ext i j
  have hij : D j i = D i j := by simpa [transpose_apply] using congr_fun (congr_fun hD i) j
  simp [symmPart_apply, hij]; ring

/-- Orthogonal conjugation commutes with `Matrix.symmPart`. -/
theorem symmPart_orthogonal_conj {n : Type*} [Fintype n] (U D : Matrix n n ℝ) :
    symmPart (Uᵀ * D * U) = Uᵀ * symmPart D * U := by
  rw [symmPart_def, symmPart_def, transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- General Frobenius Pythagorean decomposition along the symmetric part: for any symmetric `P`,
$\|P - D\|_F^2 = \|P - \mathrm{symmPart}(D)\|_F^2 + \|D - \mathrm{symmPart}(D)\|_F^2$. -/
theorem frobenius_dist_sq_eq_symmPart_add {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.IsSymm) (D : Matrix n n ℝ) :
    ‖P - D‖ ^ 2 = ‖P - symmPart D‖ ^ 2 + ‖D - symmPart D‖ ^ 2 := by
  have hsplit : P - D = (P - symmPart D) - (D - symmPart D) := by abel
  rw [hsplit, norm_sub_sq_real]
  have horth : ⟪P - symmPart D, D - symmPart D⟫_ℝ = 0 := by
    rw [frobenius_real_inner_eq_sum_mul]
    have hswap : ∑ i : n, ∑ j : n, (P - symmPart D) i j * (D - symmPart D) i j =
        -(∑ i : n, ∑ j : n, (P - symmPart D) i j * (D - symmPart D) i j) := by
      conv_rhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hPij : P i j = P j i := by
        simpa [transpose_apply] using congr_fun (congr_fun hP j) i
      change (P i j - (1 / 2 : ℝ) * (D i j + D j i)) * (D i j - (1 / 2 : ℝ) * (D i j + D j i)) =
        -((P j i - (1 / 2 : ℝ) * (D j i + D i j)) * (D j i - (1 / 2 : ℝ) * (D j i + D i j)))
      rw [hPij]; ring
    linarith
  rw [horth]; ring

/-- $2 \times 2$ Frobenius Pythagorean decomposition along `Matrix.symmPart`:
for any symmetric $2 \times 2$ matrix `P`,
$\|P - D\|_F^2 = \|P - \mathrm{symmPart}(D)\|_F^2 + \frac{1}{2}(D_{01} - D_{10})^2$. -/
theorem frobenius_dist_sq_eq_symmPart_add_fin2 {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsSymm) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖P - D‖ ^ 2 = ‖P - symmPart D‖ ^ 2 + (1 / 2 : ℝ) * (D 0 1 - D 1 0) ^ 2 := by
  rw [frobenius_dist_sq_eq_symmPart_add hP D]
  congr 1
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two]
  change (D 0 0 - (1 / 2 : ℝ) * (D 0 0 + D 0 0)) * (D 0 0 - (1 / 2 : ℝ) * (D 0 0 + D 0 0)) +
      (D 0 1 - (1 / 2 : ℝ) * (D 0 1 + D 1 0)) * (D 0 1 - (1 / 2 : ℝ) * (D 0 1 + D 1 0)) +
      ((D 1 0 - (1 / 2 : ℝ) * (D 1 0 + D 0 1)) * (D 1 0 - (1 / 2 : ℝ) * (D 1 0 + D 0 1)) +
      (D 1 1 - (1 / 2 : ℝ) * (D 1 1 + D 1 1)) * (D 1 1 - (1 / 2 : ℝ) * (D 1 1 + D 1 1))) =
    (1 / 2 : ℝ) * (D 0 1 - D 1 0) ^ 2
  ring

/-- Metric projection onto any subset `S` of symmetric real matrices depends only on
`Matrix.symmPart D`. -/
theorem metricProjSet_eq_symmPart_of_subset_isSymm {n : Type*} [Fintype n]
    {S : Set (Matrix n n ℝ)} (hS : ∀ P ∈ S, P.IsSymm) (D : Matrix n n ℝ) :
    NormedSpace.metricProjSet S D = NormedSpace.metricProjSet S (symmPart D) := by
  by_cases hne : S.Nonempty
  · ext P
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne,
      NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne]
    refine and_congr_right fun hPS ↦ forall₂_congr fun Z hZS ↦ ?_
    rw [norm_sub_rev D P, norm_sub_rev D Z, norm_sub_rev (symmPart D) P,
      norm_sub_rev (symmPart D) Z, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      frobenius_dist_sq_eq_symmPart_add (hS P hPS) D,
      frobenius_dist_sq_eq_symmPart_add (hS Z hZS) D, add_le_add_iff_right]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Frobenius metric projection onto `detHyperbolaSet C` reduces to `symmPart D`. -/
theorem metricProjSet_detHyperbolaSet_eq_symmPart (C : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    NormedSpace.metricProjSet (detHyperbolaSet C) D =
      NormedSpace.metricProjSet (detHyperbolaSet C) (symmPart D) :=
  metricProjSet_eq_symmPart_of_subset_isSymm (fun _ h ↦ (mem_detHyperbolaSet_iff.mp h).1) D

/-- Frobenius metric projection onto `spdDetHyperbolaSet C` reduces to `symmPart D`. -/
theorem metricProjSet_spdDetHyperbolaSet_eq_symmPart (C : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    NormedSpace.metricProjSet (spdDetHyperbolaSet C) D =
      NormedSpace.metricProjSet (spdDetHyperbolaSet C) (symmPart D) :=
  metricProjSet_eq_symmPart_of_subset_isSymm
    (fun _ h ↦ (mem_detHyperbolaSet_iff.mp (spdDetHyperbolaSet_subset_detHyperbolaSet C h)).1) D

end SymmPart

/-! ### 4. Planar rotation diagonalization and 1D hyperbola objective -/

section Rot2AndHyperbola

open scoped Matrix.Norms.Frobenius

/-- The planar $2 \times 2$ rotation matrix
$\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Definitional expansion of `Matrix.rot2`. -/
theorem rot2_def (θ : ℝ) :
    rot2 θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl

@[simp, grind =]
theorem rot2_zero_zero (θ : ℝ) : rot2 θ 0 0 = Real.cos θ := rfl

@[simp, grind =]
theorem rot2_zero_one (θ : ℝ) : rot2 θ 0 1 = -Real.sin θ := rfl

@[simp, grind =]
theorem rot2_one_zero (θ : ℝ) : rot2 θ 1 0 = Real.sin θ := rfl

@[simp, grind =]
theorem rot2_one_one (θ : ℝ) : rot2 θ 1 1 = Real.cos θ := rfl

/-- Rotation by `0` is the identity matrix. -/
@[simp]
theorem rot2_zero : rot2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The transpose of `rot2 θ` is `rot2 (-θ)`. -/
@[simp]
theorem rot2_transpose (θ : ℝ) : (rot2 θ)ᵀ = rot2 (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Composition of planar rotations adds their angles. -/
theorem rot2_mul_rot2 (θ φ : ℝ) : rot2 θ * rot2 φ = rot2 (θ + φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Every planar rotation `rot2 θ` has determinant `1`. -/
@[simp]
theorem det_rot2 (θ : ℝ) : (rot2 θ).det = 1 := by
  rw [det_fin_two]
  simp only [rot2_zero_zero, rot2_zero_one, rot2_one_zero, rot2_one_one]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Every planar rotation `rot2 θ` belongs to `orthogonalGroup (Fin 2) ℝ`. -/
theorem rot2_mem_orthogonalGroup (θ : ℝ) : rot2 θ ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff, rot2_transpose, rot2_mul_rot2, add_neg_cancel, rot2_zero]

/-- Every matrix in `orthogonalGroup (Fin 2) ℝ` with determinant `1` equals `rot2 θ` for some
angle `θ : ℝ`. -/
theorem exists_eq_rot2_of_mem_orthogonalGroup_of_det_eq_one {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : U ∈ orthogonalGroup (Fin 2) ℝ) (hdet : U.det = 1) :
    ∃ θ : ℝ, U = rot2 θ := by
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU
  have h00 : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hUtU 0) 0
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, one_apply_eq] at h
    nlinarith
  have h01 : U 0 0 * U 0 1 + U 1 0 * U 1 1 = 0 := by
    have h := congr_fun (congr_fun hUtU 0) 1
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h
    exact h
  have hdet' : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by simpa [det_fin_two] using hdet
  have h11 : U 1 1 = U 0 0 := by
    have h : (U 0 0 ^ 2 + U 1 0 ^ 2) * U 1 1 =
        U 0 0 * (U 0 0 * U 1 1 - U 0 1 * U 1 0) + U 1 0 * (U 0 0 * U 0 1 + U 1 0 * U 1 1) := by
      ring
    rw [h00, hdet', h01] at h; linarith
  have h01' : U 0 1 = -U 1 0 := by
    have h : (U 0 0 ^ 2 + U 1 0 ^ 2) * U 0 1 =
        U 0 0 * (U 0 0 * U 0 1 + U 1 0 * U 1 1) - U 1 0 * (U 0 0 * U 1 1 - U 0 1 * U 1 0) := by
      ring
    rw [h00, hdet', h01] at h; linarith
  let z : ℂ := ⟨U 0 0, U 1 0⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simpa [z, sq] using h00
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  refine ⟨z.arg, ?_⟩
  have hcos : Real.cos z.arg = U 0 0 := by rw [Complex.cos_arg hz_ne, hz_norm, div_one]
  have hsin : Real.sin z.arg = U 1 0 := by rw [Complex.sin_arg, hz_norm, div_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin, h11, h01']

/-- Every real symmetric $2 \times 2$ matrix is rotationally diagonalizable:
`P = rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ`. -/
theorem IsSymm.exists_rot2_diagonal {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) :
    ∃ θ ρ₁ ρ₂ : ℝ, P = rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ := by
  have hH : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hP.eq
  let U : Matrix (Fin 2) (Fin 2) ℝ := hH.eigenvectorUnitary
  have hU : U ∈ orthogonalGroup (Fin 2) ℝ := hH.eigenvectorUnitary.property
  let d : Fin 2 → ℝ := hH.eigenvalues
  have hspec : P = U * diagonal d * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hs
    exact hs
  have hd_eq : diagonal d = diagonal ![d 0, d 1] := by
    congr 1; funext i; fin_cases i <;> rfl
  have hdet_sq : U.det ^ 2 = 1 := by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).mp hU)
    rw [det_mul, det_transpose, det_one, ← sq] at h; exact h
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdetm1
  · obtain ⟨θ, hθ⟩ := exists_eq_rot2_of_mem_orthogonalGroup_of_det_eq_one hU hdet1
    exact ⟨θ, d 0, d 1, by rw [hspec, hθ, hd_eq]⟩
  · let J : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    have hJ : J ∈ orthogonalGroup (Fin 2) ℝ := by
      rw [mem_orthogonalGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
    have hUJ_det : (U * J).det = 1 := by
      rw [det_mul, hdetm1, show J.det = -1 by simp [J, det_diagonal, Fin.prod_univ_two]]
      norm_num
    obtain ⟨θ, hθ⟩ :=
      exists_eq_rot2_of_mem_orthogonalGroup_of_det_eq_one (Submonoid.mul_mem _ hU hJ) hUJ_det
    have hJdiag : J * diagonal d * Jᵀ = diagonal d := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
    refine ⟨θ, d 0, d 1, ?_⟩
    rw [← hθ, ← hd_eq, transpose_mul]
    calc P = U * diagonal d * Uᵀ := hspec
      _ = U * (J * diagonal d * Jᵀ) * Uᵀ := by rw [hJdiag]
      _ = U * J * diagonal d * (Jᵀ * Uᵀ) := by simp only [Matrix.mul_assoc]

/-- Every matrix in `detHyperbolaSet C` (`C ≠ 0`) has the rotational form
`rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ` with `ρ ≠ 0`. -/
theorem exists_rot2_diagonal_of_mem_detHyperbolaSet {C : ℝ} (hC : C ≠ 0)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P ∈ detHyperbolaSet C) :
    ∃ θ ρ : ℝ, ρ ≠ 0 ∧ P = rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ := by
  obtain ⟨θ, ρ₁, ρ₂, hPeq⟩ := hP.1.exists_rot2_diagonal
  have hprod : ρ₁ * ρ₂ = C := by
    have hdet := hP.2
    rw [hPeq, det_orthogonal_conj_right (rot2_mem_orthogonalGroup θ), det_diagonal,
      Fin.prod_univ_two] at hdet
    exact hdet
  have hρ₁ : ρ₁ ≠ 0 := fun h0 ↦ hC (by rw [← hprod, h0, zero_mul])
  exact ⟨θ, ρ₁, hρ₁, (eq_div_of_mul_eq hρ₁ (mul_comm ρ₁ ρ₂ ▸ hprod)) ▸ hPeq⟩

/-- Every matrix in `spdDetHyperbolaSet C` (`0 < C`) has the rotational form
`rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ` with `0 < ρ`. -/
theorem exists_rot2_diagonal_of_mem_spdDetHyperbolaSet {C : ℝ} (hC : 0 < C)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P ∈ spdDetHyperbolaSet C) :
    ∃ θ ρ : ℝ, 0 < ρ ∧ P = rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ := by
  obtain ⟨θ, ρ, _, hPeq⟩ :=
    exists_rot2_diagonal_of_mem_detHyperbolaSet hC.ne'
      (spdDetHyperbolaSet_subset_detHyperbolaSet C hP)
  have hdiagPos : (diagonal ![ρ, C / ρ]).PosDef :=
    (orthogonal_conj_right_posDef_iff (rot2_mem_orthogonalGroup θ)).mp (hPeq ▸ hP.1)
  exact ⟨θ, ρ, by simpa using (posDef_diagonal_iff.mp hdiagPos) 0, hPeq⟩

/-- The 1D hyperbola projection objective
$f_{C, \lambda_1, \lambda_2}(\rho) = (\rho - \lambda_1)^2 + (C / \rho - \lambda_2)^2$. -/
noncomputable def hyperbolaObj (C lam₁ lam₂ ρ : ℝ) : ℝ :=
  (ρ - lam₁) ^ 2 + (C / ρ - lam₂) ^ 2

/-- Definitional expansion of `Matrix.hyperbolaObj`. -/
theorem hyperbolaObj_def (C lam₁ lam₂ ρ : ℝ) :
    hyperbolaObj C lam₁ lam₂ ρ = (ρ - lam₁) ^ 2 + (C / ρ - lam₂) ^ 2 := rfl

/-- `Matrix.hyperbolaObj` is always nonnegative. -/
theorem hyperbolaObj_nonneg (C lam₁ lam₂ ρ : ℝ) : 0 ≤ hyperbolaObj C lam₁ lam₂ ρ :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Swapping `ρ` with `C / ρ` swaps `lam₁` and `lam₂` in `hyperbolaObj` when `C ≠ 0`. -/
theorem hyperbolaObj_div_self {C : ℝ} (hC : C ≠ 0) (lam₁ lam₂ ρ : ℝ) :
    hyperbolaObj C lam₁ lam₂ (C / ρ) = hyperbolaObj C lam₂ lam₁ ρ := by
  rw [hyperbolaObj_def, hyperbolaObj_def, div_div_cancel₀ hC, add_comm]

/-- Squared Frobenius distance between a diagonal matrix and `diagonal ![lam₁, lam₂]`. -/
theorem frobenius_norm_sq_diagonal_sub_diagonal (ρ₁ ρ₂ lam₁ lam₂ : ℝ) :
    ‖diagonal ![ρ₁, ρ₂] - diagonal ![lam₁, lam₂]‖ ^ 2 = (ρ₁ - lam₁) ^ 2 + (ρ₂ - lam₂) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two]
  change (ρ₁ - lam₁) * (ρ₁ - lam₁) + (0 - 0) * (0 - 0) +
      ((0 - 0) * (0 - 0) + (ρ₂ - lam₂) * (ρ₂ - lam₂)) = (ρ₁ - lam₁) ^ 2 + (ρ₂ - lam₂) ^ 2
  ring

private lemma rot2_diagonal_rot2_transpose_entries (θ ρ₁ ρ₂ : ℝ) :
    (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 0 0 =
        ρ₁ * Real.cos θ ^ 2 + ρ₂ * Real.sin θ ^ 2 ∧
    (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 0 1 =
        (ρ₁ - ρ₂) * Real.sin θ * Real.cos θ ∧
    (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 1 0 =
        (ρ₁ - ρ₂) * Real.sin θ * Real.cos θ ∧
    (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 1 1 =
        ρ₁ * Real.sin θ ^ 2 + ρ₂ * Real.cos θ ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, diagonal_apply,
      rot2_zero_zero, rot2_zero_one, rot2_one_zero, rot2_one_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]; ring)

/-- Exact squared Frobenius distance between a rotated diagonal matrix
`rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ` and `diagonal ![lam₁, lam₂]`. -/
theorem frobenius_norm_sq_rot2_diagonal_sub_diagonal (θ ρ₁ ρ₂ lam₁ lam₂ : ℝ) :
    ‖rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ - diagonal ![lam₁, lam₂]‖ ^ 2 =
      (ρ₁ - lam₁) ^ 2 + (ρ₂ - lam₂) ^ 2 + 2 * Real.sin θ ^ 2 * (ρ₁ - ρ₂) * (lam₁ - lam₂) := by
  obtain ⟨h00, h01, h10, h11⟩ := rot2_diagonal_rot2_transpose_entries θ ρ₁ ρ₂
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two]
  set P := rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ
  change (P 0 0 - lam₁) * (P 0 0 - lam₁) + (P 0 1 - 0) * (P 0 1 - 0) +
      ((P 1 0 - 0) * (P 1 0 - 0) + (P 1 1 - lam₂) * (P 1 1 - lam₂)) =
    (ρ₁ - lam₁) ^ 2 + (ρ₂ - lam₂) ^ 2 + 2 * Real.sin θ ^ 2 * (ρ₁ - ρ₂) * (lam₁ - lam₂)
  rw [h00, h01, h10, h11]
  have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hid :
      (ρ₁ * Real.cos θ ^ 2 + ρ₂ * Real.sin θ ^ 2 - lam₁) *
        (ρ₁ * Real.cos θ ^ 2 + ρ₂ * Real.sin θ ^ 2 - lam₁) +
      ((ρ₁ - ρ₂) * Real.sin θ * Real.cos θ - 0) *
        ((ρ₁ - ρ₂) * Real.sin θ * Real.cos θ - 0) +
      (((ρ₁ - ρ₂) * Real.sin θ * Real.cos θ - 0) *
        ((ρ₁ - ρ₂) * Real.sin θ * Real.cos θ - 0) +
      (ρ₁ * Real.sin θ ^ 2 + ρ₂ * Real.cos θ ^ 2 - lam₂) *
        (ρ₁ * Real.sin θ ^ 2 + ρ₂ * Real.cos θ ^ 2 - lam₂)) =
      (ρ₁ - lam₁) ^ 2 + (ρ₂ - lam₂) ^ 2 + 2 * Real.sin θ ^ 2 * (ρ₁ - ρ₂) * (lam₁ - lam₂) +
      (Real.cos θ ^ 2 - (1 - Real.sin θ ^ 2)) *
        ((Real.cos θ ^ 2 + 1 + Real.sin θ ^ 2) * (ρ₁ ^ 2 + ρ₂ ^ 2) -
          2 * (ρ₁ * lam₁ + ρ₂ * lam₂)) := by ring
  rw [hid, hc, sub_self, zero_mul, add_zero]

/-- Exact squared Frobenius distance between `rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ` and
`diagonal ![lam₁, lam₂]`. -/
theorem frobenius_norm_sq_rot2_detHyperbola_sub_diagonal (θ C ρ lam₁ lam₂ : ℝ) :
    ‖rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ - diagonal ![lam₁, lam₂]‖ ^ 2 =
      (ρ - lam₁) ^ 2 + (C / ρ - lam₂) ^ 2 +
        2 * Real.sin θ ^ 2 * (ρ - C / ρ) * (lam₁ - lam₂) :=
  frobenius_norm_sq_rot2_diagonal_sub_diagonal θ ρ (C / ρ) lam₁ lam₂

/-- Convex-combination form of the squared Frobenius distance along a planar rotation:
for `C ≠ 0`,
$\|R(\theta)\mathrm{diag}(\rho, C/\rho)R(\theta)^\top - \mathrm{diag}(\lambda_1, \lambda_2)\|_F^2
= \cos^2\theta \cdot f(\rho) + \sin^2\theta \cdot f(C / \rho)$. -/
theorem frobenius_norm_sq_rot2_detHyperbola_eq_convex_combo {C : ℝ} (hC : C ≠ 0)
    (θ ρ lam₁ lam₂ : ℝ) :
    ‖rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ - diagonal ![lam₁, lam₂]‖ ^ 2 =
      Real.cos θ ^ 2 * hyperbolaObj C lam₁ lam₂ ρ +
        Real.sin θ ^ 2 * hyperbolaObj C lam₁ lam₂ (C / ρ) := by
  rw [frobenius_norm_sq_rot2_detHyperbola_sub_diagonal, hyperbolaObj_div_self hC lam₁ lam₂ ρ,
    hyperbolaObj_def, hyperbolaObj_def,
    show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
  ring

/-! ### 5. Existence, quartic stationarity, and uniqueness for `hyperbolaObj` -/

private lemma hyperbolaObj_gt_of_abs_gt {C lam₁ lam₂ M r : ℝ} (hM : 0 ≤ M)
    (hr : |lam₁| + Real.sqrt M < |r|) : M < hyperbolaObj C lam₁ lam₂ r := by
  have h1 : Real.sqrt M < |r - lam₁| := by linarith [abs_sub_abs_le_abs_sub r lam₁]
  have hsq : M < (r - lam₁) ^ 2 := by
    rw [← sq_abs (r - lam₁)]
    calc M = Real.sqrt M ^ 2 := (Real.sq_sqrt hM).symm
      _ < |r - lam₁| ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg M]) h1
  rw [hyperbolaObj_def]; linarith [sq_nonneg (C / r - lam₂)]

private lemma hyperbolaObj_gt_of_abs_lt {C lam₁ lam₂ M r : ℝ} (hM : 0 ≤ M) (hr : r ≠ 0)
    (hsmall : |r| < |C| / (|lam₂| + Real.sqrt M + 1)) : M < hyperbolaObj C lam₁ lam₂ r := by
  have hden : 0 < |lam₂| + Real.sqrt M + 1 := by positivity
  have hdiv : |lam₂| + Real.sqrt M + 1 < |C / r| := by
    rw [abs_div, lt_div_iff₀ (abs_pos.mpr hr)]
    calc (|lam₂| + Real.sqrt M + 1) * |r|
        < (|lam₂| + Real.sqrt M + 1) * (|C| / (|lam₂| + Real.sqrt M + 1)) :=
          mul_lt_mul_of_pos_left hsmall hden
      _ = |C| := mul_div_cancel₀ _ hden.ne'
  have h2 : Real.sqrt M < |C / r - lam₂| := by linarith [abs_sub_abs_le_abs_sub (C / r) lam₂]
  have hsq : M < (C / r - lam₂) ^ 2 := by
    rw [← sq_abs (C / r - lam₂)]
    calc M = Real.sqrt M ^ 2 := (Real.sq_sqrt hM).symm
      _ < |C / r - lam₂| ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg M]) h2
  rw [hyperbolaObj_def]; linarith [sq_nonneg (r - lam₁)]

/-- For `C ≠ 0`, `hyperbolaObj C lam₁ lam₂` attains a global minimum on `{ρ : ℝ | ρ ≠ 0}`. -/
theorem exists_isMinOn_hyperbolaObj_ne_zero {C : ℝ} (hC : C ≠ 0) (lam₁ lam₂ : ℝ) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ := by
  set M := hyperbolaObj C lam₁ lam₂ 1
  have hM : 0 ≤ M := hyperbolaObj_nonneg C lam₁ lam₂ 1
  set R := max 1 (|lam₁| + Real.sqrt M + 1)
  set δ := min 1 (|C| / (|lam₂| + Real.sqrt M + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (abs_pos.mpr hC) (by positivity))
  let K : Set ℝ := Set.Icc (-R) (-δ) ∪ Set.Icc δ R
  have h1K : (1 : ℝ) ∈ K := Or.inr ⟨min_le_left _ _, le_max_left _ _⟩
  have hK_ne0 : ∀ r ∈ K, r ≠ 0 := by rintro r (⟨_, hr⟩ | ⟨hr, _⟩) <;> linarith
  have hcont : ContinuousOn (hyperbolaObj C lam₁ lam₂) K :=
    ((continuousOn_id.sub continuousOn_const).pow 2).add
      (((continuousOn_const.div continuousOn_id hK_ne0).sub continuousOn_const).pow 2)
  obtain ⟨ρ, hρK, hρmin⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMinOn ⟨1, h1K⟩ hcont
  refine ⟨ρ, hK_ne0 ρ hρK, fun r (hr : r ≠ 0) ↦ ?_⟩
  by_cases hrK : r ∈ K
  · exact hρmin hrK
  · have hcase : R < |r| ∨ |r| < δ := by
      by_contra h; push Not at h
      rcases lt_or_gt_of_ne hr with hrneg | hrpos
      · exact hrK (Or.inl ⟨by linarith [abs_of_neg hrneg], by linarith [abs_of_neg hrneg]⟩)
      · exact hrK (Or.inr ⟨by linarith [abs_of_pos hrpos], by linarith [abs_of_pos hrpos]⟩)
    rcases hcase with hbig | hsmall
    · have hR2 : |lam₁| + Real.sqrt M + 1 ≤ R := le_max_right _ _
      exact (hρmin h1K).trans (hyperbolaObj_gt_of_abs_gt hM (by linarith)).le
    · exact (hρmin h1K).trans (hyperbolaObj_gt_of_abs_lt hM hr
        (lt_of_lt_of_le hsmall (min_le_right _ _))).le

/-- For `0 < C`, `hyperbolaObj C lam₁ lam₂` attains a global minimum on `{ρ : ℝ | 0 < ρ}`. -/
theorem exists_isMinOn_hyperbolaObj_pos {C : ℝ} (hC : 0 < C) (lam₁ lam₂ : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ := by
  set M := hyperbolaObj C lam₁ lam₂ 1
  have hM : 0 ≤ M := hyperbolaObj_nonneg C lam₁ lam₂ 1
  set R := max 1 (|lam₁| + Real.sqrt M + 1)
  set δ := min 1 (|C| / (|lam₂| + Real.sqrt M + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (abs_pos.mpr hC.ne') (by positivity))
  let K : Set ℝ := Set.Icc δ R
  have h1K : (1 : ℝ) ∈ K := ⟨min_le_left _ _, le_max_left _ _⟩
  have hK_pos : ∀ r ∈ K, 0 < r := fun _ hr ↦ lt_of_lt_of_le hδ_pos hr.1
  have hcont : ContinuousOn (hyperbolaObj C lam₁ lam₂) K :=
    ((continuousOn_id.sub continuousOn_const).pow 2).add
      (((continuousOn_const.div continuousOn_id (fun r hr ↦ (hK_pos r hr).ne')).sub
        continuousOn_const).pow 2)
  obtain ⟨ρ, hρK, hρmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, h1K⟩ hcont
  refine ⟨ρ, hK_pos ρ hρK, fun r (hr : 0 < r) ↦ ?_⟩
  by_cases hrK : r ∈ K
  · exact hρmin hrK
  · have hcase : R < r ∨ r < δ := by by_contra h; push Not at h; exact hrK ⟨h.2, h.1⟩
    rcases hcase with hbig | hsmall
    · have hR2 : |lam₁| + Real.sqrt M + 1 ≤ R := le_max_right _ _
      exact (hρmin h1K).trans (hyperbolaObj_gt_of_abs_gt hM
        (by rw [abs_of_pos hr]; linarith)).le
    · exact (hρmin h1K).trans (hyperbolaObj_gt_of_abs_lt hM hr.ne'
        (by rw [abs_of_pos hr]; exact lt_of_lt_of_le hsmall (min_le_right _ _))).le

/-- Exact derivative of `hyperbolaObj C lam₁ lam₂` at any nonzero `ρ`. -/
theorem hasDerivAt_hyperbolaObj (C lam₁ lam₂ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (hyperbolaObj C lam₁ lam₂)
      (2 * (ρ ^ 4 - lam₁ * ρ ^ 3 + C * lam₂ * ρ - C ^ 2) / ρ ^ 3) ρ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r - lam₁) ^ 2) (2 * (ρ - lam₁)) ρ := by
    have h := ((hasDerivAt_id ρ).sub_const lam₁).fun_pow 2
    simpa only [id_eq, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_one] using h
  have h2 : HasDerivAt (fun r : ℝ ↦ C / r - lam₂) (-C / ρ ^ 2) ρ := by
    have hdiv : HasDerivAt (fun r : ℝ ↦ C / r) (-C / ρ ^ 2) ρ := by
      have h := (hasDerivAt_inv hρ).const_mul C
      convert h using 1
      · ext r; rw [div_eq_mul_inv]
      · ring
    exact hdiv.sub_const lam₂
  have h3 : HasDerivAt (fun r : ℝ ↦ (C / r - lam₂) ^ 2)
      (2 * (C / ρ - lam₂) * (-C / ρ ^ 2)) ρ := by
    have h := h2.fun_pow 2
    simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] using h
  have hsum : HasDerivAt (hyperbolaObj C lam₁ lam₂)
      (2 * (ρ - lam₁) + 2 * (C / ρ - lam₂) * (-C / ρ ^ 2)) ρ := h1.fun_add h3
  convert hsum using 1
  field_simp [hρ]; ring

/-- Quartic first-order optimality equation at any local minimizer of `hyperbolaObj C lam₁ lam₂`
on `{r : ℝ | r ≠ 0}`. -/
theorem quartic_eq_zero_of_isLocalMinOn_hyperbolaObj_ne_zero (C lam₁ lam₂ : ℝ) {ρ : ℝ}
    (hρ : ρ ≠ 0) (hmin : IsLocalMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ) :
    ρ ^ 4 - lam₁ * ρ ^ 3 + C * lam₂ * ρ - C ^ 2 = 0 := by
  have hzero := (hmin.isLocalMin (isOpen_ne.mem_nhds hρ)).hasDerivAt_eq_zero
    (hasDerivAt_hyperbolaObj C lam₁ lam₂ hρ)
  have hnum := (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 3 hρ)
  linarith

/-- Quartic first-order optimality equation at any global minimizer of `hyperbolaObj C lam₁ lam₂`
on `{r : ℝ | r ≠ 0}`. -/
theorem quartic_eq_zero_of_isMinOn_hyperbolaObj_ne_zero (C lam₁ lam₂ : ℝ) {ρ : ℝ}
    (hρ : ρ ≠ 0) (hmin : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ) :
    ρ ^ 4 - lam₁ * ρ ^ 3 + C * lam₂ * ρ - C ^ 2 = 0 :=
  quartic_eq_zero_of_isLocalMinOn_hyperbolaObj_ne_zero C lam₁ lam₂ hρ hmin.isLocalMinOn

/-- Quartic first-order optimality equation at any local minimizer of `hyperbolaObj C lam₁ lam₂`
on `{r : ℝ | 0 < r}`. -/
theorem quartic_eq_zero_of_isLocalMinOn_hyperbolaObj_pos (C lam₁ lam₂ : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hmin : IsLocalMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ) :
    ρ ^ 4 - lam₁ * ρ ^ 3 + C * lam₂ * ρ - C ^ 2 = 0 := by
  have hzero := (hmin.isLocalMin (isOpen_Ioi.mem_nhds hρ)).hasDerivAt_eq_zero
    (hasDerivAt_hyperbolaObj C lam₁ lam₂ hρ.ne')
  have hnum := (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 3 hρ.ne')
  linarith

private lemma quartic_double_root_relations {C lam₁ lam₂ R2 ρ₁ ρ₂ : ℝ} (hne : ρ₁ ≠ ρ₂)
    (hf₁ : ρ₁ ^ 4 - 2 * lam₁ * ρ₁ ^ 3 + (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ₁ ^ 2 -
        2 * C * lam₂ * ρ₁ + C ^ 2 = 0)
    (hf₂ : ρ₂ ^ 4 - 2 * lam₁ * ρ₂ ^ 3 + (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ₂ ^ 2 -
        2 * C * lam₂ * ρ₂ + C ^ 2 = 0)
    (hdf₁ : 4 * ρ₁ ^ 3 - 6 * lam₁ * ρ₁ ^ 2 + 2 * (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ₁ -
        2 * C * lam₂ = 0)
    (hdf₂ : 4 * ρ₂ ^ 3 - 6 * lam₁ * ρ₂ ^ 2 + 2 * (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ₂ -
        2 * C * lam₂ = 0) :
    ρ₁ + ρ₂ = lam₁ ∧ ρ₁ * ρ₂ * (ρ₁ + ρ₂) = C * lam₂ ∧ (ρ₁ * ρ₂) ^ 2 = C ^ 2 := by
  set a := -2 * lam₁ + 2 * (ρ₁ + ρ₂)
  set b := (lam₁ ^ 2 + lam₂ ^ 2 - R2) - ((ρ₁ + ρ₂) ^ 2 + 2 * ρ₁ * ρ₂)
  set c := -2 * C * lam₂ + 2 * ρ₁ * ρ₂ * (ρ₁ + ρ₂)
  set d := C ^ 2 - (ρ₁ * ρ₂) ^ 2
  have hh₁ : a * ρ₁ ^ 3 + b * ρ₁ ^ 2 + c * ρ₁ + d = 0 := by
    have : a * ρ₁ ^ 3 + b * ρ₁ ^ 2 + c * ρ₁ + d =
        (ρ₁ ^ 4 - 2 * lam₁ * ρ₁ ^ 3 + (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ₁ ^ 2 -
          2 * C * lam₂ * ρ₁ + C ^ 2) - (ρ₁ - ρ₁) ^ 2 * (ρ₁ - ρ₂) ^ 2 := by
      simp only [a, b, c, d]; ring
    rw [this, hf₁]; ring
  have hh₂ : a * ρ₂ ^ 3 + b * ρ₂ ^ 2 + c * ρ₂ + d = 0 := by
    have : a * ρ₂ ^ 3 + b * ρ₂ ^ 2 + c * ρ₂ + d =
        (ρ₂ ^ 4 - 2 * lam₁ * ρ₂ ^ 3 + (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ₂ ^ 2 -
          2 * C * lam₂ * ρ₂ + C ^ 2) - (ρ₂ - ρ₁) ^ 2 * (ρ₂ - ρ₂) ^ 2 := by
      simp only [a, b, c, d]; ring
    rw [this, hf₂]; ring
  have hdh₁ : 3 * a * ρ₁ ^ 2 + 2 * b * ρ₁ + c = 0 := by
    have : 3 * a * ρ₁ ^ 2 + 2 * b * ρ₁ + c =
        (4 * ρ₁ ^ 3 - 6 * lam₁ * ρ₁ ^ 2 + 2 * (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ₁ - 2 * C * lam₂) -
        (2 * (ρ₁ - ρ₁) * (ρ₁ - ρ₂) ^ 2 + 2 * (ρ₁ - ρ₁) ^ 2 * (ρ₁ - ρ₂)) := by
      simp only [a, b, c]; ring
    rw [this, hdf₁]; ring
  have hdh₂ : 3 * a * ρ₂ ^ 2 + 2 * b * ρ₂ + c = 0 := by
    have : 3 * a * ρ₂ ^ 2 + 2 * b * ρ₂ + c =
        (4 * ρ₂ ^ 3 - 6 * lam₁ * ρ₂ ^ 2 + 2 * (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ₂ - 2 * C * lam₂) -
        (2 * (ρ₂ - ρ₁) * (ρ₂ - ρ₂) ^ 2 + 2 * (ρ₂ - ρ₁) ^ 2 * (ρ₂ - ρ₂)) := by
      simp only [a, b, c]; ring
    rw [this, hdf₂]; ring
  have hdiff : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have ha0 : a = 0 := by
    have hid : a * (ρ₂ - ρ₁) ^ 3 =
        (ρ₂ - ρ₁) * ((3 * a * ρ₁ ^ 2 + 2 * b * ρ₁ + c) + (3 * a * ρ₂ ^ 2 + 2 * b * ρ₂ + c)) -
        2 * ((a * ρ₂ ^ 3 + b * ρ₂ ^ 2 + c * ρ₂ + d) -
          (a * ρ₁ ^ 3 + b * ρ₁ ^ 2 + c * ρ₁ + d)) := by ring
    rw [hdh₁, hdh₂, hh₁, hh₂] at hid
    exact (mul_eq_zero.mp (by linarith)).resolve_right (pow_ne_zero 3 hdiff)
  have hb0 : b = 0 := by
    have hid : 2 * b * (ρ₂ - ρ₁) =
        (3 * a * ρ₂ ^ 2 + 2 * b * ρ₂ + c) - (3 * a * ρ₁ ^ 2 + 2 * b * ρ₁ + c) -
        3 * a * (ρ₂ ^ 2 - ρ₁ ^ 2) := by ring
    rw [hdh₂, hdh₁, ha0] at hid
    exact (mul_eq_zero.mp (by linarith : b * (ρ₂ - ρ₁) = 0)).resolve_right hdiff
  have hc0 : c = 0 := by rw [ha0, hb0] at hdh₁; linarith
  have hd0 : d = 0 := by rw [ha0, hb0, hc0] at hh₁; linarith
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma quartic_eval_and_deriv_of_isMinOn {C lam₁ lam₂ R2 ρ : ℝ} (hρ : ρ ≠ 0)
    (hval : hyperbolaObj C lam₁ lam₂ ρ = R2)
    (hquart : ρ ^ 4 - lam₁ * ρ ^ 3 + C * lam₂ * ρ - C ^ 2 = 0) :
    (ρ ^ 4 - 2 * lam₁ * ρ ^ 3 + (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ ^ 2 -
        2 * C * lam₂ * ρ + C ^ 2 = 0) ∧
    (4 * ρ ^ 3 - 6 * lam₁ * ρ ^ 2 + 2 * (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ -
        2 * C * lam₂ = 0) := by
  have hf : ρ ^ 4 - 2 * lam₁ * ρ ^ 3 + (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ ^ 2 -
      2 * C * lam₂ * ρ + C ^ 2 = 0 := by
    have hmul : ρ ^ 2 * (hyperbolaObj C lam₁ lam₂ ρ - R2) =
        ρ ^ 4 - 2 * lam₁ * ρ ^ 3 + (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ ^ 2 -
          2 * C * lam₂ * ρ + C ^ 2 := by
      rw [hyperbolaObj_def]; field_simp [hρ]; ring
    rw [← hmul, hval, sub_self, mul_zero]
  have hdf : 4 * ρ ^ 3 - 6 * lam₁ * ρ ^ 2 + 2 * (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ -
      2 * C * lam₂ = 0 := by
    have hid : ρ * (4 * ρ ^ 3 - 6 * lam₁ * ρ ^ 2 + 2 * (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ -
        2 * C * lam₂) =
        2 * (ρ ^ 4 - 2 * lam₁ * ρ ^ 3 + (lam₁ ^ 2 + lam₂ ^ 2 - R2) * ρ ^ 2 -
          2 * C * lam₂ * ρ + C ^ 2) +
        2 * (ρ ^ 4 - lam₁ * ρ ^ 3 + C * lam₂ * ρ - C ^ 2) := by ring
    rw [hf, hquart] at hid
    exact (mul_eq_zero.mp (by linarith)).resolve_left hρ
  exact ⟨hf, hdf⟩

/-- If `hyperbolaObj C lam₁ lam₂` (`C ≠ 0`) admits two distinct global minimizers on
`{r : ℝ | r ≠ 0}`, then `|lam₁| = |lam₂|`. -/
theorem abs_eq_abs_of_isMinOn_hyperbolaObj_ne_zero_ne {C lam₁ lam₂ ρ₁ ρ₂ : ℝ} (hC : C ≠ 0)
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hne : ρ₁ ≠ ρ₂)
    (hmin₁ : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ₁)
    (hmin₂ : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ₂) :
    |lam₁| = |lam₂| := by
  have hval₂ : hyperbolaObj C lam₁ lam₂ ρ₂ = hyperbolaObj C lam₁ lam₂ ρ₁ :=
    le_antisymm (hmin₂ hρ₁) (hmin₁ hρ₂)
  obtain ⟨hf₁, hdf₁⟩ := quartic_eval_and_deriv_of_isMinOn hρ₁ rfl
    (quartic_eq_zero_of_isMinOn_hyperbolaObj_ne_zero C lam₁ lam₂ hρ₁ hmin₁)
  obtain ⟨hf₂, hdf₂⟩ := quartic_eval_and_deriv_of_isMinOn hρ₂ hval₂
    (quartic_eq_zero_of_isMinOn_hyperbolaObj_ne_zero C lam₁ lam₂ hρ₂ hmin₂)
  obtain ⟨hsum, hprod_sum, hprod_sq⟩ := quartic_double_root_relations hne hf₁ hf₂ hdf₁ hdf₂
  have hsq : C ^ 2 * lam₁ ^ 2 = C ^ 2 * lam₂ ^ 2 := by
    calc C ^ 2 * lam₁ ^ 2 = (ρ₁ * ρ₂) ^ 2 * (ρ₁ + ρ₂) ^ 2 := by rw [hprod_sq, hsum]
      _ = (ρ₁ * ρ₂ * (ρ₁ + ρ₂)) ^ 2 := by ring
      _ = (C * lam₂) ^ 2 := by rw [hprod_sum]
      _ = C ^ 2 * lam₂ ^ 2 := by ring
  exact (sq_eq_sq₀ (abs_nonneg lam₁) (abs_nonneg lam₂)).mp
    (by rw [sq_abs, sq_abs]; exact mul_left_cancel₀ (pow_ne_zero 2 hC) hsq)

/-- **Off-axis uniqueness for `hyperbolaObj` on `ℝ \ {0}`**: whenever `C ≠ 0` and
`|lam₁| ≠ |lam₂|`, `hyperbolaObj C lam₁ lam₂` has at most one global minimizer on
`{r : ℝ | r ≠ 0}`. -/
theorem isMinOn_hyperbolaObj_ne_zero_unique {C lam₁ lam₂ ρ₁ ρ₂ : ℝ} (hC : C ≠ 0)
    (habs : |lam₁| ≠ |lam₂|) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hmin₁ : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ₁)
    (hmin₂ : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ₂) :
    ρ₁ = ρ₂ := by
  by_contra hne
  exact habs (abs_eq_abs_of_isMinOn_hyperbolaObj_ne_zero_ne hC hρ₁ hρ₂ hne hmin₁ hmin₂)

/-- Existence and uniqueness of the global minimizer of `hyperbolaObj C lam₁ lam₂` on
`{r : ℝ | r ≠ 0}` whenever `C ≠ 0` and `|lam₁| ≠ |lam₂|`. -/
theorem existsUnique_isMinOn_hyperbolaObj_ne_zero {C lam₁ lam₂ : ℝ} (hC : C ≠ 0)
    (habs : |lam₁| ≠ |lam₂|) :
    ∃! ρ : ℝ, ρ ≠ 0 ∧ IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ := by
  obtain ⟨ρ, hρ, hmin⟩ := exists_isMinOn_hyperbolaObj_ne_zero hC lam₁ lam₂
  exact ⟨ρ, ⟨hρ, hmin⟩, fun r ⟨hr, hrmin⟩ ↦
    isMinOn_hyperbolaObj_ne_zero_unique hC habs hr hρ hrmin hmin⟩

/-- If `hyperbolaObj C lam₁ lam₂` (`0 < C`) admits two distinct global minimizers on
`{r : ℝ | 0 < r}`, then `lam₁ = lam₂`. -/
theorem eq_of_isMinOn_hyperbolaObj_pos_ne {C lam₁ lam₂ ρ₁ ρ₂ : ℝ} (hC : 0 < C)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hne : ρ₁ ≠ ρ₂)
    (hmin₁ : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ₁)
    (hmin₂ : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ₂) :
    lam₁ = lam₂ := by
  have hval₂ : hyperbolaObj C lam₁ lam₂ ρ₂ = hyperbolaObj C lam₁ lam₂ ρ₁ :=
    le_antisymm (hmin₂ hρ₁) (hmin₁ hρ₂)
  obtain ⟨hf₁, hdf₁⟩ := quartic_eval_and_deriv_of_isMinOn hρ₁.ne' rfl
    (quartic_eq_zero_of_isLocalMinOn_hyperbolaObj_pos C lam₁ lam₂ hρ₁ hmin₁.isLocalMinOn)
  obtain ⟨hf₂, hdf₂⟩ := quartic_eval_and_deriv_of_isMinOn hρ₂.ne' hval₂
    (quartic_eq_zero_of_isLocalMinOn_hyperbolaObj_pos C lam₁ lam₂ hρ₂ hmin₂.isLocalMinOn)
  obtain ⟨hsum, hprod_sum, hprod_sq⟩ := quartic_double_root_relations hne hf₁ hf₂ hdf₁ hdf₂
  have hprod : ρ₁ * ρ₂ = C := (sq_eq_sq₀ (mul_pos hρ₁ hρ₂).le hC.le).mp hprod_sq
  rw [hprod, hsum] at hprod_sum
  exact mul_left_cancel₀ hC.ne' hprod_sum

/-- **Off-diagonal uniqueness for `hyperbolaObj` on `(0, ∞)`**: whenever `0 < C` and `lam₁ ≠ lam₂`,
`hyperbolaObj C lam₁ lam₂` has at most one global minimizer on `{r : ℝ | 0 < r}`. -/
theorem isMinOn_hyperbolaObj_pos_unique {C lam₁ lam₂ ρ₁ ρ₂ : ℝ} (hC : 0 < C)
    (hne_lam : lam₁ ≠ lam₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hmin₁ : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ₁)
    (hmin₂ : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ₂) :
    ρ₁ = ρ₂ := by
  by_contra hne
  exact hne_lam (eq_of_isMinOn_hyperbolaObj_pos_ne hC hρ₁ hρ₂ hne hmin₁ hmin₂)

/-- Existence and uniqueness of the global minimizer of `hyperbolaObj C lam₁ lam₂` on
`{r : ℝ | 0 < r}` whenever `0 < C` and `lam₁ ≠ lam₂`. -/
theorem existsUnique_isMinOn_hyperbolaObj_pos {C lam₁ lam₂ : ℝ} (hC : 0 < C)
    (hne_lam : lam₁ ≠ lam₂) :
    ∃! ρ : ℝ, 0 < ρ ∧ IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ := by
  obtain ⟨ρ, hρ, hmin⟩ := exists_isMinOn_hyperbolaObj_pos hC lam₁ lam₂
  exact ⟨ρ, ⟨hρ, hmin⟩, fun r ⟨hr, hrmin⟩ ↦
    isMinOn_hyperbolaObj_pos_unique hC hne_lam hr hρ hrmin hmin⟩

end Rot2AndHyperbola

/-! ### 6. Eigenbasis diagonalization, existence, uniqueness, and counterexample -/

section ProjectionTheorems

open scoped Matrix.Norms.Frobenius

/-- Every $2 \times 2$ real matrix admits a Frobenius metric projection onto `detHyperbolaSet C`. -/
theorem metricProjSet_detHyperbolaSet_nonempty (C : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    (NormedSpace.metricProjSet (detHyperbolaSet C) D).Nonempty := by
  have : ProperSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.proper ℝ _
  exact (isClosed_detHyperbolaSet C).isProximinal (detHyperbolaSet_nonempty C) D

/-- For `0 < C`, every $2 \times 2$ real matrix admits a Frobenius metric projection onto
`spdDetHyperbolaSet C`. -/
theorem metricProjSet_spdDetHyperbolaSet_nonempty {C : ℝ} (hC : 0 < C)
    (D : Matrix (Fin 2) (Fin 2) ℝ) :
    (NormedSpace.metricProjSet (spdDetHyperbolaSet C) D).Nonempty := by
  have : ProperSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.proper ℝ _
  exact (isClosed_spdDetHyperbolaSet hC).isProximinal
    ((spdDetHyperbolaSet_nonempty_iff C).mpr hC) D

private lemma diagonal_mem_detHyperbolaSet {C ρ : ℝ} (hρ : ρ ≠ 0) :
    diagonal ![ρ, C / ρ] ∈ detHyperbolaSet C :=
  ⟨isSymm_diagonal _, by
    simp only [det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_div_cancel₀ C hρ]⟩

private lemma diagonal_mem_spdDetHyperbolaSet {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) :
    diagonal ![ρ, C / ρ] ∈ spdDetHyperbolaSet C :=
  ⟨posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> [exact hρ; exact div_pos hC hρ], by
    simp only [det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_div_cancel₀ C hρ.ne']⟩

private lemma rot2_diagonal_eq_of_sin_eq_zero {θ ρ₁ ρ₂ : ℝ} (hsin : Real.sin θ = 0) :
    rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ = diagonal ![ρ₁, ρ₂] := by
  obtain ⟨h00, h01, h10, h11⟩ := rot2_diagonal_rot2_transpose_entries θ ρ₁ ρ₂
  have hcos2 : Real.cos θ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq θ; rw [hsin] at this; linarith
  ext i j; fin_cases i <;> fin_cases j
  · change (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 0 0 = diagonal ![ρ₁, ρ₂] 0 0
    rw [h00]; simp [hsin, hcos2]
  · change (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 0 1 = diagonal ![ρ₁, ρ₂] 0 1
    rw [h01]; simp [hsin]
  · change (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 1 0 = diagonal ![ρ₁, ρ₂] 1 0
    rw [h10]; simp [hsin]
  · change (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 1 1 = diagonal ![ρ₁, ρ₂] 1 1
    rw [h11]; simp [hsin, hcos2]

private lemma rot2_diagonal_eq_swap_of_cos_eq_zero {θ ρ₁ ρ₂ : ℝ} (hcos : Real.cos θ = 0) :
    rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ = diagonal ![ρ₂, ρ₁] := by
  obtain ⟨h00, h01, h10, h11⟩ := rot2_diagonal_rot2_transpose_entries θ ρ₁ ρ₂
  have hsin2 : Real.sin θ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq θ; rw [hcos] at this; linarith
  ext i j; fin_cases i <;> fin_cases j
  · change (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 0 0 = diagonal ![ρ₂, ρ₁] 0 0
    rw [h00]; simp [hcos, hsin2]
  · change (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 0 1 = diagonal ![ρ₂, ρ₁] 0 1
    rw [h01]; simp [hcos]
  · change (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 1 0 = diagonal ![ρ₂, ρ₁] 1 0
    rw [h10]; simp [hcos]
  · change (rot2 θ * diagonal ![ρ₁, ρ₂] * (rot2 θ)ᵀ) 1 1 = diagonal ![ρ₂, ρ₁] 1 1
    rw [h11]; simp [hcos, hsin2]

private lemma rot2_diagonal_eq_of_eq {θ ρ : ℝ} :
    rot2 θ * diagonal ![ρ, ρ] * (rot2 θ)ᵀ = diagonal ![ρ, ρ] := by
  have hdiag : diagonal ![ρ, ρ] = ρ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    (mem_orthogonalGroup_iff _ _).mp (rot2_mem_orthogonalGroup θ)]

private lemma rot2_diagonal_is_diag_of_le_both {C lam₁ lam₂ θ ρ : ℝ} (hC : C ≠ 0)
    (hne : lam₁ ≠ lam₂)
    (hle₁ : ‖rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ - diagonal ![lam₁, lam₂]‖ ^ 2 ≤
      hyperbolaObj C lam₁ lam₂ ρ)
    (hle₂ : ‖rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ - diagonal ![lam₁, lam₂]‖ ^ 2 ≤
      hyperbolaObj C lam₁ lam₂ (C / ρ)) :
    rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ = diagonal ![ρ, C / ρ] ∨
      rot2 θ * diagonal ![ρ, C / ρ] * (rot2 θ)ᵀ = diagonal ![C / ρ, ρ] := by
  rw [frobenius_norm_sq_rot2_detHyperbola_eq_convex_combo hC] at hle₁ hle₂
  set A := hyperbolaObj C lam₁ lam₂ ρ
  set B := hyperbolaObj C lam₁ lam₂ (C / ρ)
  have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rcases lt_trichotomy A B with hAB | hAB | hBA
  · rw [hsc] at hle₁
    have hsin0 : Real.sin θ = 0 := sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_left (by linarith : Real.sin θ ^ 2 * (B - A) ≤ 0)
        (sub_pos.mpr hAB)) (sq_nonneg _))
    exact Or.inl (rot2_diagonal_eq_of_sin_eq_zero hsin0)
  · have hdiff : B - A = 2 * (ρ - C / ρ) * (lam₁ - lam₂) := by
      simp only [A, B, hyperbolaObj_div_self hC lam₁ lam₂ ρ, hyperbolaObj_def]; ring
    rw [hAB, sub_self] at hdiff
    have hρeq : ρ = C / ρ := sub_eq_zero.mp <|
      (mul_eq_zero.mp (by linarith : (ρ - C / ρ) * (lam₁ - lam₂) = 0)).resolve_right
        (sub_ne_zero.mpr hne)
    left
    conv_lhs => rw [← hρeq]
    conv_rhs => rw [← hρeq]
    exact rot2_diagonal_eq_of_eq
  · rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]] at hle₂
    have hcos0 : Real.cos θ = 0 := sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_left (by linarith : Real.cos θ ^ 2 * (A - B) ≤ 0)
        (sub_pos.mpr hBA)) (sq_nonneg _))
    exact Or.inr (rot2_diagonal_eq_swap_of_cos_eq_zero hcos0)

private lemma orthogonal_diagonal_mem_metricProjSet_of_rot2
    {S : Set (Matrix (Fin 2) (Fin 2) ℝ)} {p : ℝ → Prop} {C lam₁ lam₂ ρ : ℝ}
    (hC : C ≠ 0) (hpρ : p ρ) (hp_div : ∀ r, p r → p (C / r))
    (hS_ne : S.Nonempty)
    (hS_conj : ∀ U ∈ orthogonalGroup (Fin 2) ℝ, ∀ Z, Uᵀ * Z * U ∈ S ↔ Z ∈ S)
    (hS_diag : ∀ r, p r → diagonal ![r, C / r] ∈ S)
    (hS_rot : ∀ Z ∈ S, ∃ θ r, p r ∧ Z = rot2 θ * diagonal ![r, C / r] * (rot2 θ)ᵀ)
    {Q D : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ)
    (hD : Qᵀ * D * Q = diagonal ![lam₁, lam₂])
    (hmin : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | p r} ρ) :
    Q * diagonal ![ρ, C / ρ] * Qᵀ ∈ NormedSpace.metricProjSet S D := by
  rw [← orthogonal_conj_mem_metricProjSet_iff_of_inv hQ (hS_conj Q hQ), hD]
  have hQl : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  have hconj : Qᵀ * (Q * diagonal ![ρ, C / ρ] * Qᵀ) * Q = diagonal ![ρ, C / ρ] := by
    simp only [Matrix.mul_assoc, hQl, Matrix.mul_one, ← Matrix.mul_assoc Qᵀ Q, Matrix.one_mul]
  rw [hconj, NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hS_ne]
  refine ⟨hS_diag ρ hpρ, fun Z hZ ↦ ?_⟩
  obtain ⟨θ, r, hr, hZeq⟩ := hS_rot Z hZ
  rw [norm_sub_rev, norm_sub_rev (diagonal ![lam₁, lam₂]) Z,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_diagonal_sub_diagonal,
    ← hyperbolaObj_def, hZeq, frobenius_norm_sq_rot2_detHyperbola_eq_convex_combo hC]
  have h1 : hyperbolaObj C lam₁ lam₂ ρ ≤ hyperbolaObj C lam₁ lam₂ r := hmin hr
  have h2 : hyperbolaObj C lam₁ lam₂ ρ ≤ hyperbolaObj C lam₁ lam₂ (C / r) := hmin (hp_div r hr)
  calc hyperbolaObj C lam₁ lam₂ ρ
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * hyperbolaObj C lam₁ lam₂ ρ := by
        rw [Real.cos_sq_add_sin_sq, one_mul]
    _ = Real.cos θ ^ 2 * hyperbolaObj C lam₁ lam₂ ρ +
          Real.sin θ ^ 2 * hyperbolaObj C lam₁ lam₂ ρ := by ring
    _ ≤ Real.cos θ ^ 2 * hyperbolaObj C lam₁ lam₂ r +
          Real.sin θ ^ 2 * hyperbolaObj C lam₁ lam₂ (C / r) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

private lemma exists_diagonal_of_mem_metricProjSet_of_rot2_ne
    {S : Set (Matrix (Fin 2) (Fin 2) ℝ)} {p : ℝ → Prop} {C lam₁ lam₂ : ℝ}
    (hC : C ≠ 0) (hne : lam₁ ≠ lam₂) (hp_div : ∀ r, p r → p (C / r))
    (hS_ne : S.Nonempty)
    (hS_conj : ∀ U ∈ orthogonalGroup (Fin 2) ℝ, ∀ Z, Uᵀ * Z * U ∈ S ↔ Z ∈ S)
    (hS_diag : ∀ r, p r → diagonal ![r, C / r] ∈ S)
    (hS_rot : ∀ Z ∈ S, ∃ θ r, p r ∧ Z = rot2 θ * diagonal ![r, C / r] * (rot2 θ)ᵀ)
    {Q D P : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ)
    (hD : Qᵀ * D * Q = diagonal ![lam₁, lam₂]) (hP : P ∈ NormedSpace.metricProjSet S D) :
    ∃ ρ : ℝ, p ρ ∧ Qᵀ * P * Q = diagonal ![ρ, C / ρ] ∧
      IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | p r} ρ := by
  have hP' : Qᵀ * P * Q ∈ NormedSpace.metricProjSet S (diagonal ![lam₁, lam₂]) :=
    hD ▸ (orthogonal_conj_mem_metricProjSet_iff_of_inv hQ (hS_conj Q hQ)).mpr hP
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hS_ne] at hP'
  obtain ⟨θ, ρ, hρ, hPeq⟩ := hS_rot _ hP'.1
  have hle_any : ∀ r : ℝ, p r →
      ‖Qᵀ * P * Q - diagonal ![lam₁, lam₂]‖ ^ 2 ≤ hyperbolaObj C lam₁ lam₂ r := fun r hr ↦ by
    have hle := hP'.2 (diagonal ![r, C / r]) (hS_diag r hr)
    rwa [norm_sub_rev, norm_sub_rev (diagonal ![lam₁, lam₂]) (diagonal ![r, C / r]),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      frobenius_norm_sq_diagonal_sub_diagonal, ← hyperbolaObj_def] at hle
  have hle₁ := hle_any ρ hρ
  have hle₂ := hle_any (C / ρ) (hp_div ρ hρ)
  rw [hPeq] at hle₁ hle₂
  rcases rot2_diagonal_is_diag_of_le_both hC hne hle₁ hle₂ with hdiag | hswap
  · refine ⟨ρ, hρ, hPeq.trans hdiag, fun r hr ↦ ?_⟩
    have h := hle_any r hr
    rwa [hPeq.trans hdiag, frobenius_norm_sq_diagonal_sub_diagonal, ← hyperbolaObj_def] at h
  · have hdiv : C / (C / ρ) = ρ := div_div_cancel₀ hC
    refine ⟨C / ρ, hp_div ρ hρ, by rw [hdiv]; exact hPeq.trans hswap, fun r hr ↦ ?_⟩
    change hyperbolaObj C lam₁ lam₂ (C / ρ) ≤ hyperbolaObj C lam₁ lam₂ r
    have h := hle_any r hr
    rw [hPeq.trans hswap, frobenius_norm_sq_diagonal_sub_diagonal] at h
    rw [hyperbolaObj_def, hdiv]; exact h

private lemma exists_orthogonal_diagonal_of_mem_metricProjSet_of_rot2
    {S : Set (Matrix (Fin 2) (Fin 2) ℝ)} {p : ℝ → Prop} {C : ℝ}
    (hC : C ≠ 0) (hp_div : ∀ r, p r → p (C / r)) (hS_ne : S.Nonempty)
    (hS_conj : ∀ U ∈ orthogonalGroup (Fin 2) ℝ, ∀ Z, Uᵀ * Z * U ∈ S ↔ Z ∈ S)
    (hS_diag : ∀ r, p r → diagonal ![r, C / r] ∈ S)
    (hS_rot : ∀ Z ∈ S, ∃ θ r, p r ∧ Z = rot2 θ * diagonal ![r, C / r] * (rot2 θ)ᵀ)
    {D P : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsSymm) (hP : P ∈ NormedSpace.metricProjSet S D) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ ρ : ℝ),
      Q ∈ orthogonalGroup (Fin 2) ℝ ∧ p ρ ∧
      Qᵀ * D * Q = diagonal ![lam₁, lam₂] ∧ Qᵀ * P * Q = diagonal ![ρ, C / ρ] ∧
      IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | p r} ρ := by
  obtain ⟨θ₀, lam₁, lam₂, hDeq⟩ := hD.exists_rot2_diagonal
  set Q₀ := rot2 θ₀
  have hQ₀ : Q₀ ∈ orthogonalGroup (Fin 2) ℝ := rot2_mem_orthogonalGroup θ₀
  have hQ₀l : Q₀ᵀ * Q₀ = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ₀
  have hDdiag : Q₀ᵀ * D * Q₀ = diagonal ![lam₁, lam₂] := by
    rw [hDeq]; simp only [Matrix.mul_assoc, hQ₀l, Matrix.mul_one, ← Matrix.mul_assoc Q₀ᵀ Q₀,
      Matrix.one_mul]
  by_cases hne : lam₁ ≠ lam₂
  · obtain ⟨ρ, hρ, hPdiag, hmin⟩ := exists_diagonal_of_mem_metricProjSet_of_rot2_ne hC hne hp_div
      hS_ne hS_conj hS_diag hS_rot hQ₀ hDdiag hP
    exact ⟨Q₀, lam₁, lam₂, ρ, hQ₀, hρ, hDdiag, hPdiag, hmin⟩
  · push Not at hne; subst hne
    have hP' : Q₀ᵀ * P * Q₀ ∈ NormedSpace.metricProjSet S (diagonal ![lam₁, lam₁]) :=
      hDdiag ▸ (orthogonal_conj_mem_metricProjSet_iff_of_inv hQ₀ (hS_conj Q₀ hQ₀)).mpr hP
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hS_ne] at hP'
    obtain ⟨θ, ρ, hρ, hPeq⟩ := hS_rot _ hP'.1
    set R := rot2 θ
    have hR : R ∈ orthogonalGroup (Fin 2) ℝ := rot2_mem_orthogonalGroup θ
    have hRl : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' _ _).mp hR
    refine ⟨Q₀ * R, lam₁, lam₁, ρ, Submonoid.mul_mem _ hQ₀ hR, hρ, ?_, ?_, ?_⟩
    · have hscalar : diagonal ![lam₁, lam₁] = lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      calc (Q₀ * R)ᵀ * D * (Q₀ * R) = Rᵀ * (Q₀ᵀ * D * Q₀) * R := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Rᵀ * (lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * R := by rw [hDdiag, hscalar]
        _ = diagonal ![lam₁, lam₁] := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRl, ← hscalar]
    · calc (Q₀ * R)ᵀ * P * (Q₀ * R) = Rᵀ * (Q₀ᵀ * P * Q₀) * R := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Rᵀ * (R * diagonal ![ρ, C / ρ] * Rᵀ) * R := by rw [hPeq]
        _ = diagonal ![ρ, C / ρ] := by
            simp only [Matrix.mul_assoc, hRl, Matrix.mul_one, ← Matrix.mul_assoc Rᵀ R,
              Matrix.one_mul]
    · intro r hr
      have hle := hP'.2 (diagonal ![r, C / r]) (hS_diag r hr)
      rw [norm_sub_rev, norm_sub_rev (diagonal ![lam₁, lam₁]) (diagonal ![r, C / r]),
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hPeq,
        frobenius_norm_sq_rot2_detHyperbola_sub_diagonal, sub_self, mul_zero, add_zero,
        frobenius_norm_sq_diagonal_sub_diagonal] at hle
      exact hle

/-- **Construction of a Frobenius projection onto `detHyperbolaSet C`**: if `Q` is orthogonal with
`Qᵀ * D * Q = diagonal ![lam₁, lam₂]` and `ρ ≠ 0` minimizes `hyperbolaObj C lam₁ lam₂` on
`ℝ \ {0}`, then `Q * diagonal ![ρ, C / ρ] * Qᵀ ∈ NormedSpace.metricProjSet (detHyperbolaSet C) D`.
-/
theorem orthogonal_diagonal_mem_metricProjSet_detHyperbolaSet {C lam₁ lam₂ ρ : ℝ} (hC : C ≠ 0)
    (hρ : ρ ≠ 0) {Q D : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ)
    (hD : Qᵀ * D * Q = diagonal ![lam₁, lam₂])
    (hmin : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ) :
    Q * diagonal ![ρ, C / ρ] * Qᵀ ∈ NormedSpace.metricProjSet (detHyperbolaSet C) D :=
  orthogonal_diagonal_mem_metricProjSet_of_rot2 (p := (· ≠ 0)) hC hρ
    (fun _ hr ↦ div_ne_zero hC hr) (detHyperbolaSet_nonempty C)
    (fun _ hU _ ↦ orthogonal_conj_mem_detHyperbolaSet_iff hU)
    (fun _ hr ↦ diagonal_mem_detHyperbolaSet hr)
    (fun _ hZ ↦ exists_rot2_diagonal_of_mem_detHyperbolaSet hC hZ) hQ hD hmin

/-- **Construction of a Frobenius projection onto `spdDetHyperbolaSet C`**: if `0 < C`, `Q` is
orthogonal with `Qᵀ * D * Q = diagonal ![lam₁, lam₂]`, and `0 < ρ` minimizes
`hyperbolaObj C lam₁ lam₂` on `(0, ∞)`, then
`Q * diagonal ![ρ, C / ρ] * Qᵀ ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet C) D`. -/
theorem orthogonal_diagonal_mem_metricProjSet_spdDetHyperbolaSet {C lam₁ lam₂ ρ : ℝ} (hC : 0 < C)
    (hρ : 0 < ρ) {Q D : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ)
    (hD : Qᵀ * D * Q = diagonal ![lam₁, lam₂])
    (hmin : IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ) :
    Q * diagonal ![ρ, C / ρ] * Qᵀ ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet C) D :=
  orthogonal_diagonal_mem_metricProjSet_of_rot2 (p := (0 < ·)) hC.ne' hρ
    (fun _ hr ↦ div_pos hC hr) ((spdDetHyperbolaSet_nonempty_iff C).mpr hC)
    (fun _ hU _ ↦ orthogonal_conj_mem_spdDetHyperbolaSet_iff hU)
    (fun _ hr ↦ diagonal_mem_spdDetHyperbolaSet hC hr)
    (fun _ hZ ↦ exists_rot2_diagonal_of_mem_spdDetHyperbolaSet hC hZ) hQ hD hmin

/-- **Universal-eigenbasis diagonalization theorem for `detHyperbolaSet C` (`lam₁ ≠ lam₂`)**:
if `C ≠ 0`, `Q` is an orthogonal eigenbasis diagonalizing `D` with distinct eigenvalues
`lam₁ ≠ lam₂`, and `P ∈ NormedSpace.metricProjSet (detHyperbolaSet C) D`, then `Qᵀ * P * Q` is
already diagonal of the form `diagonal ![ρ, C / ρ]` for some `ρ ≠ 0` minimizing
`hyperbolaObj C lam₁ lam₂` on `ℝ \ {0}`. -/
theorem exists_diagonal_of_mem_metricProjSet_detHyperbolaSet_of_ne {C lam₁ lam₂ : ℝ} (hC : C ≠ 0)
    (hne : lam₁ ≠ lam₂) {Q D P : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ)
    (hD : Qᵀ * D * Q = diagonal ![lam₁, lam₂])
    (hP : P ∈ NormedSpace.metricProjSet (detHyperbolaSet C) D) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ Qᵀ * P * Q = diagonal ![ρ, C / ρ] ∧
      IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ :=
  exists_diagonal_of_mem_metricProjSet_of_rot2_ne (p := (· ≠ 0)) hC hne
    (fun _ hr ↦ div_ne_zero hC hr) (detHyperbolaSet_nonempty C)
    (fun _ hU _ ↦ orthogonal_conj_mem_detHyperbolaSet_iff hU)
    (fun _ hr ↦ diagonal_mem_detHyperbolaSet hr)
    (fun _ hZ ↦ exists_rot2_diagonal_of_mem_detHyperbolaSet hC hZ) hQ hD hP

/-- **Universal-eigenbasis diagonalization theorem for `spdDetHyperbolaSet C` (`lam₁ ≠ lam₂`)**:
if `0 < C`, `Q` is an orthogonal eigenbasis diagonalizing `D` with `lam₁ ≠ lam₂`, and
`P ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet C) D`, then `Qᵀ * P * Q = diagonal ![ρ, C / ρ]`
for some `0 < ρ` minimizing `hyperbolaObj C lam₁ lam₂` on `(0, ∞)`. -/
theorem exists_diagonal_of_mem_metricProjSet_spdDetHyperbolaSet_of_ne {C lam₁ lam₂ : ℝ}
    (hC : 0 < C) (hne : lam₁ ≠ lam₂) {Q D P : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ) (hD : Qᵀ * D * Q = diagonal ![lam₁, lam₂])
    (hP : P ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet C) D) :
    ∃ ρ : ℝ, 0 < ρ ∧ Qᵀ * P * Q = diagonal ![ρ, C / ρ] ∧
      IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ :=
  exists_diagonal_of_mem_metricProjSet_of_rot2_ne (p := (0 < ·)) hC.ne' hne
    (fun _ hr ↦ div_pos hC hr) ((spdDetHyperbolaSet_nonempty_iff C).mpr hC)
    (fun _ hU _ ↦ orthogonal_conj_mem_spdDetHyperbolaSet_iff hU)
    (fun _ hr ↦ diagonal_mem_spdDetHyperbolaSet hC hr)
    (fun _ hZ ↦ exists_rot2_diagonal_of_mem_spdDetHyperbolaSet hC hZ) hQ hD hP

/-- **Existential-eigenbasis diagonalization theorem for `detHyperbolaSet C` (unconditional for
any symmetric `D`)**: for `C ≠ 0`, any symmetric `D`, and any
`P ∈ NormedSpace.metricProjSet (detHyperbolaSet C) D`, there exists an orthogonal eigenbasis
`Q ∈ orthogonalGroup (Fin 2) ℝ` simultaneously diagonalizing `D` and `P` with
`Qᵀ * D * Q = diagonal ![lam₁, lam₂]`, `Qᵀ * P * Q = diagonal ![ρ, C / ρ]`, and `ρ ≠ 0` minimizing
`hyperbolaObj C lam₁ lam₂` on `ℝ \ {0}`. -/
theorem exists_orthogonal_diagonal_of_mem_metricProjSet_detHyperbolaSet {C : ℝ} (hC : C ≠ 0)
    {D P : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsSymm)
    (hP : P ∈ NormedSpace.metricProjSet (detHyperbolaSet C) D) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ ρ : ℝ),
      Q ∈ orthogonalGroup (Fin 2) ℝ ∧ ρ ≠ 0 ∧
      Qᵀ * D * Q = diagonal ![lam₁, lam₂] ∧ Qᵀ * P * Q = diagonal ![ρ, C / ρ] ∧
      IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | r ≠ 0} ρ :=
  exists_orthogonal_diagonal_of_mem_metricProjSet_of_rot2 (p := (· ≠ 0)) hC
    (fun _ hr ↦ div_ne_zero hC hr) (detHyperbolaSet_nonempty C)
    (fun _ hU _ ↦ orthogonal_conj_mem_detHyperbolaSet_iff hU)
    (fun _ hr ↦ diagonal_mem_detHyperbolaSet hr)
    (fun _ hZ ↦ exists_rot2_diagonal_of_mem_detHyperbolaSet hC hZ) hD hP

/-- **Existential-eigenbasis diagonalization theorem for `spdDetHyperbolaSet C` (unconditional for
any symmetric `D`)**: for `0 < C`, any symmetric `D`, and any
`P ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet C) D`, there exists an orthogonal eigenbasis
`Q ∈ orthogonalGroup (Fin 2) ℝ` simultaneously diagonalizing `D` and `P` with
`Qᵀ * D * Q = diagonal ![lam₁, lam₂]`, `Qᵀ * P * Q = diagonal ![ρ, C / ρ]`, and `0 < ρ` minimizing
`hyperbolaObj C lam₁ lam₂` on `(0, ∞)`. -/
theorem exists_orthogonal_diagonal_of_mem_metricProjSet_spdDetHyperbolaSet {C : ℝ} (hC : 0 < C)
    {D P : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsSymm)
    (hP : P ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet C) D) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ ρ : ℝ),
      Q ∈ orthogonalGroup (Fin 2) ℝ ∧ 0 < ρ ∧
      Qᵀ * D * Q = diagonal ![lam₁, lam₂] ∧ Qᵀ * P * Q = diagonal ![ρ, C / ρ] ∧
      IsMinOn (hyperbolaObj C lam₁ lam₂) {r : ℝ | 0 < r} ρ :=
  exists_orthogonal_diagonal_of_mem_metricProjSet_of_rot2 (p := (0 < ·)) hC.ne'
    (fun _ hr ↦ div_pos hC hr) ((spdDetHyperbolaSet_nonempty_iff C).mpr hC)
    (fun _ hU _ ↦ orthogonal_conj_mem_spdDetHyperbolaSet_iff hU)
    (fun _ hr ↦ diagonal_mem_spdDetHyperbolaSet hC hr)
    (fun _ hZ ↦ exists_rot2_diagonal_of_mem_spdDetHyperbolaSet hC hZ) hD hP

/-- **Off-axis uniqueness of Frobenius projection onto `detHyperbolaSet C`**: whenever `C ≠ 0`
and symmetric `D` has eigenvalues with `|lam₁| ≠ |lam₂|`, `metricProjSet (detHyperbolaSet C) D`
is a singleton `{P*}`. -/
theorem exists_metricProjSet_detHyperbolaSet_eq_singleton {C lam₁ lam₂ : ℝ} (hC : C ≠ 0)
    (habs : |lam₁| ≠ |lam₂|) {Q D : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ)
    (hD : Qᵀ * D * Q = diagonal ![lam₁, lam₂]) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, NormedSpace.metricProjSet (detHyperbolaSet C) D = {P} := by
  have hne : lam₁ ≠ lam₂ := fun h ↦ habs (congrArg abs h)
  obtain ⟨ρ, hρ, hmin⟩ := exists_isMinOn_hyperbolaObj_ne_zero hC lam₁ lam₂
  refine ⟨Q * diagonal ![ρ, C / ρ] * Qᵀ, ?_⟩
  ext P; rw [Set.mem_singleton_iff]
  refine ⟨fun hP ↦ ?_, fun hP ↦ hP ▸
    orthogonal_diagonal_mem_metricProjSet_detHyperbolaSet hC hρ hQ hD hmin⟩
  obtain ⟨r, hr, hPdiag, hrmin⟩ :=
    exists_diagonal_of_mem_metricProjSet_detHyperbolaSet_of_ne hC hne hQ hD hP
  have hreq : r = ρ := isMinOn_hyperbolaObj_ne_zero_unique hC habs hr hρ hrmin hmin
  have hUr : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  calc P = Q * (Qᵀ * P * Q) * Qᵀ := by
        simp only [Matrix.mul_assoc, hUr, Matrix.mul_one, ← Matrix.mul_assoc Q Qᵀ, Matrix.one_mul]
    _ = Q * diagonal ![ρ, C / ρ] * Qᵀ := by rw [hPdiag, hreq]

/-- **Off-diagonal uniqueness of Frobenius projection onto `spdDetHyperbolaSet C`**: whenever
`0 < C` and symmetric `D` has distinct eigenvalues `lam₁ ≠ lam₂`,
`metricProjSet (spdDetHyperbolaSet C) D` is a singleton `{P*}`. -/
theorem exists_metricProjSet_spdDetHyperbolaSet_eq_singleton {C lam₁ lam₂ : ℝ} (hC : 0 < C)
    (hne : lam₁ ≠ lam₂) {Q D : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ)
    (hD : Qᵀ * D * Q = diagonal ![lam₁, lam₂]) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, NormedSpace.metricProjSet (spdDetHyperbolaSet C) D = {P} := by
  obtain ⟨ρ, hρ, hmin⟩ := exists_isMinOn_hyperbolaObj_pos hC lam₁ lam₂
  refine ⟨Q * diagonal ![ρ, C / ρ] * Qᵀ, ?_⟩
  ext P; rw [Set.mem_singleton_iff]
  refine ⟨fun hP ↦ ?_, fun hP ↦ hP ▸
    orthogonal_diagonal_mem_metricProjSet_spdDetHyperbolaSet hC hρ hQ hD hmin⟩
  obtain ⟨r, hr, hPdiag, hrmin⟩ :=
    exists_diagonal_of_mem_metricProjSet_spdDetHyperbolaSet_of_ne hC hne hQ hD hP
  have hreq : r = ρ := isMinOn_hyperbolaObj_pos_unique hC hne hr hρ hrmin hmin
  have hUr : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  calc P = Q * (Qᵀ * P * Q) * Qᵀ := by
        simp only [Matrix.mul_assoc, hUr, Matrix.mul_one, ← Matrix.mul_assoc Q Qᵀ, Matrix.one_mul]
    _ = Q * diagonal ![ρ, C / ρ] * Qᵀ := by rw [hPdiag, hreq]

/-- **Repeated-eigenvalue sharpness counterexample**: for $D = 10 I_2$ and $C = 1$, the standard
eigenbasis $Q = I_2$ diagonalizes $D$ as $\mathrm{diag}(10, 10)$, yet the non-diagonal matrix
$P = R(\pi / 4)\,\mathrm{diag}(5 + 2\sqrt{6}, 5 - 2\sqrt{6})\,R(\pi / 4)^\top$ lies in both
`metricProjSet (detHyperbolaSet 1) (10 • 1)` and `metricProjSet (spdDetHyperbolaSet 1) (10 • 1)`
with $P_{0 1} = 2\sqrt{6} \neq 0$, refuting both universal-eigenbasis diagonality and uniqueness
when $\lambda_1 = \lambda_2$. -/
theorem repeatedEigenvalue_nonDiagonal_mem_metricProjSet_detHyperbolaSet :
    let D : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      rot2 (Real.pi / 4) * diagonal ![5 + 2 * Real.sqrt 6, 5 - 2 * Real.sqrt 6] *
        (rot2 (Real.pi / 4))ᵀ
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * D * 1 = diagonal ![10, 10] ∧
      P ∈ NormedSpace.metricProjSet (detHyperbolaSet 1) D ∧
      P ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet 1) D ∧
      P 0 1 = 2 * Real.sqrt 6 ∧ P 0 1 ≠ 0 ∧
      ¬ (NormedSpace.metricProjSet (detHyperbolaSet 1) D).Subsingleton := by
  intro D P
  set ρ₀ : ℝ := 5 + 2 * Real.sqrt 6
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hinv : 1 / ρ₀ = 5 - 2 * Real.sqrt 6 := by
    rw [div_eq_iff hρ₀_pos.ne']; nlinarith [hsq6]
  have hP_eq : P = rot2 (Real.pi / 4) * diagonal ![ρ₀, 1 / ρ₀] * (rot2 (Real.pi / 4))ᵀ := by
    simp only [P, ρ₀, hinv]
  have hmin_all : IsMinOn (hyperbolaObj 1 10 10) {r : ℝ | r ≠ 0} ρ₀ := by
    intro r (hr : r ≠ 0)
    change hyperbolaObj 1 10 10 ρ₀ ≤ hyperbolaObj 1 10 10 r
    have hval0 : hyperbolaObj 1 10 10 ρ₀ = 98 := by rw [hyperbolaObj_def, hinv]; nlinarith [hsq6]
    have hvalr : hyperbolaObj 1 10 10 r = (r + 1 / r - 10) ^ 2 + 98 := by
      rw [hyperbolaObj_def]; field_simp [hr]; ring
    rw [hval0, hvalr]; linarith [sq_nonneg (r + 1 / r - 10)]
  have hR : rot2 (Real.pi / 4) ∈ orthogonalGroup (Fin 2) ℝ :=
    rot2_mem_orthogonalGroup (Real.pi / 4)
  have hD_R : (rot2 (Real.pi / 4))ᵀ * D * rot2 (Real.pi / 4) = diagonal ![10, 10] := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (mem_orthogonalGroup_iff' _ _).mp hR]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD_1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * D * 1 = diagonal ![10, 10] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hP_det : P ∈ NormedSpace.metricProjSet (detHyperbolaSet 1) D := by
    rw [hP_eq]
    exact orthogonal_diagonal_mem_metricProjSet_detHyperbolaSet one_ne_zero hρ₀_pos.ne' hR hD_R
      hmin_all
  have hP_spd : P ∈ NormedSpace.metricProjSet (spdDetHyperbolaSet 1) D := by
    rw [hP_eq]
    exact orthogonal_diagonal_mem_metricProjSet_spdDetHyperbolaSet zero_lt_one hρ₀_pos hR hD_R
      (fun r hr ↦ hmin_all hr.ne')
  have hP01 : P 0 1 = 2 * Real.sqrt 6 := by
    change (rot2 (Real.pi / 4) * diagonal ![5 + 2 * Real.sqrt 6, 5 - 2 * Real.sqrt 6] *
      (rot2 (Real.pi / 4))ᵀ) 0 1 = 2 * Real.sqrt 6
    rw [(rot2_diagonal_rot2_transpose_entries (Real.pi / 4) (5 + 2 * Real.sqrt 6)
      (5 - 2 * Real.sqrt 6)).2.1, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq2]
  have hP01_ne : P 0 1 ≠ 0 := by
    rw [hP01]; exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hnot_sub : ¬ (NormedSpace.metricProjSet (detHyperbolaSet 1) D).Subsingleton := by
    intro hsub
    have hdiag_mem : diagonal ![ρ₀, 1 / ρ₀] ∈ NormedSpace.metricProjSet (detHyperbolaSet 1) D := by
      simpa using orthogonal_diagonal_mem_metricProjSet_detHyperbolaSet one_ne_zero hρ₀_pos.ne'
        (one_mem (orthogonalGroup (Fin 2) ℝ)) hD_1 hmin_all
    have h01 := congr_fun (congr_fun (hsub hP_det hdiag_mem) 0) 1
    rw [diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide)] at h01
    exact hP01_ne h01
  exact ⟨one_mem _, hD_1, hP_det, hP_spd, hP01, hP01_ne, hnot_sub⟩

end ProjectionTheorems

end Matrix
