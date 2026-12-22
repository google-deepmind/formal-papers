module

public import PaperLib.Analysis.Matrix.SpectralSpread
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perron Root Scaling, M-Matrix Minor Positivity, and Symmetric $\ell^2$-Operator Norm Equality

Homogeneity and diagonal-similarity invariance of the real Perron root `Matrix.perronRoot`,
determinant nonvanishing and strict positivity of `1 - A` under `perronRoot A < 1` via
homotopy and the intermediate value theorem, irreducibility preservation under positive diagonal
scaling, singularity of `1 - (perronRoot A)⁻¹ • A` for irreducible matrices, strict positivity of
all `(n - 1) × (n - 1)` principal minors of `1 - Q` for irreducible positive-eigenvector
matrices via Doob conjugation and Seneta's submatrix contraction theorem, equality of
`perronRoot A` and the `ℓ²` operator norm for real symmetric matrices, and a `Fin 2`
asymmetric irreducible counterexample where the inequality is strict.

## Main declarations

- **Scaling and diagonal conjugation invariance**: `Matrix.perronRoot_smul_of_nonneg`,
  `Matrix.perronRoot_conj_diagonal`.
- **Resolvent determinants and principal minors**:
  `Matrix.det_one_sub_ne_zero_of_perronRoot_lt_one`,
  `Matrix.det_one_sub_pos_of_perronRoot_lt_one`,
  `Matrix.det_one_sub_pos_of_nonneg_of_perronRoot_lt_one`,
  `Matrix.det_smul_one_sub_pos_of_perronRoot_lt`,
  `Matrix.det_smul_one_sub_pos_of_nonneg_of_perronRoot_lt`,
  `Matrix.isIrreducible_mul_diagonal_of_pos`, `Matrix.isIrreducible_diagonal_mul_of_pos`,
  `Matrix.det_one_sub_inv_perronRoot_smul_eq_zero`,
  `Matrix.det_perronRoot_smul_one_sub_eq_zero`,
  `Matrix.det_one_sub_submatrix_pos_of_isIrreducible`,
  `Matrix.det_perronRoot_smul_one_sub_submatrix_pos_of_isIrreducible`.
- **Perron root vs. $\ell^2$ operator norm**:
  `Matrix.perronRoot_le_l2OpNorm`, `Matrix.IsSymm.perronRoot_eq_l2OpNorm`,
  `Matrix.perronRoot_eq_l2OpNorm_of_isSymm`,
  `Matrix.exists_isIrreducible_perronRoot_lt_l2OpNorm`.

## References

* Jochem Hoogendijk, Ivan Kryven, Camillo Schenone, *Gelation and localization in multicomponent
  coagulation with multiplicative kernel through branching processes*, arXiv:2401.12844 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix

namespace Matrix

/-! ### 1. Scalar Homogeneity and Diagonal Similarity Invariance -/

section ScalingAndConjugation

private lemma map_ofReal_smul_matrix {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext i j
  simp

/-- Nonnegative scalar homogeneity of the real Perron root:
`perronRoot (c • A) = c * perronRoot A` for `0 ≤ c`. -/
theorem perronRoot_smul_of_nonneg {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix ι ι ℝ) : perronRoot (c • A) = c * perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius, map_ofReal_smul_matrix,
    gelfandRadius_smul, Complex.norm_real, Real.norm_of_nonneg hc]

/-- Diagonal similarity invariance of the real Perron root: for any nowhere-vanishing vector
`d : ι → ℝ`, `perronRoot (diagonal d * A * diagonal (fun i ↦ (d i)⁻¹)) = perronRoot A`. -/
private theorem perronRoot_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) (A : Matrix ι ι ℝ) :
    perronRoot (diagonal d * A * diagonal (fun i ↦ (d i)⁻¹)) = perronRoot A := by
  let D : Matrix ι ι ℂ := diagonal (fun i ↦ (d i : ℂ))
  let Dinv : Matrix ι ι ℂ := diagonal (fun i ↦ (d i : ℂ)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Complex.ofReal_ne_zero.mpr (hd i)]
    · simp [hij]
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Complex.ofReal_ne_zero.mpr (hd i)]
    · simp [hij]
  let u : (Matrix ι ι ℂ)ˣ := ⟨D, Dinv, hDDinv, hDinvD⟩
  have hmap : (diagonal d * A * diagonal (fun i ↦ (d i)⁻¹)).map Complex.ofReal =
      (u : Matrix ι ι ℂ) * A.map Complex.ofReal * (↑u⁻¹ : Matrix ι ι ℂ) := by
    ext i j
    simp [u, D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
  simp only [perronRoot_def, spectralRadius, quasispectrum_eq_spectrum_union_zero, hmap,
    spectrum.units_conjugate]

end ScalingAndConjugation

/-! ### 2. Determinant Nonvanishing and Positivity Below the Perron Root -/

section DeterminantPositivity

/-- If `perronRoot A < 1`, then `1 - A` has nonzero determinant. -/
theorem det_one_sub_ne_zero_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : perronRoot A < 1) : ((1 : Matrix ι ι ℝ) - A).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_perronRoot_lt_one hA)).ne_zero

/-- If `perronRoot A < 1`, then `0 < (1 - A).det`. -/
theorem det_one_sub_pos_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : perronRoot A < 1) : 0 < ((1 : Matrix ι ι ℝ) - A).det := by
  let f : ℝ → ℝ := fun t ↦ ((1 : Matrix ι ι ℝ) - t • A).det
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht ↦ by
    refine det_one_sub_ne_zero_of_perronRoot_lt_one ?_
    rw [perronRoot_smul_of_nonneg ht.1]
    calc t * perronRoot A ≤ 1 * perronRoot A :=
          mul_le_mul_of_nonneg_right ht.2 (perronRoot_nonneg A)
      _ = perronRoot A := one_mul _
      _ < 1 := hA
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = ((1 : Matrix ι ι ℝ) - A).det := by simp [f]
  by_contra! hle
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf1 ▸ hle, hf0 ▸ zero_le_one⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf_cont hmem
  exact hf_ne t ht hft

/-- If `A` is entrywise nonnegative and `perronRoot A < 1`, then `0 < (1 - A).det`. -/
theorem det_one_sub_pos_of_nonneg_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (_hnn : ∀ i j, 0 ≤ A i j) (hA : perronRoot A < 1) :
    0 < ((1 : Matrix ι ι ℝ) - A).det :=
  det_one_sub_pos_of_perronRoot_lt_one hA

/-- If `perronRoot A < μ`, then `0 < (μ • 1 - A).det`. -/
theorem det_smul_one_sub_pos_of_perronRoot_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℝ} (hμ : perronRoot A < μ) :
    0 < (μ • (1 : Matrix ι ι ℝ) - A).det := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt (perronRoot_nonneg A) hμ
  have hscaled_lt : perronRoot (μ⁻¹ • A) < 1 := by
    rw [perronRoot_smul_of_nonneg (inv_nonneg.mpr hμ_pos.le)]
    exact (inv_mul_lt_one₀ hμ_pos).mpr hμ
  have hdet : 0 < ((1 : Matrix ι ι ℝ) - μ⁻¹ • A).det :=
    det_one_sub_pos_of_perronRoot_lt_one hscaled_lt
  have hfac : μ • (1 : Matrix ι ι ℝ) - A = μ • ((1 : Matrix ι ι ℝ) - μ⁻¹ • A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]
  rw [hfac, Matrix.det_smul]
  exact mul_pos (pow_pos hμ_pos _) hdet

/-- If `A` is entrywise nonnegative and `perronRoot A < μ`, then `0 < (μ • 1 - A).det`. -/
theorem det_smul_one_sub_pos_of_nonneg_of_perronRoot_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (_hnn : ∀ i j, 0 ≤ A i j) {μ : ℝ} (hμ : perronRoot A < μ) :
    0 < (μ • (1 : Matrix ι ι ℝ) - A).det :=
  det_smul_one_sub_pos_of_perronRoot_lt hμ

end DeterminantPositivity

/-! ### 3. Irreducibility Under Diagonal Scaling and Principal Minor Positivity -/

section IrreducibleMinors

/-- Right multiplication by a strictly positive diagonal matrix preserves irreducibility. -/
theorem isIrreducible_mul_diagonal_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    (A * diagonal p).IsIrreducible := by
  have hnn : ∀ i j, 0 ≤ (A * diagonal p) i j := fun i j ↦ by
    rw [Matrix.mul_diagonal]
    exact mul_nonneg (hA.nonneg i j) (hp j).le
  refine (isIrreducible_iff_forall_transGen hnn).mpr fun i j ↦ ?_
  refine Relation.TransGen.mono ?_ i j ((isIrreducible_iff_forall_transGen hA.nonneg).mp hA i j)
  intro a b hab
  rw [Matrix.mul_diagonal]
  exact mul_pos hab (hp b)

/-- Left multiplication by a strictly positive diagonal matrix preserves irreducibility. -/
theorem isIrreducible_diagonal_mul_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    (diagonal p * A).IsIrreducible := by
  have hnn : ∀ i j, 0 ≤ (diagonal p * A) i j := fun i j ↦ by
    rw [Matrix.diagonal_mul]
    exact mul_nonneg (hp i).le (hA.nonneg i j)
  refine (isIrreducible_iff_forall_transGen hnn).mpr fun i j ↦ ?_
  refine Relation.TransGen.mono ?_ i j ((isIrreducible_iff_forall_transGen hA.nonneg).mp hA i j)
  intro a b hab
  rw [Matrix.diagonal_mul]
  exact mul_pos (hp a) hab

/-- For any irreducible matrix `A` on a nonempty finite index type,
`(1 - (perronRoot A)⁻¹ • A).det = 0`. -/
theorem det_one_sub_inv_perronRoot_smul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ((1 : Matrix ι ι ℝ) - (perronRoot A)⁻¹ • A).det = 0 := by
  obtain ⟨r, hr, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
  have hρ : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hu0 : u ≠ 0 := fun h ↦ (hu i₀).ne' (congrFun h i₀)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, ?_⟩
  rw [sub_mulVec, one_mulVec, smul_mulVec, hAu, hρ, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
    sub_self]

/-- For any irreducible matrix `A` on a nonempty finite index type,
`((perronRoot A) • 1 - A).det = 0`. -/
theorem det_perronRoot_smul_one_sub_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ((perronRoot A) • (1 : Matrix ι ι ℝ) - A).det = 0 := by
  have hρ_pos : 0 < perronRoot A := perronRoot_pos_of_isIrreducible hA
  have hfac : (perronRoot A) • (1 : Matrix ι ι ℝ) - A =
      (perronRoot A) • ((1 : Matrix ι ι ℝ) - (perronRoot A)⁻¹ • A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
  rw [hfac, Matrix.det_smul, det_one_sub_inv_perronRoot_smul_eq_zero hA, mul_zero]

/-- **Principal minor positivity for irreducible Perron eigenvectors**: if `Q` is irreducible
and `Q *ᵥ ρ = ρ` for a strictly positive vector `ρ`, then every `(n - 1) × (n - 1)` principal
submatrix `1 - submatrixClass Q {j | j ≠ i}` has strictly positive determinant. -/
theorem det_one_sub_submatrix_pos_of_isIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsIrreducible) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hQρ : Q *ᵥ ρ = ρ) (i : ι) :
    0 < ((1 : Matrix {j : ι // j ≠ i} {j : ι // j ≠ i} ℝ) -
      submatrixClass Q {j : ι | j ≠ i}).det := by
  let S : Matrix ι ι ℝ := diagonal (fun j ↦ (ρ j)⁻¹) * Q * diagonal ρ
  have hS_irr : S.IsIrreducible :=
    isIrreducible_mul_diagonal_of_pos
      (isIrreducible_diagonal_mul_of_pos hQ fun j ↦ inv_pos.mpr (hρ j)) hρ
  have hS_sub : S.IsRowSubstochastic := by
    refine ⟨hS_irr.nonneg, fun a ↦ le_of_eq ?_⟩
    calc ∑ b : ι, S a b
        = ∑ b : ι, (ρ a)⁻¹ * (Q a b * ρ b) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [S, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
      _ = (ρ a)⁻¹ * ∑ b : ι, Q a b * ρ b := (Finset.mul_sum _ _ _).symm
      _ = (ρ a)⁻¹ * (Q *ᵥ ρ) a := rfl
      _ = (ρ a)⁻¹ * ρ a := by rw [hQρ]
      _ = 1 := inv_mul_cancel₀ (hρ a).ne'
  let T : Set ι := {j : ι | j ≠ i}
  have hρS : perronRoot (submatrixClass S T) < 1 := by
    refine perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hS_sub T fun j _ ↦ ?_
    exact ⟨i, not_not.mpr rfl,
      ((isIrreducible_iff_forall_transGen hS_irr.nonneg).mp hS_irr j i).to_reflTransGen⟩
  let d : T → ℝ := fun j ↦ (ρ j.val)⁻¹
  have hd : ∀ j : T, d j ≠ 0 := fun j ↦ inv_ne_zero (hρ j.val).ne'
  have hconj : submatrixClass S T =
      diagonal d * submatrixClass Q T * diagonal (fun j ↦ (d j)⁻¹) := by
    ext a b
    simp [S, d, submatrixClass_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, inv_inv,
      mul_assoc]
  have hρQ : perronRoot (submatrixClass Q T) < 1 := by
    rwa [hconj, perronRoot_conj_diagonal hd] at hρS
  exact det_one_sub_pos_of_perronRoot_lt_one hρQ

/-- **Principal minor positivity at the Perron root**: for any irreducible matrix `A` on `ι`,
every `(n - 1) × (n - 1)` principal submatrix `(perronRoot A) • 1 - submatrixClass A {j | j ≠ i}`
has strictly positive determinant. -/
theorem det_perronRoot_smul_one_sub_submatrix_pos_of_isIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (i : ι) :
    0 < ((perronRoot A) • (1 : Matrix {j : ι // j ≠ i} {j : ι // j ≠ i} ℝ) -
      submatrixClass A {j : ι | j ≠ i}).det := by
  have _ : Nonempty ι := ⟨i⟩
  obtain ⟨r, hr, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
  have hρ : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu
  let Q : Matrix ι ι ℝ := r⁻¹ • A
  have hQ_nn : ∀ a b, 0 ≤ Q a b := fun a b ↦ mul_nonneg (inv_nonneg.mpr hr.le) (hA.nonneg a b)
  have hQ_irr : Q.IsIrreducible := by
    refine (isIrreducible_iff_forall_transGen hQ_nn).mpr fun a b ↦ ?_
    refine Relation.TransGen.mono ?_ a b ((isIrreducible_iff_forall_transGen hA.nonneg).mp hA a b)
    intro x y hxy
    simpa [Q] using mul_pos (inv_pos.mpr hr) hxy
  have hQu : Q *ᵥ u = u := by
    rw [smul_mulVec, hAu, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hminor : 0 < ((1 : Matrix {j : ι // j ≠ i} {j : ι // j ≠ i} ℝ) -
      submatrixClass Q {j : ι | j ≠ i}).det :=
    det_one_sub_submatrix_pos_of_isIrreducible hQ_irr hu hQu i
  have hsub : submatrixClass Q {j : ι | j ≠ i} =
      r⁻¹ • submatrixClass A {j : ι | j ≠ i} := by
    ext a b
    simp [Q, submatrixClass_apply]
  have hfac : (perronRoot A) • (1 : Matrix {j : ι // j ≠ i} {j : ι // j ≠ i} ℝ) -
      submatrixClass A {j : ι | j ≠ i} =
      r • ((1 : Matrix {j : ι // j ≠ i} {j : ι // j ≠ i} ℝ) -
        submatrixClass Q {j : ι | j ≠ i}) := by
    rw [hρ, hsub, smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hfac, Matrix.det_smul]
  exact mul_pos (pow_pos hr _) hminor

end IrreducibleMinors

/-! ### 4. Perron Root vs. $\ell^2$ Operator Norm -/

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ‖A.map Complex.ofReal‖ = ‖A‖ := by
  rw [cstar_norm_def, cstar_norm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (z.ofLp j).re)
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (z.ofLp j).im)
    have hmul : ∀ i : n, ((A.map Complex.ofReal) *ᵥ z.ofLp) i =
        ((A *ᵥ x.ofLp) i : ℂ) + ((A *ᵥ y.ofLp) i : ℂ) * Complex.I := fun i ↦ by
      simp only [mulVec, dotProduct, Matrix.map_apply, x, y]
      apply Complex.ext <;> simp
    have hnorm_mul : ‖toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z‖ ^ 2 =
        ‖toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℝ) A y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmul i, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      simp [Real.norm_eq_abs]
    have hnorm_z : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, x, y]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Real.norm_eq_abs, sq]
    have hx := (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x
    have hy := (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm y
    have hsq : ‖toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z‖ ^ 2 ≤
        (‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖z‖) ^ 2 := by
      calc ‖toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z‖ ^ 2
          = ‖toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℝ) A y‖ ^ 2 := hnorm_mul
        _ ≤ (‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖) ^ 2 +
              (‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖y‖) ^ 2 :=
            add_le_add (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hx)
              (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hy)
        _ = ‖toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
        _ = (‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖z‖) ^ 2 := by rw [← hnorm_z]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let z : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ (x.ofLp j : ℂ))
    have hz : ‖z‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, z]
    have hAz : ‖toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z‖ =
        ‖toEuclideanCLM (𝕜 := ℝ) A x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((A.map Complex.ofReal) *ᵥ z.ofLp) i = ((A *ᵥ x.ofLp) i : ℂ) := by
        simp [mulVec, dotProduct, z]
      rw [hi, Complex.norm_real]
    rw [← hAz, ← hz]
    exact (toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal)).le_opNorm z

/-- The real Perron root of any square real matrix is bounded above by its $\ell^2$ operator norm.
-/
theorem perronRoot_le_l2OpNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    perronRoot A ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  rw [perronRoot_def, ← l2_opNorm_map_ofReal A]
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top
    (spectralRadius_le_eNorm ℂ (A.map Complex.ofReal))).trans_eq (ENNReal.coe_toReal _)

/-- For any real symmetric matrix `A`, `perronRoot A` equals its $\ell^2$ operator norm. -/
theorem IsSymm.perronRoot_eq_l2OpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAs : A.IsSymm) :
    perronRoot A = (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  have hsa : IsSelfAdjoint (A.map Complex.ofReal) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    ext i j
    simp [hAs.apply j i]
  rw [perronRoot_def, hsa.spectralRadius_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm,
    l2_opNorm_map_ofReal]

/-- For any real symmetric nonnegative matrix `A`, `perronRoot A` equals its $\ell^2$ operator
norm. -/
theorem perronRoot_eq_l2OpNorm_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAs : A.IsSymm) (_hnn : ∀ i j, 0 ≤ A i j) :
    perronRoot A = (open scoped Matrix.Norms.L2Operator in ‖A‖) :=
  hAs.perronRoot_eq_l2OpNorm

/-- There exists an irreducible real `2 × 2` matrix whose Perron root is strictly less than its
$\ell^2$ operator norm, showing that symmetry cannot be dropped in
`Matrix.IsSymm.perronRoot_eq_l2OpNorm`. -/
theorem exists_isIrreducible_perronRoot_lt_l2OpNorm :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsIrreducible ∧ ¬ M.IsSymm ∧
        perronRoot M < (open scoped Matrix.Norms.L2Operator in ‖M‖) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 4], ![1, 2]]
  have hM_nn : ∀ i j : Fin 2, 0 ≤ M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_pos : ∀ i j : Fin 2, 0 < M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_irr : M.IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess hM_nn).mpr fun i j ↦
      ⟨1, le_rfl, by simpa using hM_pos i j⟩
  have hM_not_symm : ¬ M.IsSymm := fun h ↦ by
    have h01 := h.apply 0 1
    norm_num [M] at h01
  have hu_pos : ∀ i : Fin 2, 0 < (![(2 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hMu : M *ᵥ ![(2 : ℝ), 1] = (4 : ℝ) • ![(2 : ℝ), 1] := by
    ext i
    fin_cases i <;> norm_num [M, mulVec, dotProduct, Fin.sum_univ_two]
  have hρM : perronRoot M = 4 :=
    perronRoot_eq_of_isIrreducible_mulVec hM_irr (by norm_num) hu_pos hMu
  have hnorm_ge : 5 ≤ ‖M‖ := by
    rw [cstar_norm_def]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    have hv_norm : ‖v‖ = Real.sqrt 5 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [v]
      norm_num
    have hMv_norm : ‖toEuclideanCLM (𝕜 := ℝ) M v‖ = 5 * Real.sqrt 5 := by
      rw [EuclideanSpace.norm_eq, ofLp_toEuclideanCLM, Fin.sum_univ_two]
      have h0 : (M *ᵥ v.ofLp) 0 = 10 := by
        simp [M, v, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      have h1 : (M *ᵥ v.ofLp) 1 = 5 := by
        simp [M, v, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      simp only [Real.norm_eq_abs, sq_abs, h0, h1]
      rw [show (10 : ℝ) ^ 2 + 5 ^ 2 = 5 ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have hle := (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v
    rw [hMv_norm, hv_norm] at hle
    exact le_of_mul_le_mul_right hle (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨M, hM_irr, hM_not_symm, ?_⟩
  linarith

end L2OperatorNorm

end Matrix
