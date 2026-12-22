module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.KyFan

/-!
# Ascending, Eigenvector-Attained, and Orthogonal-Complement Deflated Ky Fan Bounds

For real symmetric (`Matrix.IsHermitian`) matrices over an arbitrary finite index type
`[Fintype ι] [DecidableEq ι]`, this module extends `PaperLib.Analysis.Matrix.KyFan` and
`PaperLib.Analysis.Matrix.Interlacing` inside `namespace Matrix` under standard Lean axioms with:

## Main declarations

* `Matrix.IsHermitian.exists_orthonormalCols_trace_eq_sum_eigenvalues₀`: attainment of the upper
  Ky Fan bound `∑ r < d, eigenvalues₀ r` by a column-orthonormal eigenframe (`Pᵀ * P = 1`).
* `Matrix.IsHermitian.sum_eigenvaluesInc_le_trace_transpose_mul`,
  `Matrix.IsHermitian.exists_orthonormalCols_trace_eq_sum_eigenvaluesInc`: lower Ky Fan bound and
  orthonormal-column eigenframe attainment for `Matrix.IsHermitian.eigenvaluesInc`.
* `Matrix.IsHermitian.trace_mul_transpose_le_sum_eigenvalues₀`,
  `Matrix.IsHermitian.exists_rowOrthonormal_trace_eq_sum_eigenvalues₀`,
  `Matrix.IsHermitian.sum_eigenvaluesInc_le_trace_mul_transpose`,
  `Matrix.IsHermitian.exists_rowOrthonormal_trace_eq_sum_eigenvaluesInc`: row-orthonormal
  (`Y * Yᵀ = 1`) counterparts for `tr (Y * A * Yᵀ)`.
* `Matrix.eigenvaluesInc_zero_eq_zero_of_posSemidef_of_mulVec_eq_zero`,
  `Matrix.sum_eigenvaluesInc_succ_le_trace_of_mulVec_eq_zero`,
  `Matrix.exists_orth_rowOrthonormal_trace_eq_sum_eigenvaluesInc_succ`: orthogonal-complement
  deflated Ky Fan trace minimization over row-orthonormal frames satisfying `Y *ᵥ u = 0` for a
  nonzero null vector `u` of a positive-semidefinite matrix `M`.
* `Matrix.p3LapMatrix`, `Matrix.isPosSemidef_p3LapMatrix`, `Matrix.eigenvaluesInc_p3LapMatrix`,
  `Matrix.deflated_trace_min_p3Lap_witness`, `Matrix.deflated_sharpness_p3Lap_witness`:
  three-dimensional path-Laplacian attainment and deflation-sharpness witnesses.

## References

* Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani, *Higher order multi-dimension reduction
  methods via Einstein product*, arXiv:2403.18171 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace Matrix

section Helpers

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma toEuclideanLin_toLp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := rfl

private lemma trace_transpose_mul_eq_sum_dotProduct {ι : Type*} [Fintype ι] {d : ℕ}
    (A : Matrix ι ι ℝ) (P : Matrix ι (Fin d) ℝ) :
    (Pᵀ * A * P).trace = ∑ r : Fin d, (fun i ↦ P i r) ⬝ᵥ (A *ᵥ fun i ↦ P i r) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma eigenvalues₀_neg_eq_neg_eigenvaluesInc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.neg.eigenvalues₀ i = -hA.eigenvaluesInc i := by
  rw [← hA.neg.eigenvaluesInc_rev_eq_eigenvalues₀ i, hA.eigenvaluesInc_neg, Fin.rev_rev]

private lemma exists_unit_smul_of_ne_zero {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : u ≠ 0) :
    ∃ c : ℝ, (c • u) ⬝ᵥ (c • u) = 1 := by
  let uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have huE : uE ≠ 0 := fun h ↦ hu (by ext i; simpa [uE] using congrArg (fun x ↦ x.ofLp i) h)
  have hnorm : ‖uE‖ ≠ 0 := norm_ne_zero_iff.mpr huE
  refine ⟨‖uE‖⁻¹, ?_⟩
  have hsq : u ⬝ᵥ u = ‖uE‖ ^ 2 := by
    rw [← inner_toLp_eq_dotProduct, real_inner_self_eq_norm_sq]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hsq]
  field_simp [hnorm]

end Helpers

/-! ### 1. Eigenvector-Attained and Ascending Ky Fan Bounds -/

section EigenvecAndAscending

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Column-orthonormal Ky Fan maximization attainment with eigenvectors.** For any real
Hermitian matrix `A : Matrix ι ι ℝ` and `d ≤ Fintype.card ι`, there exists `P : Matrix ι (Fin d) ℝ`
with `Pᵀ * P = 1` whose columns are eigenvectors for the `d` largest eigenvalues of `A` and whose
trace `tr (Pᵀ A P)` attains their sum. -/
theorem IsHermitian.exists_orthonormalCols_trace_eq_sum_eigenvalues₀ {d : ℕ}
    (hd : d ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ P : Matrix ι (Fin d) ℝ, Pᵀ * P = 1 ∧
      (∀ r : Fin d, A *ᵥ (fun i ↦ P i r) =
        hA.eigenvalues₀ (Fin.castLE hd r) • (fun i ↦ P i r)) ∧
      (Pᵀ * A * P).trace = ∑ r : Fin d, hA.eigenvalues₀ (Fin.castLE hd r) := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let P : Matrix ι (Fin d) ℝ := Matrix.of fun i r ↦ (b (Fin.castLE hd r)).ofLp i
  have hP : Pᵀ * P = 1 := by
    ext r s
    have hdot : (Pᵀ * P) r s = ⟪b (Fin.castLE hd r), b (Fin.castLE hd s)⟫_ℝ := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [P, RCLike.inner_apply, mul_comm]
    rw [hdot, (orthonormal_iff_ite.mp b.orthonormal) _ _, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, (Fin.castLE_injective hd).ne hrs]
  have heig : ∀ r : Fin d, A *ᵥ (fun i ↦ P i r) =
      hA.eigenvalues₀ (Fin.castLE hd r) • (fun i ↦ P i r) := fun r ↦ by
    have hmul : A.toEuclideanLin (b (Fin.castLE hd r)) =
        hA.eigenvalues₀ (Fin.castLE hd r) • b (Fin.castLE hd r) :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace (Fin.castLE hd r)
    ext i
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hmul
  refine ⟨P, hP, heig, ?_⟩
  rw [trace_transpose_mul_eq_sum_dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnorm : (fun i ↦ P i r) ⬝ᵥ (fun i ↦ P i r) = 1 := by
    simpa [Matrix.mul_apply, transpose_apply, dotProduct, Matrix.one_apply] using
      congr_fun (congr_fun hP r) r
  rw [heig r, dotProduct_smul, smul_eq_mul, hnorm, mul_one]

/-- **Column-orthonormal Ky Fan trace minimization bound.** For any real Hermitian `A` and any
`P : Matrix ι (Fin d) ℝ` with orthonormal columns (`Pᵀ * P = 1`), `tr (Pᵀ A P)` is at least the sum
of the `d` smallest eigenvalues `eigenvaluesInc` of `A`. -/
theorem IsHermitian.sum_eigenvaluesInc_le_trace_transpose_mul {d : ℕ}
    (hd : d ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {P : Matrix ι (Fin d) ℝ}
    (hP : Pᵀ * P = 1) :
    ∑ r : Fin d, hA.eigenvaluesInc (Fin.castLE hd r) ≤ (Pᵀ * A * P).trace := by
  have hU : P ∈ stiefelMatrixSet ι (Fin d) :=
    mem_stiefelMatrixSet_iff.mpr (isOrthonormalCols_iff.mpr hP)
  have h := hA.neg.trace_transpose_mul_le_sum_eigenvalues₀ hd hU
  have hneg : (Pᵀ * (-A) * P).trace = -(Pᵀ * A * P).trace := by
    simp [Matrix.mul_neg, Matrix.neg_mul]
  have hsum : ∑ r : Fin d, hA.neg.eigenvalues₀ (Fin.castLE hd r) =
      -∑ r : Fin d, hA.eigenvaluesInc (Fin.castLE hd r) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [eigenvalues₀_neg_eq_neg_eigenvaluesInc hA]
  rw [hneg, hsum] at h
  linarith

/-- **Column-orthonormal Ky Fan minimization attainment with eigenvectors.** For any real
Hermitian `A` and `d ≤ Fintype.card ι`, there exists `P : Matrix ι (Fin d) ℝ` with `Pᵀ * P = 1`
whose columns are eigenvectors for the `d` smallest eigenvalues of `A` and whose trace attains their
sum. -/
theorem IsHermitian.exists_orthonormalCols_trace_eq_sum_eigenvaluesInc {d : ℕ}
    (hd : d ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ P : Matrix ι (Fin d) ℝ, Pᵀ * P = 1 ∧
      (∀ r : Fin d, A *ᵥ (fun i ↦ P i r) =
        hA.eigenvaluesInc (Fin.castLE hd r) • (fun i ↦ P i r)) ∧
      (Pᵀ * A * P).trace = ∑ r : Fin d, hA.eigenvaluesInc (Fin.castLE hd r) := by
  obtain ⟨P, hP, heig, htr⟩ := hA.neg.exists_orthonormalCols_trace_eq_sum_eigenvalues₀ hd
  refine ⟨P, hP, fun r ↦ ?_, ?_⟩
  · have hr := heig r
    rw [neg_mulVec, eigenvalues₀_neg_eq_neg_eigenvaluesInc hA, neg_smul] at hr
    exact neg_inj.mp hr
  · have hneg : (Pᵀ * (-A) * P).trace = -(Pᵀ * A * P).trace := by
      simp [Matrix.mul_neg, Matrix.neg_mul]
    have hsum : ∑ r : Fin d, hA.neg.eigenvalues₀ (Fin.castLE hd r) =
        -∑ r : Fin d, hA.eigenvaluesInc (Fin.castLE hd r) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [eigenvalues₀_neg_eq_neg_eigenvaluesInc hA]
    rw [hneg, hsum] at htr
    linarith

/-- Row-orthonormal form of `Matrix.IsHermitian.trace_transpose_mul_le_sum_eigenvalues₀`: if
`Y * Yᵀ = 1`, then `tr (Y A Yᵀ)` is at most the sum of the `d` largest eigenvalues of `A`. -/
theorem IsHermitian.trace_mul_transpose_le_sum_eigenvalues₀ {d : ℕ}
    (hd : d ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {Y : Matrix (Fin d) ι ℝ}
    (hY : Y * Yᵀ = 1) :
    (Y * A * Yᵀ).trace ≤ ∑ r : Fin d, hA.eigenvalues₀ (Fin.castLE hd r) := by
  have hU : Yᵀ ∈ stiefelMatrixSet ι (Fin d) :=
    mem_stiefelMatrixSet_iff.mpr (isOrthonormalCols_iff.mpr (by simpa using hY))
  simpa [transpose_transpose] using hA.trace_transpose_mul_le_sum_eigenvalues₀ hd hU

/-- Row-orthonormal attainment for Ky Fan trace maximization: there exists
`Y : Matrix (Fin d) ι ℝ` with `Y * Yᵀ = 1` whose rows are eigenvectors for the `d` largest
eigenvalues of `A` and whose trace `tr (Y A Yᵀ)` attains their sum. -/
theorem IsHermitian.exists_rowOrthonormal_trace_eq_sum_eigenvalues₀ {d : ℕ}
    (hd : d ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ Y : Matrix (Fin d) ι ℝ, Y * Yᵀ = 1 ∧
      (∀ r : Fin d, A *ᵥ Y r = hA.eigenvalues₀ (Fin.castLE hd r) • Y r) ∧
      (Y * A * Yᵀ).trace = ∑ r : Fin d, hA.eigenvalues₀ (Fin.castLE hd r) := by
  obtain ⟨P, hP, heig, htr⟩ := hA.exists_orthonormalCols_trace_eq_sum_eigenvalues₀ hd
  exact ⟨Pᵀ, by simpa using hP, fun r ↦ heig r, by simpa using htr⟩

/-- Row-orthonormal form of `Matrix.IsHermitian.sum_eigenvaluesInc_le_trace_transpose_mul`: if
`Y * Yᵀ = 1`, then `tr (Y A Yᵀ)` is at least the sum of the `d` smallest eigenvalues of `A`. -/
theorem IsHermitian.sum_eigenvaluesInc_le_trace_mul_transpose {d : ℕ}
    (hd : d ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {Y : Matrix (Fin d) ι ℝ}
    (hY : Y * Yᵀ = 1) :
    ∑ r : Fin d, hA.eigenvaluesInc (Fin.castLE hd r) ≤ (Y * A * Yᵀ).trace := by
  simpa [transpose_transpose] using
    hA.sum_eigenvaluesInc_le_trace_transpose_mul hd (P := Yᵀ) (by simpa using hY)

/-- Row-orthonormal attainment for Ky Fan trace minimization: there exists
`Y : Matrix (Fin d) ι ℝ` with `Y * Yᵀ = 1` whose rows are eigenvectors for the `d` smallest
eigenvalues of `A` and whose trace `tr (Y A Yᵀ)` attains their sum. -/
theorem IsHermitian.exists_rowOrthonormal_trace_eq_sum_eigenvaluesInc {d : ℕ}
    (hd : d ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ Y : Matrix (Fin d) ι ℝ, Y * Yᵀ = 1 ∧
      (∀ r : Fin d, A *ᵥ Y r = hA.eigenvaluesInc (Fin.castLE hd r) • Y r) ∧
      (Y * A * Yᵀ).trace = ∑ r : Fin d, hA.eigenvaluesInc (Fin.castLE hd r) := by
  obtain ⟨P, hP, heig, htr⟩ := hA.exists_orthonormalCols_trace_eq_sum_eigenvaluesInc hd
  exact ⟨Pᵀ, by simpa using hP, fun r ↦ heig r, by simpa using htr⟩

end EigenvecAndAscending

/-! ### 2. Orthogonal-Complement Deflated Trace Minimization -/

section DeflatedTraceMin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a real positive-semidefinite matrix `M` has a nonzero null vector `u`, then its smallest
ascending eigenvalue vanishes. -/
theorem eigenvaluesInc_zero_eq_zero_of_posSemidef_of_mulVec_eq_zero [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {u : ι → ℝ} (hu : u ≠ 0) (hMu : M *ᵥ u = 0) :
    hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = 0 := by
  refine le_antisymm ?_ (hM.eigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩)
  obtain ⟨c, hvdot⟩ := exists_unit_smul_of_ne_zero hu
  let v : ι → ℝ := c • u
  let P : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ ↦ v i
  have hP : Pᵀ * P = 1 := by
    ext r s; fin_cases r; fin_cases s
    simpa [P, v, Matrix.mul_apply, transpose_apply, dotProduct, Matrix.one_apply] using hvdot
  have htr : (Pᵀ * M * P).trace = 0 := by
    rw [trace_transpose_mul_eq_sum_dotProduct, Fin.sum_univ_one]
    have hMv : M *ᵥ v = 0 := by simp [v, mulVec_smul, hMu]
    simpa [P] using congrArg (v ⬝ᵥ ·) hMv
  have hle := hM.isHermitian.sum_eigenvaluesInc_le_trace_transpose_mul
    (Nat.succ_le_of_lt Fintype.card_pos) hP
  rw [Fin.sum_univ_one, htr] at hle
  exact hle

/-- **Orthogonal-complement deflated Ky Fan trace minimization bound.** For real
positive-semidefinite `M : Matrix ι ι ℝ` with nonzero null vector `u`, every row-orthonormal
`Y : Matrix (Fin d) ι ℝ` (`d + 1 ≤ Fintype.card ι`) satisfying `Y *ᵥ u = 0` has `tr (Y M Yᵀ)`
at least the sum of the ascending eigenvalues `λ₁, …, λ_d` skipping the zero eigenvalue `λ₀`. -/
theorem sum_eigenvaluesInc_succ_le_trace_of_mulVec_eq_zero {d : ℕ}
    (hd : d + 1 ≤ Fintype.card ι) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {u : ι → ℝ}
    (hu : u ≠ 0) (hMu : M *ᵥ u = 0) {Y : Matrix (Fin d) ι ℝ} (hY : Y * Yᵀ = 1)
    (hYu : Y *ᵥ u = 0) :
    ∑ r : Fin d, hM.isHermitian.eigenvaluesInc ⟨r.val +
        1, lt_of_lt_of_le (Nat.succ_lt_succ r.isLt) hd⟩ ≤
      (Y * M * Yᵀ).trace := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c, hvdot⟩ := exists_unit_smul_of_ne_zero hu
  let v : ι → ℝ := c • u
  have hYv : ∀ r : Fin d, Y r ⬝ᵥ v = 0 := fun r ↦ by
    have hdot : Y r ⬝ᵥ u = 0 := by simpa [mulVec] using congr_fun hYu r
    simp [v, dotProduct_smul, hdot]
  let Z : Matrix (Fin (d + 1)) ι ℝ := Matrix.of fun i j ↦ Fin.cases v (fun r ↦ Y r) i j
  have hZ : Z * Zᵀ = 1 := by
    ext i j
    refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun s ↦ ?_) j
    · simpa [Z, v, Matrix.mul_apply, Function.swap, dotProduct, Matrix.one_apply] using hvdot
    · have h0 := hYv s; rw [dotProduct_comm] at h0
      have hne : (0 : Fin (d + 1)) ≠ s.succ := (Fin.succ_ne_zero s).symm
      simpa [Z, Matrix.mul_apply, Function.swap, dotProduct, Matrix.one_apply, hne] using h0
    · simpa [Z, Matrix.mul_apply, Function.swap, dotProduct, Matrix.one_apply] using hYv r
    · simpa [Z, Matrix.mul_apply, Function.swap, Matrix.one_apply] using
        congr_fun (congr_fun hY r) s
  have htr : (Z * M * Zᵀ).trace = (Y * M * Yᵀ).trace := by
    have hMv : M *ᵥ v = 0 := by simp [v, mulVec_smul, hMu]
    have hZtr : (Z * M * Zᵀ).trace = ∑ i : Fin (d + 1), Z i ⬝ᵥ (M *ᵥ Z i) := by
      simpa [transpose_transpose] using trace_transpose_mul_eq_sum_dotProduct M Zᵀ
    have hYtr : (Y * M * Yᵀ).trace = ∑ r : Fin d, Y r ⬝ᵥ (M *ᵥ Y r) := by
      simpa [transpose_transpose] using trace_transpose_mul_eq_sum_dotProduct M Yᵀ
    have hZ0 : Z 0 = v := by ext j; simp [Z]
    have hZsucc : ∀ r : Fin d, Z r.succ = Y r := fun r ↦ by ext j; simp [Z]
    rw [hZtr, hYtr, Fin.sum_univ_succ, hZ0, hMv, dotProduct_zero, zero_add]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hZsucc r]
  have hle := hM.isHermitian.sum_eigenvaluesInc_le_trace_mul_transpose hd hZ
  rw [Fin.sum_univ_succ, htr] at hle
  have hzero := eigenvaluesInc_zero_eq_zero_of_posSemidef_of_mulVec_eq_zero hM hu hMu
  have h0eq : hM.isHermitian.eigenvaluesInc (Fin.castLE hd 0) = 0 := by
    rw [show Fin.castLE hd 0 = ⟨0, Fintype.card_pos⟩ from Fin.ext rfl]
    exact hzero
  rw [h0eq, zero_add] at hle
  exact hle

/-- **Orthogonal-complement deflated Ky Fan trace minimization attainment.** For real
positive-semidefinite `M : Matrix ι ι ℝ` with nonzero null vector `u` and `d + 1 ≤ Fintype.card ι`,
there exists `Y : Matrix (Fin d) ι ℝ` with `Y * Yᵀ = 1` and `Y *ᵥ u = 0` whose rows are
orthonormal eigenvectors of `M` for `λ₁, …, λ_d` and whose trace `tr (Y M Yᵀ)` attains their sum.
-/
theorem exists_orth_rowOrthonormal_trace_eq_sum_eigenvaluesInc_succ {d : ℕ}
    (hd : d + 1 ≤ Fintype.card ι) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {u : ι → ℝ}
    (hu : u ≠ 0) (hMu : M *ᵥ u = 0) :
    ∃ Y : Matrix (Fin d) ι ℝ, Y * Yᵀ = 1 ∧ Y *ᵥ u = 0 ∧
      (∀ r : Fin d, M *ᵥ Y r =
        hM.isHermitian.eigenvaluesInc
          ⟨r.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ r.isLt) hd⟩ • Y r) ∧
      (Y * M * Yᵀ).trace =
        ∑ r : Fin d, hM.isHermitian.eigenvaluesInc
          ⟨r.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ r.isLt) hd⟩ := by
  let uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have huE : uE ≠ 0 := fun h ↦ hu (by ext i; simpa [uE] using congrArg (fun x ↦ x.ofLp i) h)
  have hnorm : ‖uE‖ ≠ 0 := norm_ne_zero_iff.mpr huE
  have hTu : M.toEuclideanLin uE = 0 := by rw [toEuclideanLin_toLp_eq, hMu]; rfl
  let hT := isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := (Submodule.span ℝ {uE})ᗮ
  have hmemW : ∀ x : EuclideanSpace ℝ ι, x ∈ W ↔ ⟪uE, x⟫_ℝ = 0 := fun x ↦ by
    simp [W, Submodule.mem_orthogonal_singleton_iff_inner_right]
  let TW : W →ₗ[ℝ] W := M.toEuclideanLin.restrict fun x hx ↦ by
    rw [hmemW] at hx ⊢; rw [← hT uE x, hTu, inner_zero_left]
  have hTW : TW.IsSymmetric := fun x y ↦ hT x.val y.val
  have hW_dim : Module.finrank ℝ W = Fintype.card ι - 1 := by
    have hadd : Module.finrank ℝ (Submodule.span ℝ {uE}) + Module.finrank ℝ W =
        Module.finrank ℝ (EuclideanSpace ℝ ι) :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {uE})
    have hspan : Module.finrank ℝ (Submodule.span ℝ {uE}) = 1 := finrank_span_singleton huE
    have hfull : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
    omega
  let bW : OrthonormalBasis (Fin (Fintype.card ι - 1)) ℝ W := hTW.eigenvectorBasis hW_dim
  let μ : Fin (Fintype.card ι - 1) → ℝ := hTW.eigenvalues hW_dim
  have hμ_nonneg : ∀ j : Fin (Fintype.card ι - 1), 0 ≤ μ j := fun j ↦ by
    have hinner : ⟪TW (bW j), bW j⟫_ℝ = μ j := by
      rw [hTW.apply_eigenvectorBasis hW_dim j, inner_smul_left, real_inner_self_eq_norm_sq,
        bW.orthonormal.1 j]
      simp [μ]
    have hdot : ⟪TW (bW j), bW j⟫_ℝ = (bW j).val.ofLp ⬝ᵥ (M *ᵥ (bW j).val.ofLp) := by
      change ⟪M.toEuclideanLin (bW j).val, (bW j).val⟫_ℝ = _
      rw [show (bW j).val = WithLp.toLp 2 (bW j).val.ofLp from rfl, toEuclideanLin_toLp_eq,
        inner_toLp_eq_dotProduct, dotProduct_comm]
    rw [← hinner, hdot]; simpa using hM.dotProduct_mulVec_nonneg (bW j).val.ofLp
  let vE : EuclideanSpace ℝ ι := ‖uE‖⁻¹ • uE
  have hvE_norm : ‖vE‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg uE)),
      inv_mul_cancel₀ hnorm]
  have hvE_orth : ∀ w : W, ⟪(w : EuclideanSpace ℝ ι), vE⟫_ℝ = 0 := fun w ↦ by
    rw [inner_smul_right, real_inner_comm, (hmemW w.val).mp w.property, mul_zero]
  let eFun : Fin (Fintype.card ι) → EuclideanSpace ℝ ι :=
    fun i ↦ if hi : i.val < Fintype.card ι - 1 then (bW ⟨i.val, hi⟩ : EuclideanSpace ℝ ι) else vE
  let μFull : Fin (Fintype.card ι) → ℝ :=
    fun i ↦ if hi : i.val < Fintype.card ι - 1 then μ ⟨i.val, hi⟩ else 0
  have heFun : Orthonormal ℝ eFun := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    by_cases hi : i.val < Fintype.card ι - 1 <;> by_cases hj : j.val < Fintype.card ι - 1
    · simp only [eFun, hi, hj, ↓reduceDIte]
      have hbw := (orthonormal_iff_ite.mp bW.orthonormal) ⟨i.val, hi⟩ ⟨j.val, hj⟩
      change ⟪bW ⟨i.val, hi⟩, bW ⟨j.val, hj⟩⟫_ℝ = _
      rw [hbw]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show (⟨i.val, hi⟩ : Fin (Fintype.card ι - 1)) ≠ ⟨j.val, hj⟩ from
          fun h ↦ hij (Fin.ext (Fin.mk.inj h))]
    · simp [eFun, hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi), hvE_orth]
    · simp only [eFun, hi, hj, show i ≠ j from fun h ↦ hi (h.symm ▸ hj), ↓reduceDIte, ↓reduceIte]
      rw [real_inner_comm, hvE_orth]
    · simp only [eFun, hj, show i = j from Fin.ext (by omega), ↓reduceDIte, ↓reduceIte]
      rw [real_inner_self_eq_norm_sq, hvE_norm, one_pow]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range eFun) := by
    have hcard : Fintype.card (Fin (Fintype.card ι)) = Module.finrank ℝ (EuclideanSpace ℝ ι) := by
      rw [Fintype.card_fin, finrank_euclideanSpace]
    exact (heFun.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  let bFull : OrthonormalBasis (Fin (Fintype.card ι)) ℝ (EuclideanSpace ℝ ι) :=
    OrthonormalBasis.mk heFun hspan
  have hμFull_anti : Antitone μFull := fun i j hij ↦ by
    by_cases hi : i.val < Fintype.card ι - 1 <;> by_cases hj : j.val < Fintype.card ι - 1
    · simp only [μFull, hi, hj, ↓reduceDIte]; exact hTW.eigenvalues_antitone hW_dim hij
    · simp only [μFull, hi, hj, ↓reduceDIte]; exact hμ_nonneg ⟨i.val, hi⟩
    · exfalso; omega
    · simp [μFull, hi, hj]
  have hFull_eig : ∀ i : Fin (Fintype.card ι),
      M.toEuclideanLin (bFull i) = (μFull i : ℝ) • bFull i := fun i ↦ by
    simp only [bFull, OrthonormalBasis.coe_mk]
    by_cases hi : i.val < Fintype.card ι - 1
    · simp only [eFun, μFull, hi, ↓reduceDIte]
      exact congrArg Subtype.val (hTW.apply_eigenvectorBasis hW_dim ⟨i.val, hi⟩)
    · simp only [eFun, μFull, hi, ↓reduceDIte, zero_smul, vE, map_smul, hTu, smul_zero]
  have hspec :=
    hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace bFull.toBasis hμFull_anti hFull_eig
  let idx : Fin d → Fin (Fintype.card ι) :=
    fun r ↦ Fin.rev ⟨r.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ r.isLt) hd⟩
  have hidx_lt : ∀ r : Fin d, (idx r).val < Fintype.card ι - 1 := fun r ↦ by
    simp only [idx, Fin.val_rev]; omega
  have hidx_inj : Function.Injective idx := fun r s hrs ↦ by
    have h : (⟨r.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ r.isLt) hd⟩ : Fin (Fintype.card ι)) =
        ⟨s.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ s.isLt) hd⟩ :=
      Fin.rev_injective hrs
    have hv : r.val + 1 = s.val + 1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  let Y : Matrix (Fin d) ι ℝ := Matrix.of fun r j ↦ (bFull (idx r)).ofLp j
  have hY : Y * Yᵀ = 1 := by
    ext r s
    have hdot : (Y * Yᵀ) r s = ⟪bFull (idx r), bFull (idx s)⟫_ℝ := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Y, RCLike.inner_apply, mul_comm]
    rw [hdot, (orthonormal_iff_ite.mp bFull.orthonormal) _ _, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, hidx_inj.ne hrs]
  have hYu : Y *ᵥ u = 0 := by
    ext r
    have hmem : bFull (idx r) ∈ W := by
      simp only [bFull, OrthonormalBasis.coe_mk, eFun, hidx_lt r, ↓reduceDIte]
      exact (bW ⟨(idx r).val, hidx_lt r⟩).property
    have hdot : (Y *ᵥ u) r = ⟪uE, bFull (idx r)⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp only [mulVec, dotProduct, Y, of_apply, uE, RCLike.inner_apply, conj_trivial]
    rw [hdot, (hmemW (bFull (idx r))).mp hmem]; rfl
  have hYeig : ∀ r : Fin d, M *ᵥ Y r =
      hM.isHermitian.eigenvaluesInc ⟨r.val +
          1, lt_of_lt_of_le (Nat.succ_lt_succ r.isLt) hd⟩ • Y r :=
      fun r ↦ by
    have hval : μFull (idx r) = hM.isHermitian.eigenvaluesInc
        ⟨r.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ r.isLt) hd⟩ := by
      rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀]
      exact (congr_fun hspec (idx r)).symm
    have hm := hFull_eig (idx r)
    rw [hval] at hm
    have hrow : Y r = (bFull (idx r)).ofLp := rfl
    rw [hrow]; ext j; exact congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp j) hm
  refine ⟨Y, hY, hYu, hYeig, ?_⟩
  have hYtr : (Y * M * Yᵀ).trace = ∑ r : Fin d, Y r ⬝ᵥ (M *ᵥ Y r) := by
    simpa [transpose_transpose] using trace_transpose_mul_eq_sum_dotProduct M Yᵀ
  rw [hYtr]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnormr : Y r ⬝ᵥ Y r = 1 := by
    simpa [Matrix.mul_apply, transpose_apply, dotProduct, Matrix.one_apply] using
      congr_fun (congr_fun hY r) r
  rw [hYeig r, dotProduct_smul, smul_eq_mul, hnormr, mul_one]

end DeflatedTraceMin

/-! ### 3. Concrete Three-Dimensional Attainment and Sharpness Witnesses -/

section Witnesses

private lemma onesFinThree_ne_zero : (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := by
  intro h; have h0 := congr_fun h 0; simp at h0

/-- Path graph `P₃` combinatorial Laplacian `[[1, -1, 0], [-1, 2, -1], [0, -1, 1]]`. -/
def p3LapMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i.val = 1 then 2 else 1)
    else if (i.val : ℤ) - j.val = 1 ∨ (j.val : ℤ) - i.val = 1 then -1
    else 0

/-- Definitional expansion of `Matrix.p3LapMatrix`. -/
theorem p3LapMatrix_def :
    p3LapMatrix = Matrix.of fun i j ↦
      if i = j then (if i.val = 1 then (2 : ℝ) else 1)
      else if (i.val : ℤ) - j.val = 1 ∨ (j.val : ℤ) - i.val = 1 then -1
      else 0 := by rfl

/-- Entrywise evaluation of `Matrix.p3LapMatrix`. -/
@[simp, grind =]
theorem p3LapMatrix_apply (i j : Fin 3) :
    p3LapMatrix i j =
      if i = j then (if i.val = 1 then (2 : ℝ) else 1)
      else if (i.val : ℤ) - j.val = 1 ∨ (j.val : ℤ) - i.val = 1 then -1
      else 0 := by rfl

/-- `Matrix.p3LapMatrix` is positive semidefinite and annihilates the all-ones vector. -/
theorem isPosSemidef_p3LapMatrix :
    p3LapMatrix.PosSemidef ∧ p3LapMatrix *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
  refine ⟨posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ p3LapMatrix *ᵥ x = (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 := by
      simp [mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hquad]; positivity
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]; norm_num

/-- Exact ascending spectrum `![0, 1, 3]` of `Matrix.p3LapMatrix`. -/
theorem eigenvaluesInc_p3LapMatrix (k : Fin (Fintype.card (Fin 3))) :
    isPosSemidef_p3LapMatrix.1.isHermitian.eigenvaluesInc k =
      ![0, 1, 3] (Fin.cast (Fintype.card_fin 3) k) := by
  let v0 : Fin 3 → ℝ := fun _ ↦ (Real.sqrt 3)⁻¹
  let v1 : Fin 3 → ℝ := ![ (Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹ ]
  let v2 : Fin 3 → ℝ := ![ (Real.sqrt 6)⁻¹, -(2 * (Real.sqrt 6)⁻¹), (Real.sqrt 6)⁻¹ ]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hv0_dot : v0 ⬝ᵥ v0 = 1 := by
    rw [show v0 ⬝ᵥ v0 = 3 * ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹) by
      simp [v0, dotProduct], ← mul_inv, h3]; norm_num
  have hv1_dot : v1 ⬝ᵥ v1 = 1 := by
    rw [show v1 ⬝ᵥ v1 = 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) by
      simp [v1, dotProduct, Fin.sum_univ_three]; ring, ← mul_inv, h2]; norm_num
  have hv2_dot : v2 ⬝ᵥ v2 = 1 := by
    rw [show v2 ⬝ᵥ v2 = 6 * ((Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹) by
      simp [v2, dotProduct, Fin.sum_univ_three]; ring, ← mul_inv, h6]; norm_num
  have hv01 : v0 ⬝ᵥ v1 = 0 := by simp [v0, v1, dotProduct, Fin.sum_univ_three]
  have hv02 : v0 ⬝ᵥ v2 = 0 := by simp [v0, v2, dotProduct, Fin.sum_univ_three]; ring
  have hv12 : v1 ⬝ᵥ v2 = 0 := by simp [v1, v2, dotProduct, Fin.sum_univ_three]
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  let qVec : Fin 3 → (Fin 3 → ℝ) := ![v2, v1, v0]
  let qFun : Fin (Fintype.card (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ WithLp.toLp 2 (qVec (e i))
  have hqOrth : Orthonormal ℝ qFun := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    obtain ⟨b, rfl⟩ := e.symm.surjective j
    have heq : e.symm a = e.symm b ↔ a = b := e.symm.apply_eq_iff_eq
    simp only [qFun, e.apply_symm_apply, heq, inner_toLp_eq_dotProduct]
    fin_cases a <;> fin_cases b <;> dsimp only <;> split_ifs with h
    · exact hv2_dot
    · exact absurd rfl h
    · exact absurd h (by decide)
    · rw [dotProduct_comm]; exact hv12
    · exact absurd h (by decide)
    · rw [dotProduct_comm]; exact hv02
    · exact absurd h (by decide)
    · exact hv12
    · exact hv1_dot
    · exact absurd rfl h
    · exact absurd h (by decide)
    · rw [dotProduct_comm]; exact hv01
    · exact absurd h (by decide)
    · exact hv02
    · exact absurd h (by decide)
    · exact hv01
    · exact hv0_dot
    · exact absurd rfl h
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range qFun) := by
    have hcard : Fintype.card (Fin (Fintype.card (Fin 3))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [Fintype.card_fin, finrank_euclideanSpace]
    exact (hqOrth.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  let b : OrthonormalBasis (Fin (Fintype.card (Fin 3))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    OrthonormalBasis.mk hqOrth hspan
  let μFin : Fin 3 → ℝ := ![3, 1, 0]
  have hμFin_anti : Antitone μFin := fun a b' hab ↦ by
    change a.val ≤ b'.val at hab
    fin_cases a <;> fin_cases b' <;> dsimp only at hab ⊢
    all_goals first
      | (norm_num [μFin]; done)
      | omega
  let μ : Fin (Fintype.card (Fin 3)) → ℝ := fun i ↦ μFin (e i)
  have hμ_anti : Antitone μ := fun i j hij ↦ hμFin_anti hij
  have heig : ∀ i : Fin (Fintype.card (Fin 3)),
      p3LapMatrix.toEuclideanLin (b i) = (μ i : ℝ) • b i := fun i ↦ by
    simp only [b, OrthonormalBasis.coe_mk]
    have hv0_eig : p3LapMatrix *ᵥ v0 = (0 : ℝ) • v0 := by
      ext r; fin_cases r <;> simp [v0, mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hv1_eig : p3LapMatrix *ᵥ v1 = (1 : ℝ) • v1 := by
      ext r; fin_cases r <;> simp [v1, mulVec, dotProduct, Fin.sum_univ_three]
    have hv2_eig : p3LapMatrix *ᵥ v2 = (3 : ℝ) • v2 := by
      ext r; fin_cases r <;> simp [v2, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    simp only [qFun, μ, e.apply_symm_apply]
    fin_cases a
    · simpa [qVec, μFin, toEuclideanLin_toLp_eq] using congrArg (WithLp.toLp 2) hv2_eig
    · simpa [qVec, μFin, toEuclideanLin_toLp_eq] using congrArg (WithLp.toLp 2) hv1_eig
    · simpa [qVec, μFin, toEuclideanLin_toLp_eq] using congrArg (WithLp.toLp 2) hv0_eig
  have hT := isSymmetric_toEuclideanLin_iff.mpr isPosSemidef_p3LapMatrix.1.isHermitian
  have hspec := hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace b.toBasis hμ_anti heig
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀, congr_fun hspec k.rev]
  obtain ⟨a, rfl⟩ := e.symm.surjective k
  have hrev : e (e.symm a).rev = a.rev := Fin.ext (by simp [e])
  have hcast : Fin.cast (Fintype.card_fin 3) (e.symm a) = a := Fin.ext rfl
  rw [hcast]
  simp only [μ, hrev]
  fin_cases a <;> simp [μFin]

/-- Deflated trace minimization witness on `Matrix.p3LapMatrix`: every
`Y : Matrix (Fin 1) (Fin 3) ℝ` with `Y * Yᵀ = 1` and `Y *ᵥ (1, 1, 1) = 0` satisfies
`1 ≤ tr (Y * p3LapMatrix * Yᵀ)`, and this minimum is attained. -/
theorem deflated_trace_min_p3Lap_witness :
    (∀ Y : Matrix (Fin 1) (Fin 3) ℝ,
      Y * Yᵀ = 1 → Y *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 →
        1 ≤ (Y * p3LapMatrix * Yᵀ).trace) ∧
    ∃ Y : Matrix (Fin 1) (Fin 3) ℝ,
      Y * Yᵀ = 1 ∧ Y *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 ∧
        (Y * p3LapMatrix * Yᵀ).trace = 1 := by
  have h1 : isPosSemidef_p3LapMatrix.1.isHermitian.eigenvaluesInc ⟨1, by simp⟩ = 1 := by
    simpa using eigenvaluesInc_p3LapMatrix ⟨1, by simp⟩
  have hd : 1 + 1 ≤ Fintype.card (Fin 3) := by simp
  constructor
  · intro Y hY hYu
    have h := sum_eigenvaluesInc_succ_le_trace_of_mulVec_eq_zero hd isPosSemidef_p3LapMatrix.1
      onesFinThree_ne_zero isPosSemidef_p3LapMatrix.2 hY hYu
    simpa [Fin.sum_univ_one, h1] using h
  · obtain ⟨Y, hY, hYu, -, htr⟩ := exists_orth_rowOrthonormal_trace_eq_sum_eigenvaluesInc_succ hd
      isPosSemidef_p3LapMatrix.1 onesFinThree_ne_zero isPosSemidef_p3LapMatrix.2
    exact ⟨Y, hY, hYu, by simpa [Fin.sum_univ_one, h1] using htr⟩

/-- Sharpness witness for orthogonal-complement deflation: dropping `Y *ᵥ (1, 1, 1) = 0` allows
`tr (Y * p3LapMatrix * Yᵀ) = 0 < 1`. -/
theorem deflated_sharpness_p3Lap_witness :
    ∃ Y : Matrix (Fin 1) (Fin 3) ℝ, Y * Yᵀ = 1 ∧ (Y * p3LapMatrix * Yᵀ).trace = 0 := by
  let Y : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt 3)⁻¹
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hY : Y * Yᵀ = 1 := by
    ext r s; fin_cases r; fin_cases s
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_three]
    have hinv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by rw [← mul_inv, h3]
    simp only [Y, Matrix.transpose_apply, Matrix.of_apply, hinv]; norm_num
  have htr : (Y * p3LapMatrix * Yᵀ).trace = 0 := by
    have hrow : p3LapMatrix *ᵥ Y 0 = 0 := by
      ext i; fin_cases i <;> simp [Y, mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [show (Y * p3LapMatrix * Yᵀ).trace = Y 0 ⬝ᵥ (p3LapMatrix *ᵥ Y 0) by
      simpa [transpose_transpose, Fin.sum_univ_one] using
        trace_transpose_mul_eq_sum_dotProduct p3LapMatrix Yᵀ, hrow, dotProduct_zero]
  exact ⟨Y, hY, htr⟩

end Witnesses

end Matrix
