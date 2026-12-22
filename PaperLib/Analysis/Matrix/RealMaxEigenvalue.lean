module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.PsdProductSpectrum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Maximum Real Eigenvalues of Finite Real Matrices and Positive-Semidefinite Pencils

This module defines the maximum real eigenvalue `Matrix.realMaxEigenvalue` of a finite real square
matrix `M : Matrix n n ℝ`, connects it to `Matrix.IsHermitian.maxEigenvalue` and the Euclidean
operator norm `‖M‖`, establishes similarity invariance for positive-semidefinite products `P * B`
via `Matrix.sqrtSandwich`, and proves the spectral characterization of asymptotic stability
`(A + B) ^ t *ᵥ v → 0` for positive-semidefinite operators `A` and `B`.

## References

* Atish Agarwala, Jeffrey Pennington, *High dimensional analysis reveals conservative sharpening
  and a stochastic edge of stability*, arXiv:2404.19261 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder
open Filter Topology

namespace Matrix

section Basic

variable {n : Type*} [Fintype n]

/-- The maximum real eigenvalue `sSup {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v}` of a finite
real square matrix `M`.

By the `Real.sSup_empty` convention, this evaluates to `0` when `M` has no real eigenvalues
(for example, when `n` is empty or when `M` is non-symmetric with empty real spectrum). -/
@[expose] noncomputable def realMaxEigenvalue (M : Matrix n n ℝ) : ℝ :=
  sSup {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v}

/-- Definitional unfolding of `Matrix.realMaxEigenvalue`. -/
theorem realMaxEigenvalue_def (M : Matrix n n ℝ) :
    realMaxEigenvalue M = sSup {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v} := rfl

private lemma mem_realEigenvalues_iff_mem_spectrum [DecidableEq n] (M : Matrix n n ℝ) (μ : ℝ) :
    (∃ v : n → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v) ↔ μ ∈ spectrum ℝ M := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff, ← Matrix.exists_mulVec_eq_zero_iff (M := μ • 1 - M)]
  refine exists_congr fun v ↦ ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm, and_comm]

/-- `Matrix.realMaxEigenvalue M` equals `sSup (spectrum ℝ M)`. -/
theorem realMaxEigenvalue_eq_sSup_spectrum [DecidableEq n] (M : Matrix n n ℝ) :
    realMaxEigenvalue M = sSup (spectrum ℝ M) := by
  rw [realMaxEigenvalue_def]
  exact congrArg sSup (Set.ext fun μ ↦ mem_realEigenvalues_iff_mem_spectrum M μ)

/-- On an empty index type, `Matrix.realMaxEigenvalue M = 0`. -/
theorem realMaxEigenvalue_of_isEmpty [IsEmpty n] (M : Matrix n n ℝ) :
    realMaxEigenvalue M = 0 := by
  have hempty : {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v} = ∅ := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro v hv _
    exact hv (Subsingleton.elim v 0)
  rw [realMaxEigenvalue_def, hempty, Real.sSup_empty]

private lemma dotProduct_self_pos_of_ne_zero {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  rw [dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- For a real symmetric matrix `M` on a nonempty index type, `Matrix.realMaxEigenvalue M` agrees
with `hM.maxEigenvalue`. -/
theorem realMaxEigenvalue_eq_maxEigenvalue [DecidableEq n] [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) : realMaxEigenvalue M = hM.maxEigenvalue := by
  rw [realMaxEigenvalue_def]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    refine ⟨(hM.eigenvectorBasis i).ofLp, ?_, ?_⟩
    · intro h0
      have h1 := hM.eigenvectorBasis.norm_eq_one i
      rw [show hM.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
      exact zero_ne_one h1
    · simpa [← hi] using hM.mulVec_eigenvectorBasis i
  · rintro μ ⟨v, hv, hMv⟩
    have hdot : v ⬝ᵥ (M *ᵥ v) ≤ hM.maxEigenvalue * (v ⬝ᵥ v) :=
      hM.dotProduct_le_maxEigenvalue_mul v
    rw [hMv, dotProduct_smul, smul_eq_mul] at hdot
    exact le_of_mul_le_mul_right hdot (dotProduct_self_pos_of_ne_zero hv)

/-- Every eigenvalue `hM.eigenvalues i` of a real symmetric matrix is at most
`Matrix.realMaxEigenvalue M`. -/
theorem eigenvalue_le_realMaxEigenvalue [DecidableEq n] {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (i : n) : hM.eigenvalues i ≤ realMaxEigenvalue M := by
  have : Nonempty n := ⟨i⟩
  rw [realMaxEigenvalue_eq_maxEigenvalue hM]
  exact hM.eigenvalues_le_maxEigenvalue i

/-- The real quadratic form bound `v ⬝ᵥ (M *ᵥ v) ≤ realMaxEigenvalue M * (v ⬝ᵥ v)` for a real
symmetric matrix `M`. -/
theorem dotProduct_mulVec_le_realMaxEigenvalue {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (v : n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ realMaxEigenvalue M * (v ⬝ᵥ v) := by
  classical
  cases isEmpty_or_nonempty n
  · have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    simp
  · rw [realMaxEigenvalue_eq_maxEigenvalue hM]
    exact hM.dotProduct_le_maxEigenvalue_mul v

/-- For a positive-semidefinite real matrix `M`, `0 ≤ Matrix.realMaxEigenvalue M`. -/
theorem realMaxEigenvalue_nonneg_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    0 ≤ realMaxEigenvalue M := by
  classical
  cases isEmpty_or_nonempty n
  · rw [realMaxEigenvalue_of_isEmpty]
  · let i : n := Classical.arbitrary n
    rw [realMaxEigenvalue_eq_maxEigenvalue hM.isHermitian]
    exact le_trans (hM.eigenvalues_nonneg i)
      (hM.isHermitian.eigenvalues_le_maxEigenvalue i)

/-- For a positive-semidefinite real matrix `M`, `Matrix.realMaxEigenvalue M` equals its
Euclidean operator norm `‖M‖`. -/
theorem realMaxEigenvalue_eq_l2_opNorm_of_posSemidef [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : realMaxEigenvalue M = ‖M‖ := by
  cases isEmpty_or_nonempty n
  · have hM0 : M = 0 := Subsingleton.elim M 0
    subst hM0
    simp [realMaxEigenvalue_of_isEmpty]
  · rw [realMaxEigenvalue_eq_maxEigenvalue hM.isHermitian, hM.l2_opNorm_eq_maxEigenvalue]

/-- For a real symmetric matrix `M` on a nonempty index type, there exists a unit-norm eigenvector
with eigenvalue `Matrix.realMaxEigenvalue M`. -/
theorem exists_unit_eigenvector_realMaxEigenvalue [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) :
    ∃ v : n → ℝ, v ⬝ᵥ v = 1 ∧ M *ᵥ v = realMaxEigenvalue M • v := by
  classical
  rw [realMaxEigenvalue_eq_maxEigenvalue hM]
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  refine ⟨(hM.eigenvectorBasis i).ofLp, ?_, ?_⟩
  · have hnorm : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
    have hsq : ‖hM.eigenvectorBasis i‖ ^ 2 = (hM.eigenvectorBasis i).ofLp ⬝ᵥ
        (hM.eigenvectorBasis i).ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [← hsq, hnorm, one_pow]
  · simpa [← hi] using hM.mulVec_eigenvectorBasis i

/-- For a diagonal matrix on a nonempty index type, `Matrix.realMaxEigenvalue` is the maximum
diagonal entry. -/
theorem realMaxEigenvalue_diagonal [DecidableEq n] [Nonempty n] (d : n → ℝ) :
    realMaxEigenvalue (Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty d := by
  refine le_antisymm ?_ ?_
  · rw [realMaxEigenvalue_def]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    refine csSup_le ⟨d i, ⟨Pi.single i 1, fun h0 ↦ by simpa using congrFun h0 i, ?_⟩⟩ ?_
    · ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    · rintro μ ⟨v, hv, hMv⟩
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
      have hj_eq : d j * v j = μ * v j := by
        simpa [mulVec_diagonal] using congrFun hMv j
      rw [mul_right_cancel₀ hj hj_eq.symm]
      exact Finset.le_sup' d (Finset.mem_univ j)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    rw [hi, realMaxEigenvalue_def]
    have hbdd : BddAbove {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ Matrix.diagonal d *ᵥ v = μ • v} := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty d, ?_⟩
      rintro μ ⟨v, hv, hMv⟩
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
      have hj_eq : d j * v j = μ * v j := by
        simpa [mulVec_diagonal] using congrFun hMv j
      rw [mul_right_cancel₀ hj hj_eq.symm]
      exact Finset.le_sup' d (Finset.mem_univ j)
    refine le_csSup hbdd ⟨Pi.single i 1, ?_, ?_⟩
    · intro h0
      have := congrFun h0 i
      simp at this
    · ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]

/-- If `A` is positive semidefinite with `‖A‖ < 1`, then `1 - A` is positive definite. -/
theorem posDef_one_sub_of_posSemidef_of_l2_opNorm_lt_one [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (hA1 : ‖A‖ < 1) : (1 - A).PosDef := by
  rw [show (1 - A : Matrix n n ℝ) = 1 - (1 : ℝ) • A by simp,
    hA.isHermitian.posDef_one_sub_smul_iff 1]
  intro j
  rw [one_mul]
  exact lt_of_le_of_lt
    ((eigenvalue_le_realMaxEigenvalue hA.isHermitian j).trans_eq
      (realMaxEigenvalue_eq_l2_opNorm_of_posSemidef hA))
    hA1

end Basic

section PsdProductsAndPencils

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a positive-semidefinite matrix `A` and any real matrix `B`, `realMaxEigenvalue (A * B)`
equals `realMaxEigenvalue (sqrtSandwich A B)`. -/
theorem realMaxEigenvalue_mul_eq_sqrtSandwich {A B : Matrix n n ℝ} (hA : A.PosSemidef) :
    realMaxEigenvalue (A * B) = realMaxEigenvalue (sqrtSandwich A B) := by
  simp_rw [realMaxEigenvalue_eq_sSup_spectrum]
  exact congrArg sSup (Set.ext fun μ ↦ Matrix.mem_spectrum_real_mul_iff hA B μ)

/-- Similarity invariance of `realMaxEigenvalue (P * B)` when `P` is positive definite. -/
theorem realMaxEigenvalue_mul_posDef_left {P B : Matrix n n ℝ} (hP : P.PosDef) :
    realMaxEigenvalue (P * B) = realMaxEigenvalue (sqrtSandwich P B) :=
  realMaxEigenvalue_mul_eq_sqrtSandwich hP.posSemidef

omit [DecidableEq n] in
/-- Nonnegativity of `realMaxEigenvalue (A * B)` for positive-semidefinite `A` and `B`. -/
theorem realMaxEigenvalue_mul_nonneg {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ realMaxEigenvalue (A * B) := by
  classical
  rw [realMaxEigenvalue_eq_sSup_spectrum]
  exact Real.sSup_nonneg fun μ hμ ↦ Matrix.nonneg_of_mem_spectrum_real_mul hA hB hμ

omit [DecidableEq n] in
/-- Nonnegativity of `realMaxEigenvalue (P * B)` for `P.PosDef` and `B.PosSemidef`. -/
theorem realMaxEigenvalue_mul_posDef_left_nonneg {P B : Matrix n n ℝ} (hP : P.PosDef)
    (hB : B.PosSemidef) : 0 ≤ realMaxEigenvalue (P * B) :=
  realMaxEigenvalue_mul_nonneg hP.posSemidef hB

omit [DecidableEq n] in
/-- Monotonicity of `realMaxEigenvalue` under positive-semidefinite addition:
`realMaxEigenvalue A ≤ realMaxEigenvalue (A + B)`. -/
theorem realMaxEigenvalue_le_realMaxEigenvalue_add {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : realMaxEigenvalue A ≤ realMaxEigenvalue (A + B) := by
  classical
  cases isEmpty_or_nonempty n
  · rw [realMaxEigenvalue_of_isEmpty, realMaxEigenvalue_of_isEmpty]
  · obtain ⟨v, hv1, hAv⟩ := exists_unit_eigenvector_realMaxEigenvalue hA.isHermitian
    have h1 : realMaxEigenvalue A = v ⬝ᵥ (A *ᵥ v) := by
      rw [hAv, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hB0 : 0 ≤ v ⬝ᵥ (B *ᵥ v) := hB.dotProduct_mulVec_nonneg v
    have h2 : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ ((A + B) *ᵥ v) := by
      rw [add_mulVec, dotProduct_add]
      linarith
    have h3 : v ⬝ᵥ ((A + B) *ᵥ v) ≤ realMaxEigenvalue (A + B) := by
      simpa [hv1] using dotProduct_mulVec_le_realMaxEigenvalue (hA.add hB).isHermitian v
    exact h1 ▸ h2.trans h3

private lemma isUnit_cfcSqrt_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef) :
    IsUnit (CFC.sqrt P) := by
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hdet : (CFC.sqrt P).det * (CFC.sqrt P).det = P.det := by
    rw [← det_mul, hsq]
  have hdet_ne : (CFC.sqrt P).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet
    exact hP.det_pos.ne' hdet.symm
  exact (Matrix.isUnit_iff_isUnit_det (CFC.sqrt P)).mpr (isUnit_iff_ne_zero.mpr hdet_ne)

omit [DecidableEq n] in
/-- Existence of a unit-norm eigenvector for `P * B` achieving `realMaxEigenvalue (P * B)` when
`P.PosDef` and `B.IsHermitian`. -/
theorem exists_unit_eigenvector_realMaxEigenvalue_mul_posDef_left [Nonempty n]
    {P B : Matrix n n ℝ} (hP : P.PosDef) (hB : B.IsHermitian) :
    ∃ w : n → ℝ, w ⬝ᵥ w = 1 ∧ (P * B) *ᵥ w = realMaxEigenvalue (P * B) • w := by
  classical
  have hS : (sqrtSandwich P B).IsHermitian := isHermitian_sqrtSandwich P hB
  obtain ⟨u, hu1, hSu⟩ := exists_unit_eigenvector_realMaxEigenvalue hS
  rw [← realMaxEigenvalue_mul_eq_sqrtSandwich hP.posSemidef] at hSu
  set R := CFC.sqrt P
  have hRu : IsUnit R := isUnit_cfcSqrt_of_posDef hP
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRu
  set v : n → ℝ := R *ᵥ u
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hu1; exact zero_ne_one hu1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : u = 0 := by
      calc u = (R⁻¹ * R) *ᵥ u := by rw [Matrix.nonsing_inv_mul R hR_det, one_mulVec]
        _ = R⁻¹ *ᵥ v := by rw [mulVec_mulVec]
        _ = 0 := by rw [hv0, mulVec_zero]
    exact hu_ne h0
  have hPv : (P * B) *ᵥ v = realMaxEigenvalue (P * B) • v := by
    have hsq : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
    calc (P * B) *ᵥ v = ((R * R) * B) *ᵥ (R *ᵥ u) := by rw [hsq]
      _ = R *ᵥ ((R * B * R) *ᵥ u) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = R *ᵥ (sqrtSandwich P B *ᵥ u) := by rw [sqrtSandwich_def]
      _ = R *ᵥ (realMaxEigenvalue (P * B) • u) := by rw [hSu]
      _ = realMaxEigenvalue (P * B) • v := by rw [mulVec_smul]
  have hvv : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv_ne
  set c : ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹
  refine ⟨c • v, ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      show c * (c * (v ⬝ᵥ v)) = (c * c) * (v ⬝ᵥ v) by ring,
      show c * c = (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v))⁻¹ by rw [mul_inv],
      Real.mul_self_sqrt hvv.le, inv_mul_cancel₀ hvv.ne']
  · rw [mulVec_smul, hPv, smul_comm]

/-- Spectral characterization of `realMaxEigenvalue (A + B) < 1` for positive-semidefinite
matrices `A` and `B`:
`realMaxEigenvalue (A + B) < 1 ↔ ‖A‖ < 1 ∧ realMaxEigenvalue ((1 - A)⁻¹ * B) < 1`. -/
theorem realMaxEigenvalue_add_lt_one_iff {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    realMaxEigenvalue (A + B) < 1 ↔ ‖A‖ < 1 ∧ realMaxEigenvalue ((1 - A)⁻¹ * B) < 1 := by
  constructor
  · intro hAB
    have hA1 : ‖A‖ < 1 := by
      rw [← realMaxEigenvalue_eq_l2_opNorm_of_posSemidef hA]
      exact (realMaxEigenvalue_le_realMaxEigenvalue_add hA hB).trans_lt hAB
    refine ⟨hA1, ?_⟩
    cases isEmpty_or_nonempty n
    · rw [realMaxEigenvalue_of_isEmpty]
      exact zero_lt_one
    · have h1A : (1 - A).PosDef := posDef_one_sub_of_posSemidef_of_l2_opNorm_lt_one hA hA1
      by_contra hnot
      have hge : 1 ≤ realMaxEigenvalue ((1 - A)⁻¹ * B) := le_of_not_gt hnot
      obtain ⟨w, hw1, hPw⟩ :=
        exists_unit_eigenvector_realMaxEigenvalue_mul_posDef_left h1A.inv hB.isHermitian
      have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hw1; exact zero_ne_one hw1
      have hBw : B *ᵥ w = realMaxEigenvalue ((1 - A)⁻¹ * B) • ((1 - A) *ᵥ w) := by
        have hdet : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det (1 - A)).mp h1A.isUnit
        calc B *ᵥ w = ((1 - A) * ((1 - A)⁻¹ * B)) *ᵥ w := by
              rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (1 - A) hdet, Matrix.one_mul]
          _ = (1 - A) *ᵥ (((1 - A)⁻¹ * B) *ᵥ w) := by rw [mulVec_mulVec]
          _ = realMaxEigenvalue ((1 - A)⁻¹ * B) • ((1 - A) *ᵥ w) := by rw [hPw, mulVec_smul]
      have hdot_pos : 0 < w ⬝ᵥ ((1 - A) *ᵥ w) := h1A.dotProduct_mulVec_pos hw_ne
      have hdot_Bw : w ⬝ᵥ ((1 - A) *ᵥ w) ≤ w ⬝ᵥ (B *ᵥ w) := by
        rw [hBw, dotProduct_smul, smul_eq_mul]
        exact le_mul_of_one_le_left hdot_pos.le hge
      have hsub_dot : w ⬝ᵥ ((1 - A) *ᵥ w) = w ⬝ᵥ w - w ⬝ᵥ (A *ᵥ w) := by
        rw [sub_mulVec, one_mulVec, dotProduct_sub]
      have h1_le : 1 ≤ realMaxEigenvalue (A + B) := by
        calc (1 : ℝ) = w ⬝ᵥ w := hw1.symm
          _ = w ⬝ᵥ (A *ᵥ w) + w ⬝ᵥ ((1 - A) *ᵥ w) := by linarith [hsub_dot]
          _ ≤ w ⬝ᵥ (A *ᵥ w) + w ⬝ᵥ (B *ᵥ w) := add_le_add_right hdot_Bw _
          _ = w ⬝ᵥ ((A + B) *ᵥ w) := by rw [add_mulVec, dotProduct_add]
          _ ≤ realMaxEigenvalue (A + B) * (w ⬝ᵥ w) :=
            dotProduct_mulVec_le_realMaxEigenvalue (hA.add hB).isHermitian w
          _ = realMaxEigenvalue (A + B) := by rw [hw1, mul_one]
      exact not_lt_of_ge h1_le hAB
  · rintro ⟨hA1, hK⟩
    cases isEmpty_or_nonempty n
    · rw [realMaxEigenvalue_of_isEmpty]
      exact zero_lt_one
    · have h1A : (1 - A).PosDef := posDef_one_sub_of_posSemidef_of_l2_opNorm_lt_one hA hA1
      obtain ⟨w, hw1, hABw⟩ :=
        exists_unit_eigenvector_realMaxEigenvalue (hA.add hB).isHermitian
      have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hw1; exact zero_ne_one hw1
      set P : Matrix n n ℝ := (1 - A)⁻¹
      have hP : P.PosDef := h1A.inv
      set R : Matrix n n ℝ := CFC.sqrt P
      have hR_tr : Rᵀ = R := by
        simpa [R] using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
      have hR_unit : IsUnit R := isUnit_cfcSqrt_of_posDef hP
      have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
      have hR_sq : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
      have hPQ : P * (1 - A) = 1 :=
        Matrix.nonsing_inv_mul (1 - A) ((Matrix.isUnit_iff_isUnit_det (1 - A)).mp h1A.isUnit)
      have hRQR : R * (1 - A) * R = 1 := by
        calc R * (1 - A) * R
            = (R⁻¹ * R) * (R * (1 - A) * R) := by rw [Matrix.nonsing_inv_mul R hR_det, one_mul]
          _ = R⁻¹ * ((R * R) * (1 - A)) * R := by simp only [Matrix.mul_assoc]
          _ = R⁻¹ * 1 * R := by rw [hR_sq, hPQ]
          _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul R hR_det]
      set u : n → ℝ := R⁻¹ *ᵥ w
      have hRu : R *ᵥ u = w := by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv R hR_det, one_mulVec]
      have hu_ne : u ≠ 0 := fun hu0 ↦ hw_ne (by rw [← hRu, hu0, mulVec_zero])
      have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu_ne
      have hu_dot_u : u ⬝ᵥ u = w ⬝ᵥ ((1 - A) *ᵥ w) := by
        calc u ⬝ᵥ u = u ⬝ᵥ ((R * (1 - A) * R) *ᵥ u) := by rw [hRQR, one_mulVec]
          _ = u ⬝ᵥ (R *ᵥ ((1 - A) *ᵥ w)) := by
            simp only [Matrix.mul_assoc, ← mulVec_mulVec, hRu]
          _ = (Rᵀ *ᵥ u) ⬝ᵥ ((1 - A) *ᵥ w) := by rw [dotProduct_mulVec, ← mulVec_transpose]
          _ = w ⬝ᵥ ((1 - A) *ᵥ w) := by rw [hR_tr, hRu]
      have hu_S_u : u ⬝ᵥ (sqrtSandwich P B *ᵥ u) = w ⬝ᵥ (B *ᵥ w) := by
        calc u ⬝ᵥ (sqrtSandwich P B *ᵥ u)
            = u ⬝ᵥ ((R * B * R) *ᵥ u) := by rw [sqrtSandwich_def]
          _ = u ⬝ᵥ (R *ᵥ (B *ᵥ w)) := by
            simp only [Matrix.mul_assoc, ← mulVec_mulVec, hRu]
          _ = (Rᵀ *ᵥ u) ⬝ᵥ (B *ᵥ w) := by rw [dotProduct_mulVec, ← mulVec_transpose]
          _ = w ⬝ᵥ (B *ᵥ w) := by rw [hR_tr, hRu]
      have hS_herm : (sqrtSandwich P B).IsHermitian := isHermitian_sqrtSandwich P hB.isHermitian
      have hS_eig : realMaxEigenvalue (sqrtSandwich P B) < 1 := by
        rwa [← realMaxEigenvalue_mul_eq_sqrtSandwich hP.posSemidef]
      have hdot_Bw : w ⬝ᵥ (B *ᵥ w) < w ⬝ᵥ ((1 - A) *ᵥ w) := by
        calc w ⬝ᵥ (B *ᵥ w) = u ⬝ᵥ (sqrtSandwich P B *ᵥ u) := hu_S_u.symm
          _ ≤ realMaxEigenvalue (sqrtSandwich P B) * (u ⬝ᵥ u) :=
            dotProduct_mulVec_le_realMaxEigenvalue hS_herm u
          _ < 1 * (u ⬝ᵥ u) := mul_lt_mul_of_pos_right hS_eig hu_pos
          _ = w ⬝ᵥ ((1 - A) *ᵥ w) := by rw [one_mul, hu_dot_u]
      have hsub_dot : w ⬝ᵥ ((1 - A) *ᵥ w) = w ⬝ᵥ w - w ⬝ᵥ (A *ᵥ w) := by
        rw [sub_mulVec, one_mulVec, dotProduct_sub]
      calc realMaxEigenvalue (A + B)
          = realMaxEigenvalue (A + B) * (w ⬝ᵥ w) := by rw [hw1, mul_one]
        _ = w ⬝ᵥ (realMaxEigenvalue (A + B) • w) := by rw [dotProduct_smul, smul_eq_mul]
        _ = w ⬝ᵥ ((A + B) *ᵥ w) := by rw [hABw]
        _ = w ⬝ᵥ (A *ᵥ w) + w ⬝ᵥ (B *ᵥ w) := by rw [add_mulVec, dotProduct_add]
        _ < w ⬝ᵥ (A *ᵥ w) + w ⬝ᵥ ((1 - A) *ᵥ w) := add_lt_add_right hdot_Bw _
        _ = 1 := by linarith [hsub_dot, hw1]

private lemma pow_mulVec_of_mulVec_eq {M : Matrix n n ℝ} {v : n → ℝ} {μ : ℝ}
    (hv : M *ᵥ v = μ • v) (t : ℕ) : M ^ t *ᵥ v = (μ ^ t) • v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, mul_comm, ← pow_succ]

/-- For a positive-semidefinite real matrix `M`, `(∀ v, M ^ t *ᵥ v → 0)` holds if and only if
`realMaxEigenvalue M < 1`. -/
theorem tendsto_pow_mulVec_zero_iff_realMaxEigenvalue_lt_one {M : Matrix n n ℝ}
    (hM : M.PosSemidef) :
    (∀ v : n → ℝ, Tendsto (fun t ↦ M ^ t *ᵥ v) atTop (𝓝 0)) ↔ realMaxEigenvalue M < 1 := by
  constructor
  · intro htend
    cases isEmpty_or_nonempty n
    · rw [realMaxEigenvalue_of_isEmpty]
      exact zero_lt_one
    · obtain ⟨v, hv1, hMv⟩ := exists_unit_eigenvector_realMaxEigenvalue hM.isHermitian
      have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hv1; exact zero_ne_one hv1
      have h0 : Tendsto (fun t ↦ (realMaxEigenvalue M ^ t) • v) atTop (𝓝 0) := by
        simpa [pow_mulVec_of_mulVec_eq hMv] using htend v
      have hnorm : Tendsto (fun t ↦ ‖(realMaxEigenvalue M ^ t) • v‖) atTop (𝓝 0) := by
        simpa using h0.norm
      have hnorm_eq : (fun t ↦ ‖(realMaxEigenvalue M ^ t) • v‖) =
          fun t ↦ ‖realMaxEigenvalue M ^ t‖ * ‖v‖ := by
        ext t; rw [norm_smul]
      rw [hnorm_eq] at hnorm
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hpow_norm : Tendsto (fun t ↦ ‖realMaxEigenvalue M ^ t‖) atTop (𝓝 0) := by
        have hdiv := hnorm.div_const ‖v‖
        simpa [mul_div_cancel_right₀ _ hv_pos.ne'] using hdiv
      have hpow : Tendsto (fun t ↦ realMaxEigenvalue M ^ t) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hpow_norm
      have habs : |realMaxEigenvalue M| < 1 :=
        (tendsto_pow_atTop_nhds_zero_iff (r := realMaxEigenvalue M)).mp hpow
      exact (abs_lt.mp habs).2
  · intro hlt v
    have hM_nonneg : 0 ≤ ‖M‖ := norm_nonneg M
    have hM_lt : ‖M‖ < 1 := by
      rwa [← realMaxEigenvalue_eq_l2_opNorm_of_posSemidef hM]
    have hbound : ∀ t : ℕ, ‖WithLp.toLp 2 (M ^ t *ᵥ v)‖ ≤ ‖M‖ ^ t * ‖WithLp.toLp 2 v‖ := by
      intro t
      rcases t with _ | t
      · simp
      · have hmul : WithLp.toLp 2 (M ^ (t + 1) *ᵥ v) =
            (M ^ (t + 1)).toEuclideanLin (WithLp.toLp 2 v) := rfl
        have hlin : ‖(M ^ (t + 1)).toEuclideanLin (WithLp.toLp 2 v)‖ ≤
            ‖M ^ (t + 1)‖ * ‖WithLp.toLp 2 v‖ :=
          Matrix.l2_opNorm_mulVec (M ^ (t + 1)) (WithLp.toLp 2 v)
        exact hmul ▸ hlin.trans
          (mul_le_mul_of_nonneg_right (norm_pow_le' M (Nat.succ_pos t)) (norm_nonneg _))
    have hpow0 : Tendsto (fun t : ℕ ↦ ‖M‖ ^ t * ‖WithLp.toLp 2 v‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hM_nonneg hM_lt).mul_const
        ‖WithLp.toLp 2 v‖
    have hnorm0 : Tendsto (fun t : ℕ ↦ ‖WithLp.toLp 2 (M ^ t *ᵥ v)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
        (fun _ ↦ norm_nonneg _) hbound
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm0
      (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    exact PiLp.norm_apply_le (WithLp.toLp 2 (M ^ t *ᵥ v)) i

/-- Asymptotic convergence `(A + B) ^ t *ᵥ v → 0` for positive-semidefinite matrices `A` and `B`
holds if and only if `‖A‖ < 1` and `realMaxEigenvalue ((1 - A)⁻¹ * B) < 1`. -/
theorem tendsto_pow_add_mulVec_zero_iff {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    (∀ v : n → ℝ, Tendsto (fun t ↦ (A + B) ^ t *ᵥ v) atTop (𝓝 0)) ↔
      ‖A‖ < 1 ∧ realMaxEigenvalue ((1 - A)⁻¹ * B) < 1 :=
  (tendsto_pow_mulVec_zero_iff_realMaxEigenvalue_lt_one (hA.add hB)).trans
    (realMaxEigenvalue_add_lt_one_iff hA hB)

end PsdProductsAndPencils

end Matrix
