module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Extremal Eigenvalue Bounds for Hermitian Matrices

For finite Hermitian and positive-semidefinite matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops complex Rayleigh quotient attainment and diagonal bounds, tuple-orthogonal
Courant–Fischer characterizations of the ascending eigenvalues `Matrix.IsHermitian.eigenvaluesInc`,
similarity-weighted Gershgorin localization, asymptotic recovery of extremal eigenvalues from
diagonal entries of matrix powers, and the trace-variance lower bound with its convergence and
exact equality characterization.

## Main declarations

- **Rayleigh attainment and diagonal bounds** (reusing Mathlib's `Matrix.IsHermitian.coe_re_diag`
  and `Matrix.IsHermitian.coe_re_apply_self`):
  `Matrix.IsHermitian.eigenvaluesInc_zero_mul_norm_sq_le_re_inner`,
  `Matrix.IsHermitian.re_inner_le_eigenvaluesInc_last_mul_norm_sq`,
  `Matrix.IsHermitian.eigenvaluesInc_zero_le_re_inner_div_norm_sq`,
  `Matrix.IsHermitian.re_inner_div_norm_sq_le_eigenvaluesInc_last`,
  `Matrix.IsHermitian.exists_unit_eigenvector_eigenvaluesInc_zero`,
  `Matrix.IsHermitian.exists_unit_eigenvector_eigenvaluesInc_last`,
  `Matrix.IsHermitian.re_diag_le_eigenvaluesInc_last`,
  `Matrix.IsHermitian.eigenvaluesInc_zero_le_re_diag`,
  `Matrix.IsHermitian.sup'_re_diag_le_eigenvaluesInc_last`.
- **Tuple-orthogonal Courant–Fischer characterizations**:
  `Matrix.IsHermitian.exists_unit_ortho_re_inner_le_eigenvaluesInc`,
  `Matrix.IsHermitian.exists_linearIndependent_ortho_eigenvaluesInc_le_re_inner`,
  `Matrix.IsHermitian.exists_unit_ortho_eigenvaluesInc_le_re_inner`,
  `Matrix.IsHermitian.exists_linearIndependent_ortho_re_inner_le_eigenvaluesInc`.
- **Similarity-weighted Gershgorin localization**:
  `Matrix.exists_norm_sub_diag_le_similarity_of_mulVec_eq_smul`,
  `Matrix.IsHermitian.eigenvaluesInc_last_le_sup'_re_diag_add_similarity`.
- **Matrix powers and diagonal-max limit convergence** (reusing Mathlib's
  `Matrix.IsHermitian.pow` and `Matrix.PosSemidef.pow`): `Matrix.PosDef.pow`,
  `Matrix.IsHermitian.pow_eq_conj_diagonal`, `Matrix.IsHermitian.re_pow_diag_eq_sum`,
  `Matrix.PosSemidef.re_pow_diag_nonneg`,
  `Matrix.PosSemidef.re_pow_diag_le_eigenvaluesInc_last_pow`,
  `Matrix.PosSemidef.rpow_sup'_re_pow_diag_le_eigenvaluesInc_last`,
  `Matrix.PosSemidef.tendsto_rpow_sup'_re_pow_diag`,
  `Matrix.PosDef.tendsto_neg_rpow_sup'_re_inv_pow_diag`.
- **PSD trace-variance lower bound**: `Matrix.traceVarianceBound`, `Matrix.traceVarianceBound_def`,
  `Matrix.PosSemidef.trace_sq_le_card_mul_trace_two_mul`,
  `Matrix.PosSemidef.sq_card_mul_eigenvaluesInc_last_pow_sub_trace_ge`,
  `Matrix.PosSemidef.traceVarianceBound_le_eigenvaluesInc_last`,
  `Matrix.PosSemidef.tendsto_traceVarianceBound`,
  `Matrix.PosSemidef.traceVarianceBound_eq_eigenvaluesInc_last_iff`.
- **Non-vacuity, separation, and similarity-Gershgorin witnesses**:
  `Matrix.hermitianExtremal_rank_one_traceVariance_witness_fin_two`,
  `Matrix.hermitianExtremal_diag_strict_separation_witness_fin_three`,
  `Matrix.hermitianExtremal_similarity_gershgorin_witness_fin_two`.

## References

* M. Rajesh Kannan, Navish Kumar, Shivaramakrishna Pragada, *Bounds for the extremal eigenvalues
  of gain Laplacian matrices*, arXiv:2102.07560 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Complex Rayleigh Attainment and Diagonal Bounds -/

section RayleighAndDiagonal

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]

private lemma eigenvaluesInc_zero_eq_eigenvalues₀_last {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
      hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [IsHermitian.eigenvaluesInc_def]
  exact congrArg hA.eigenvalues₀ (Fin.ext (by simp))

private lemma eigenvaluesInc_last_eq_eigenvalues₀_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [IsHermitian.eigenvaluesInc_def]
  exact congrArg hA.eigenvalues₀ (Fin.ext (by
    simp only [Fin.val_rev]; have := Fintype.card_pos (α := n); omega))

private lemma eigenvaluesInc_zero_le_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ hA.eigenvalues₀ i := by
  rw [eigenvaluesInc_zero_eq_eigenvalues₀_last]
  exact hA.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := i.isLt; omega)

private lemma eigenvaluesInc_le_eigenvaluesInc_last {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    hA.eigenvaluesInc i ≤
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  hA.eigenvaluesInc_mono (by rw [Fin.le_def]; dsimp; have := i.isLt; omega)

private lemma eigenvalues₀_le_eigenvaluesInc_last {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ i ≤
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [eigenvaluesInc_last_eq_eigenvalues₀_zero]
  exact hA.eigenvalues₀_antitone (Fin.zero_le i)

/-- **Lower Hermitian quadratic-form bound** over `[RCLike 𝕜]`. -/
theorem IsHermitian.eigenvaluesInc_zero_mul_norm_sq_le_re_inner {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsym : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 := by
    rw [← RCLike.conj_re, inner_conj_symm]
  have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  rw [hsym, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x,
    ← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvaluesInc_zero_le_eigenvalues₀ hA i) (sq_nonneg _)

/-- **Upper Hermitian quadratic-form bound** over `[RCLike 𝕜]`. -/
theorem IsHermitian.re_inner_le_eigenvaluesInc_last_mul_norm_sq {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        ‖x‖ ^ 2 := by
  have h := hA.neg.eigenvaluesInc_zero_mul_norm_sq_le_re_inner x
  rw [hA.eigenvaluesInc_neg, map_neg, LinearMap.neg_apply, inner_neg_right, map_neg] at h
  have hrev : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    ext; simp [Fin.val_rev]
  rw [hrev] at h
  linarith

/-- **Lower Hermitian Rayleigh quotient bound** over `[RCLike 𝕜]`. -/
theorem IsHermitian.eigenvaluesInc_zero_le_re_inner_div_norm_sq {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) :
    hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 / ‖x‖ ^ 2 :=
  (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr
    (hA.eigenvaluesInc_zero_mul_norm_sq_le_re_inner x)

/-- **Upper Hermitian Rayleigh quotient bound** over `[RCLike 𝕜]`. -/
theorem IsHermitian.re_inner_div_norm_sq_le_eigenvaluesInc_last {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 / ‖x‖ ^ 2 ≤
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr
    (hA.re_inner_le_eigenvaluesInc_last_mul_norm_sq x)

omit [Nonempty n] in
private lemma exists_unit_eigenvector_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧
      A.toEuclideanLin x = (hA.eigenvalues₀ k : 𝕜) • x ∧
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = hA.eigenvalues₀ k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  refine ⟨b k, b.orthonormal.1 k, ?_, ?_⟩
  · simpa only [IsHermitian.eigenvalues₀, RCLike.real_smul_eq_coe_smul] using
      hT.apply_eigenvectorBasis finrank_euclideanSpace k
  · have heig : A.toEuclideanLin (b k) = (hA.eigenvalues₀ k : 𝕜) • b k := by
      simpa only [IsHermitian.eigenvalues₀, RCLike.real_smul_eq_coe_smul] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace k
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp

/-- Existence of a unit eigenvector attaining `hA.eigenvaluesInc ⟨0, _⟩` over `[RCLike 𝕜]`. -/
theorem IsHermitian.exists_unit_eigenvector_eigenvaluesInc_zero {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧
      A.toEuclideanLin x = (hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ : 𝕜) • x ∧
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  simpa only [← eigenvaluesInc_zero_eq_eigenvalues₀_last hA] using
    exists_unit_eigenvector_eigenvalues₀ hA
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Existence of a unit eigenvector attaining `hA.eigenvaluesInc ⟨card n - 1, _⟩` over
`[RCLike 𝕜]`. -/
theorem IsHermitian.exists_unit_eigenvector_eigenvaluesInc_last {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧
      A.toEuclideanLin x =
        (hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : 𝕜) •
          x ∧
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
        hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  simpa only [← eigenvaluesInc_last_eq_eigenvalues₀_zero hA] using
    exists_unit_eigenvector_eigenvalues₀ hA ⟨0, Fintype.card_pos⟩

omit [Nonempty n] in
private lemma inner_single_toEuclideanLin_single (A : Matrix n n 𝕜) (i : n) :
    ⟪EuclideanSpace.single i (1 : 𝕜), A.toEuclideanLin (EuclideanSpace.single i 1)⟫_𝕜 =
      A i i := by
  simp only [EuclideanSpace.single, PiLp.inner_apply, toLpLin_apply, PiLp.ofLp_single,
    mulVec_single_one, RCLike.inner_apply', Pi.single_apply, Matrix.col_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- Every diagonal entry of a Hermitian matrix has real part at most `λ_{n-1}↑(A)`. -/
theorem IsHermitian.re_diag_le_eigenvaluesInc_last {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : n) :
    RCLike.re (A i i) ≤
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have h := hA.re_inner_le_eigenvaluesInc_last_mul_norm_sq (EuclideanSpace.single i (1 : 𝕜))
  have hnorm : ‖EuclideanSpace.single i (1 : 𝕜)‖ = 1 := by simp
  rwa [inner_single_toEuclideanLin_single, hnorm, one_pow, mul_one] at h

/-- Every diagonal entry of a Hermitian matrix has real part at least `λ₀↑(A)`. -/
theorem IsHermitian.eigenvaluesInc_zero_le_re_diag {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : n) : hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ RCLike.re (A i i) := by
  have h := hA.eigenvaluesInc_zero_mul_norm_sq_le_re_inner (EuclideanSpace.single i (1 : 𝕜))
  have hnorm : ‖EuclideanSpace.single i (1 : 𝕜)‖ = 1 := by simp
  rwa [inner_single_toEuclideanLin_single, hnorm, one_pow, mul_one] at h

/-- The maximum of the real parts of diagonal entries of a Hermitian matrix is at most
`λ_{n-1}↑(A)`. -/
theorem IsHermitian.sup'_re_diag_le_eigenvaluesInc_last {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i)) ≤
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hA.re_diag_le_eigenvaluesInc_last i

end RayleighAndDiagonal

/-! ### 2. Tuple-Orthogonal Courant–Fischer Characterizations -/

section CourantFischerTuple

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma re_inner_comm (x y : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, y⟫_𝕜 = RCLike.re ⟪y, x⟫_𝕜 := by
  rw [← RCLike.conj_re, inner_conj_symm]

/-- **Tuple-orthogonal Courant–Fischer (upper direction at ascending index `k`)**: for any
`k`-tuple `y : Fin k.1 → EuclideanSpace 𝕜 n`, there is a unit vector orthogonal to all `y j` whose
Rayleigh quotient is at most `hA.eigenvaluesInc k`. -/
theorem IsHermitian.exists_unit_ortho_re_inner_le_eigenvaluesInc {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (k : Fin (Fintype.card n)) (y : Fin k.val → EuclideanSpace 𝕜 n) :
    ∃ x : EuclideanSpace 𝕜 n, x ≠ 0 ∧ ‖x‖ = 1 ∧ (∀ j, ⟪y j, x⟫_𝕜 = 0) ∧
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ hA.eigenvaluesInc k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 n) := Submodule.span 𝕜 (Set.range y)
  have hS_dim : Module.finrank 𝕜 S ≤ k.val := by
    change Set.finrank 𝕜 (Set.range y) ≤ k.val
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := 𝕜) (b := y)
  have hW_dim : (k.rev : ℕ) + 1 ≤ Module.finrank 𝕜 Sᗮ := by
    have hsum := S.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at hsum
    have hrev : (k.rev : ℕ) + 1 = Fintype.card n - k.val := by
      simp only [Fin.val_rev]; have := k.isLt; omega
    omega
  obtain ⟨x, hxW, hx1, hxle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
    finrank_euclideanSpace k.rev Sᗮ hW_dim
  refine ⟨x, fun h0 ↦ by simp [h0] at hx1, hx1, fun j ↦ ?_, ?_⟩
  · exact Submodule.inner_right_of_mem_orthogonal (K := S) (Submodule.subset_span ⟨j, rfl⟩) hxW
  · rw [re_inner_comm]
    simpa only [eigenvaluesInc_def, IsHermitian.eigenvalues₀] using hxle

/-- **Tuple-orthogonal Courant–Fischer (lower attainment at ascending index `k`)**: there exists a
linearly independent `k`-tuple `y` such that every nonzero vector orthogonal to all `y j` has
Rayleigh quotient at least `hA.eigenvaluesInc k`. -/
theorem IsHermitian.exists_linearIndependent_ortho_eigenvaluesInc_le_re_inner
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    ∃ y : Fin k.val → EuclideanSpace 𝕜 n, LinearIndependent 𝕜 y ∧
      ∀ x : EuclideanSpace 𝕜 n, x ≠ 0 → (∀ j, ⟪y j, x⟫_𝕜 = 0) →
        hA.eigenvaluesInc k ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 / ‖x‖ ^ 2 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let f : Fin k.val → Fin (Fintype.card n) := fun j ↦ (Fin.castLT j (j.isLt.trans k.isLt)).rev
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    Fin.ext (by simpa using congrArg Fin.val (Fin.rev_injective h))
  refine ⟨b ∘ f, b.orthonormal.linearIndependent.comp f hf_inj, fun x hx hperp ↦ ?_⟩
  have hnorm_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  rw [le_div_iff₀ hnorm_pos, re_inner_comm,
    hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x]
  have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i ≤ k.rev
  · exact mul_le_mul_of_nonneg_right
      (by simpa only [eigenvaluesInc_def, IsHermitian.eigenvalues₀] using
        hT.eigenvalues_antitone finrank_euclideanSpace hi) (sq_nonneg _)
  · have hlt : (i.rev : ℕ) < k.val := by
      rw [not_le, Fin.lt_def] at hi
      simp only [Fin.val_rev] at hi ⊢
      have := k.isLt; have := i.isLt; omega
    have hfi : f ⟨i.rev.val, hlt⟩ = i := Fin.ext (by simp [f]; have := i.isLt; omega)
    have hzero : (b.repr x).ofLp i = 0 := by
      rw [b.repr_apply_apply, ← hfi]
      exact hperp ⟨i.rev.val, hlt⟩
    rw [hzero]; simp

/-- **Dual tuple-orthogonal Courant–Fischer (lower direction at ascending index `k`)**: for any
`(|n| - 1 - k)`-tuple `y`, there is a unit vector orthogonal to all `y j` whose Rayleigh quotient
is at least `hA.eigenvaluesInc k`. -/
theorem IsHermitian.exists_unit_ortho_eigenvaluesInc_le_re_inner {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (k : Fin (Fintype.card n))
    (y : Fin (Fintype.card n - 1 - k.val) → EuclideanSpace 𝕜 n) :
    ∃ x : EuclideanSpace 𝕜 n, x ≠ 0 ∧ ‖x‖ = 1 ∧ (∀ j, ⟪y j, x⟫_𝕜 = 0) ∧
      hA.eigenvaluesInc k ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  have hcast : k.rev.val = Fintype.card n - 1 - k.val := by
    simp only [Fin.val_rev]; have := k.isLt; omega
  obtain ⟨x, hx0, hx1, hperp, hle⟩ := hA.neg.exists_unit_ortho_re_inner_le_eigenvaluesInc k.rev
    (y ∘ Fin.cast hcast)
  refine ⟨x, hx0, hx1, fun j ↦ ?_, ?_⟩
  · have h := hperp (Fin.cast hcast.symm j)
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using h
  · rw [map_neg, LinearMap.neg_apply, inner_neg_right, map_neg, hA.eigenvaluesInc_neg,
      Fin.rev_rev] at hle
    linarith

/-- **Dual tuple-orthogonal Courant–Fischer (upper attainment at ascending index `k`)**: there
exists a linearly independent `(|n| - 1 - k)`-tuple `y` such that every nonzero vector orthogonal
to all `y j` has Rayleigh quotient at most `hA.eigenvaluesInc k`. -/
theorem IsHermitian.exists_linearIndependent_ortho_re_inner_le_eigenvaluesInc
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    ∃ y : Fin (Fintype.card n - 1 - k.val) → EuclideanSpace 𝕜 n, LinearIndependent 𝕜 y ∧
      ∀ x : EuclideanSpace 𝕜 n, x ≠ 0 → (∀ j, ⟪y j, x⟫_𝕜 = 0) →
        RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 / ‖x‖ ^ 2 ≤ hA.eigenvaluesInc k := by
  have hcast : k.rev.val = Fintype.card n - 1 - k.val := by
    simp only [Fin.val_rev]; have := k.isLt; omega
  obtain ⟨y, hy_lin, hbound⟩ :=
    hA.neg.exists_linearIndependent_ortho_eigenvaluesInc_le_re_inner k.rev
  let e : Fin (Fintype.card n - 1 - k.val) ≃ Fin k.rev.val := finCongr hcast.symm
  refine ⟨y ∘ e, hy_lin.comp e e.injective, fun x hx0 hperp ↦ ?_⟩
  have h := hbound x hx0 (fun j ↦ by
    have hj := hperp (e.symm j)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj)
  rw [map_neg, LinearMap.neg_apply, inner_neg_right, map_neg, neg_div,
    hA.eigenvaluesInc_neg, Fin.rev_rev] at h
  linarith

end CourantFischerTuple

/-! ### 3. Closed Gershgorin & Similarity-Gershgorin Bounds -/

section SimilarityGershgorin

/-- **Similarity-weighted Gershgorin localization**: if `A *ᵥ v = μ • v` with `v ≠ 0` over a
normed field and `c : n → 𝕜` satisfies `∀ i, c i ≠ 0`, then some row `i` satisfies
`‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, (‖c j‖ / ‖c i‖) * ‖A i j‖`. -/
theorem exists_norm_sub_diag_le_similarity_of_mulVec_eq_smul {𝕜 n : Type*} [NormedField 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} {μ : 𝕜} {v : n → 𝕜} (hv : v ≠ 0)
    (hAv : A *ᵥ v = μ • v) {c : n → 𝕜} (hc : ∀ i, c i ≠ 0) :
    ∃ i : n, ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, (‖c j‖ / ‖c i‖) * ‖A i j‖ := by
  let B : Matrix n n 𝕜 := diagonal (fun i ↦ (c i)⁻¹) * A * diagonal c
  let w : n → 𝕜 := diagonal (fun i ↦ (c i)⁻¹) *ᵥ v
  have hw0 : w ≠ 0 := fun hw ↦ hv (funext fun i ↦ by
    have hwi : (c i)⁻¹ * v i = 0 := by
      simpa only [w, mulVec_diagonal, Pi.zero_apply] using congr_fun hw i
    exact (mul_eq_zero.mp hwi).resolve_left (inv_ne_zero (hc i)))
  have hBw : B *ᵥ w = μ • w := by
    calc B *ᵥ w
        = (diagonal (fun i ↦ (c i)⁻¹) * A) *ᵥ ((diagonal c * diagonal (fun i ↦ (c i)⁻¹)) *ᵥ v) := by
          simp only [B, w, Matrix.mul_assoc, mulVec_mulVec]
      _ = (diagonal (fun i ↦ (c i)⁻¹) * A) *ᵥ v := by
          have hcd : diagonal c * diagonal (fun i ↦ (c i)⁻¹) = (1 : Matrix n n 𝕜) := by
            ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hc]
          rw [hcd, one_mulVec]
      _ = diagonal (fun i ↦ (c i)⁻¹) *ᵥ (μ • v) := by rw [← mulVec_mulVec, hAv]
      _ = μ • w := mulVec_smul _ μ v
  have hμ : Module.End.HasEigenvalue (Matrix.mulVecLin B) μ := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hmem : w ∈ Module.End.eigenspace (Matrix.mulVecLin B) μ :=
      Module.End.mem_eigenspace_iff.mpr (by simpa only [mulVecLin_apply] using hBw)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hw0 hmem
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  refine ⟨i, ?_⟩
  have hBdiag : B i i = A i i := by
    simp only [B, Matrix.mul_assoc, diagonal_mul, mul_diagonal]
    rw [mul_left_comm, inv_mul_cancel₀ (hc i), mul_one]
  have hBoff : ∀ j, ‖B i j‖ = (‖c j‖ / ‖c i‖) * ‖A i j‖ := fun j ↦ by
    simp only [B, Matrix.mul_assoc, diagonal_mul, mul_diagonal, norm_mul, norm_inv]
    rw [div_eq_mul_inv]; ring
  simpa only [hBdiag, hBoff] using hi

/-- **Similarity-weighted Gershgorin upper bound on `λ_{n-1}↑`**: for a Hermitian matrix `A`
on a nonempty finite index type and any `c : n → 𝕜` with `∀ i, c i ≠ 0`,
`λ_{n-1}↑(A) ≤ max_i (RCLike.re (A i i) + ∑ j ≠ i, (‖c j‖ / ‖c i‖) * ‖A i j‖)`. -/
theorem IsHermitian.eigenvaluesInc_last_le_sup'_re_diag_add_similarity {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {c : n → 𝕜} (hc : ∀ i, c i ≠ 0) :
    hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ RCLike.re (A i i) + ∑ j ∈ Finset.univ.erase i, (‖c j‖ / ‖c i‖) * ‖A i j‖ := by
  obtain ⟨x, hx1, hx_eig, -⟩ := hA.exists_unit_eigenvector_eigenvaluesInc_last
  have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
    have h' : x = 0 := WithLp.ofLp_injective 2 h0
    simp [h'] at hx1
  have hAx : A *ᵥ x.ofLp =
      (hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : 𝕜) •
        x.ofLp := by
    have h := congrArg WithLp.ofLp hx_eig
    simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul] using h
  obtain ⟨i, hi⟩ := exists_norm_sub_diag_le_similarity_of_mulVec_eq_smul hx0 hAx hc
  have hre :
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ -
          RCLike.re (A i i) ≤
        ‖(hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : 𝕜) -
          A i i‖ := by
    have hdiff :
        hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ -
            RCLike.re (A i i) =
          RCLike.re
            ((hA.eigenvaluesInc
                ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : 𝕜) -
              A i i) := by
      simp
    rw [hdiff]
    exact RCLike.re_le_norm _
  exact (by linarith :
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        RCLike.re (A i i) + ∑ j ∈ Finset.univ.erase i, (‖c j‖ / ‖c i‖) * ‖A i j‖).trans
    (Finset.le_sup' (fun j ↦ RCLike.re (A j j) +
      ∑ k ∈ Finset.univ.erase j, (‖c k‖ / ‖c j‖) * ‖A j k‖) (Finset.mem_univ i))

end SimilarityGershgorin

/-! ### 4. PSD Matrix Powers and Diagonal-Max Limit Convergence -/

section MatrixPowersAndDiagLimit

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Positive definiteness is preserved under natural-number matrix powers `A ^ k`. -/
private theorem PosDef.pow {A : Matrix n n 𝕜} (hA : A.PosDef) (k : ℕ) : (A ^ k).PosDef :=
  (hA.posSemidef.pow k).posDef_iff_isUnit.mpr (hA.isUnit.pow k)

/-- Unitary spectral diagonalization of matrix powers `A ^ k` for Hermitian `A`. -/
theorem IsHermitian.pow_eq_conj_diagonal {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    A ^ k = Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (diagonal fun j ↦ ((hA.eigenvalues j ^ k : ℝ) : 𝕜)) := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow]
  congr 1
  rw [diagonal_pow]
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma sum_sq_norm_eigenvectorBasis_apply {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : n) : ∑ j : n, ‖(hA.eigenvectorBasis j) i‖ ^ 2 = 1 := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.prop
  have h1 : RCLike.re ((U * star U) i i) = 1 := by rw [hU, Matrix.one_apply_eq, RCLike.one_re]
  rw [Matrix.mul_apply, map_sum] at h1
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h1
  rw [Matrix.star_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact (congrArg (fun z ↦ ‖z‖ ^ 2) (hA.eigenvectorUnitary_apply i j)).symm

/-- Spectral expansion of the real part of the `(i, i)` entry of `A ^ k` for Hermitian `A`. -/
theorem IsHermitian.re_pow_diag_eq_sum {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : ℕ) (i : n) :
    RCLike.re ((A ^ k) i i) =
      ∑ j : n, hA.eigenvalues j ^ k * ‖(hA.eigenvectorBasis j) i‖ ^ 2 := by
  rw [hA.pow_eq_conj_diagonal k, Unitary.conjStarAlgAut_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, RCLike.star_def, mul_right_comm,
    RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_comm]
  exact congrArg (fun z ↦ hA.eigenvalues j ^ k * ‖z‖ ^ 2) (hA.eigenvectorUnitary_apply i j)

/-- Every diagonal entry of `A ^ k` for a positive-semidefinite matrix has nonnegative real part. -/
theorem PosSemidef.re_pow_diag_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef) (k : ℕ) (i : n) :
    0 ≤ RCLike.re ((A ^ k) i i) := by
  rw [hA.isHermitian.re_pow_diag_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (pow_nonneg (hA.eigenvalues_nonneg j) k) (sq_nonneg _)

private lemma eigenvalues_le_eigenvaluesInc_last [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← Equiv.apply_symm_apply e i, hA.eigenvalues_apply_equivOfCardEq]
  exact eigenvalues₀_le_eigenvaluesInc_last hA (e.symm i)

/-- Every diagonal entry of `A ^ k` for a positive-semidefinite matrix on a nonempty index type
satisfies `RCLike.re ((A ^ k) i i) ≤ λ_{n-1}↑(A) ^ k`. -/
theorem PosSemidef.re_pow_diag_le_eigenvaluesInc_last_pow [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (k : ℕ) (i : n) :
    RCLike.re ((A ^ k) i i) ≤
      hA.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k := by
  rw [hA.isHermitian.re_pow_diag_eq_sum]
  calc ∑ j : n, hA.isHermitian.eigenvalues j ^ k * ‖(hA.isHermitian.eigenvectorBasis j) i‖ ^ 2
      ≤ ∑ j : n,
          hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k *
            ‖(hA.isHermitian.eigenvectorBasis j) i‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hA.eigenvalues_nonneg j)
            (eigenvalues_le_eigenvaluesInc_last hA.isHermitian j) k) (sq_nonneg _)
    _ = hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k := by
        rw [← Finset.mul_sum, sum_sq_norm_eigenvectorBasis_apply hA.isHermitian i, mul_one]

/-- For positive-semidefinite `A` on a nonempty index type and `1 ≤ k`, the `1 / k`-th power of
the maximum diagonal entry of `A ^ k` is at most `λ_{n-1}↑(A)`. -/
theorem PosSemidef.rpow_sup'_re_pow_diag_le_eigenvaluesInc_last [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ RCLike.re ((A ^ k) i i)) ^ ((1 : ℝ) / k) ≤
      hA.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hmax_nn : 0 ≤ hA.isHermitian.eigenvaluesInc
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    hA.eigenvaluesInc_nonneg _
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ RCLike.re ((A ^ k) i i) :=
    (hA.re_pow_diag_nonneg k i₀).trans
      (Finset.le_sup' (fun i ↦ RCLike.re ((A ^ k) i i)) (Finset.mem_univ i₀))
  have hsup_le :
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ RCLike.re ((A ^ k) i i)) ≤
        hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      hA.re_pow_diag_le_eigenvaluesInc_last_pow k i
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (Finset.univ.sup' Finset.univ_nonempty fun i ↦ RCLike.re ((A ^ k) i i)) ^ ((1 : ℝ) / k)
      ≤ (hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow hsup_nn hsup_le (by positivity)
    _ = hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
        rw [← Real.rpow_natCast, one_div, Real.rpow_rpow_inv hmax_nn hk0]

private lemma tendsto_const_rpow_one_div_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun k : ℕ ↦ c ^ ((1 : ℝ) / k)) Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ c ^ ((1 : ℝ) / k)) Filter.atTop (nhds (c ^ (0 : ℝ))) :=
    tendsto_const_nhds.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')
  simpa only [Real.rpow_zero] using hlim

/-- **Diagonal-max asymptotic limit for PSD matrices**: for `hA : A.PosSemidef` on a nonempty index
type, `(max_i RCLike.re ((A ^ k) i i)) ^ (1 / k) → λ_{n-1}↑(A)` as `k → ∞`. -/
theorem PosSemidef.tendsto_rpow_sup'_re_pow_diag [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ RCLike.re ((A ^ k) i i)) ^ ((1 : ℝ) / k))
      Filter.atTop (nhds (hA.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) := by
  have hmax_nn : 0 ≤ hA.isHermitian.eigenvaluesInc
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    hA.eigenvaluesInc_nonneg _
  rcases hmax_nn.eq_or_lt with hzero | hpos
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hup := hA.rpow_sup'_re_pow_diag_le_eigenvaluesInc_last hk
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hlo : 0 ≤ (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        RCLike.re ((A ^ k) i i)) ^ ((1 : ℝ) / k) :=
      Real.rpow_nonneg ((hA.re_pow_diag_nonneg k i₀).trans
        (Finset.le_sup' (fun i ↦ RCLike.re ((A ^ k) i i)) (Finset.mem_univ i₀))) _
    linarith
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    let j₀ : n := e ⟨0, Fintype.card_pos⟩
    have hj₀ : hA.isHermitian.eigenvalues j₀ =
        hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      simpa only [j₀] using
        (hA.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩).trans
          (eigenvaluesInc_last_eq_eigenvalues₀_zero hA.isHermitian).symm
    have hnorm : ∑ i : n, ‖(hA.isHermitian.eigenvectorBasis j₀) i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hA.isHermitian.eigenvectorBasis.orthonormal.1 j₀, one_pow]
    have hne : ∃ i₀ : n, 0 < ‖(hA.isHermitian.eigenvectorBasis j₀) i₀‖ ^ 2 := by
      by_contra! hall
      have hle0 : ∑ i : n, ‖(hA.isHermitian.eigenvectorBasis j₀) i‖ ^ 2 ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hall i
      linarith
    obtain ⟨i₀, hc_pos⟩ := hne
    set c : ℝ := ‖(hA.isHermitian.eigenvectorBasis j₀) i₀‖ ^ 2
    have hlower : ∀ᶠ k : ℕ in Filter.atTop,
        hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * c ^ ((1 : ℝ) / k) ≤
          (Finset.univ.sup' Finset.univ_nonempty fun i ↦
            RCLike.re ((A ^ k) i i)) ^ ((1 : ℝ) / k) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hterm :
          hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k * c ≤
            RCLike.re ((A ^ k) i₀ i₀) := by
        rw [hA.isHermitian.re_pow_diag_eq_sum, ← hj₀]
        dsimp only [c]
        exact Finset.single_le_sum
          (f := fun j ↦ hA.isHermitian.eigenvalues j ^ k *
            ‖(hA.isHermitian.eigenvectorBasis j) i₀‖ ^ 2)
          (fun j _ ↦ mul_nonneg (pow_nonneg (hA.eigenvalues_nonneg j) k) (sq_nonneg _))
          (Finset.mem_univ j₀)
      have hsup :
          hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k * c ≤
            Finset.univ.sup' Finset.univ_nonempty fun i ↦ RCLike.re ((A ^ k) i i) :=
        hterm.trans (Finset.le_sup' (fun i ↦ RCLike.re ((A ^ k) i i)) (Finset.mem_univ i₀))
      have hmul_pow :
          (hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k * c) ^
            ((1 : ℝ) / k) =
          hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
            c ^ ((1 : ℝ) / k) := by
        rw [Real.mul_rpow (pow_nonneg hmax_nn k) hc_pos.le, ← Real.rpow_natCast, one_div,
          Real.rpow_rpow_inv hmax_nn hk0]
      rw [← hmul_pow]
      exact Real.rpow_le_rpow (mul_nonneg (pow_nonneg hmax_nn k) hc_pos.le) hsup (by positivity)
    have hupper : ∀ᶠ k : ℕ in Filter.atTop,
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          RCLike.re ((A ^ k) i i)) ^ ((1 : ℝ) / k) ≤
          hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
      Filter.eventually_atTop.mpr ⟨1, fun _ hk ↦ hA.rpow_sup'_re_pow_diag_le_eigenvaluesInc_last hk⟩
    have hlim_lo : Filter.Tendsto
        (fun k : ℕ ↦
          hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * c ^ ((1 : ℝ) / k))
        Filter.atTop (nhds (hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) := by
      simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_const_rpow_one_div_atTop hc_pos)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlower hupper

private lemma posDef_eigenvaluesInc_zero_pos [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    0 < hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  rw [eigenvaluesInc_zero_eq_eigenvalues₀_last, ← hA.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hA.eigenvalues_pos _

private lemma posDef_eigenvaluesInc_last_inv [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    hA.inv.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹ := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hdetA := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  set w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  have hpos : ∀ r, 0 < hA.isHermitian.eigenvaluesInc r := fun r ↦ by
    rw [IsHermitian.eigenvaluesInc_def, ← hA.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hA.eigenvalues_pos _
  have hw : ∀ r, A⁻¹.toEuclideanLin (w r) =
      ((hA.isHermitian.eigenvaluesInc r)⁻¹ : 𝕜) • w r := by
    intro r
    have heig : A.toEuclideanLin (w r) = (hA.isHermitian.eigenvaluesInc r : 𝕜) • w r := by
      simpa only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace r.rev
    have hid : A⁻¹.toEuclideanLin (A.toEuclideanLin (w r)) = w r := by
      apply WithLp.ofLp_injective 2; change A⁻¹ *ᵥ (A *ᵥ (w r).ofLp) = (w r).ofLp
      rw [mulVec_mulVec, nonsing_inv_mul A hdetA, one_mulVec]
    have hmul : (hA.isHermitian.eigenvaluesInc r : 𝕜) • A⁻¹.toEuclideanLin (w r) = w r := by
      simpa only [heig, map_smul] using hid
    have hne : (hA.isHermitian.eigenvaluesInc r : 𝕜) ≠ 0 := by exact_mod_cast (hpos r).ne'
    calc A⁻¹.toEuclideanLin (w r)
        = (hA.isHermitian.eigenvaluesInc r : 𝕜)⁻¹ •
            ((hA.isHermitian.eigenvaluesInc r : 𝕜) • A⁻¹.toEuclideanLin (w r)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = ((hA.isHermitian.eigenvaluesInc r)⁻¹ : 𝕜) • w r := by rw [hmul]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian) finrank_euclideanSpace w.toBasis
    (fun _ _ hrs ↦ inv_anti₀ (hpos _) (hA.isHermitian.eigenvaluesInc_mono hrs))
    (fun r ↦ by simpa only [OrthonormalBasis.coe_toBasis, RCLike.ofReal_inv] using hw r)
  have h0 : hA.inv.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹ := by
    simpa only [IsHermitian.eigenvalues₀] using congrFun heq ⟨0, Fintype.card_pos⟩
  exact (eigenvaluesInc_last_eq_eigenvalues₀_zero hA.inv.isHermitian).trans h0

/-- **Diagonal-max asymptotic limit for positive-definite inverses**: for `hA : A.PosDef` on a
nonempty index type, `(max_i RCLike.re ((A⁻¹ ^ k) i i)) ^ (-(1 : ℝ) / k)` converges to
`λ₀↑(A)` as `k → ∞`. -/
theorem PosDef.tendsto_neg_rpow_sup'_re_inv_pow_diag [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.PosDef) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          RCLike.re ((A⁻¹ ^ k) i i)) ^ (-(1 : ℝ) / k))
      Filter.atTop (nhds (hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)) := by
  have hlim := hA.inv.posSemidef.tendsto_rpow_sup'_re_pow_diag
  rw [posDef_eigenvaluesInc_last_inv hA] at hlim
  have hinv := hlim.inv₀ (inv_ne_zero (posDef_eigenvaluesInc_zero_pos hA).ne')
  rw [inv_inv] at hinv
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine hinv.congr fun k ↦ ?_
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ RCLike.re ((A⁻¹ ^ k) i i) :=
    (hA.inv.posSemidef.re_pow_diag_nonneg k i₀).trans
      (Finset.le_sup' (fun i ↦ RCLike.re ((A⁻¹ ^ k) i i)) (Finset.mem_univ i₀))
  rw [neg_div, Real.rpow_neg hsup_nn]

end MatrixPowersAndDiagLimit

/-! ### 5. PSD Trace-Variance Lower Bound, Convergence, and Equality Characterization -/

section TraceVarianceBound

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The `k`-th trace-variance lower bound `β_k(A)` for the largest eigenvalue of a matrix `A`
on `n`, defined by
`((Re tr(A^k)) / |n| + √((|n| Re tr(A^(2k)) - (Re tr(A^k))²) / (|n|² (|n| - 1)))) ^ (1 / k)`. -/
@[expose] noncomputable def traceVarianceBound (A : Matrix n n 𝕜) (k : ℕ) : ℝ :=
  ((RCLike.re (A ^ k).trace) / Fintype.card n +
    Real.sqrt (((Fintype.card n : ℝ) * RCLike.re (A ^ (2 * k)).trace -
        (RCLike.re (A ^ k).trace) ^ 2) /
      ((Fintype.card n : ℝ) ^ 2 * ((Fintype.card n : ℝ) - 1)))) ^ ((1 : ℝ) / k)

/-- Definitional formula for `Matrix.traceVarianceBound`. -/
theorem traceVarianceBound_def (A : Matrix n n 𝕜) (k : ℕ) :
    traceVarianceBound A k =
      ((RCLike.re (A ^ k).trace) / Fintype.card n +
        Real.sqrt (((Fintype.card n : ℝ) * RCLike.re (A ^ (2 * k)).trace -
            (RCLike.re (A ^ k).trace) ^ 2) /
          ((Fintype.card n : ℝ) ^ 2 * ((Fintype.card n : ℝ) - 1)))) ^ ((1 : ℝ) / k) := rfl

private lemma re_pow_trace_eq_sum_eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (m : ℕ) :
    RCLike.re (A ^ m).trace = ∑ i : Fin (Fintype.card n), hA.eigenvaluesInc i ^ m := by
  have htr : RCLike.re (A ^ m).trace = ∑ j : n, hA.eigenvalues j ^ m := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, map_sum, hA.re_pow_diag_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnorm : ∑ i : n, ‖(hA.eigenvectorBasis j) i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 j, one_pow]
    rw [← Finset.mul_sum, hnorm, mul_one]
  rw [htr]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.sum_comp]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_).symm
  simp only [Fin.revPerm_apply, IsHermitian.eigenvaluesInc_def, e]
  simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- **Trace Cauchy–Schwarz inequality for matrix powers**: for `hA : A.PosSemidef`,
`(RCLike.re (A ^ k).trace) ^ 2 ≤ Fintype.card n * RCLike.re (A ^ (2 * k)).trace`. -/
theorem PosSemidef.trace_sq_le_card_mul_trace_two_mul {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (k : ℕ) :
    (RCLike.re (A ^ k).trace) ^ 2 ≤
      (Fintype.card n : ℝ) * RCLike.re (A ^ (2 * k)).trace := by
  rw [re_pow_trace_eq_sum_eigenvaluesInc hA.isHermitian k,
    re_pow_trace_eq_sum_eigenvaluesInc hA.isHermitian (2 * k)]
  have hsq : ∑ i : Fin (Fintype.card n), hA.isHermitian.eigenvaluesInc i ^ (2 * k) =
      ∑ i : Fin (Fintype.card n), (hA.isHermitian.eigenvaluesInc i ^ k) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm k 2]
  rw [hsq]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (Fintype.card n))))
      (f := fun i ↦ hA.isHermitian.eigenvaluesInc i ^ k)

variable [Nonempty n]

private lemma card_mul_sum_sq_sub_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (M : ℝ) :
    (Fintype.card ι : ℝ) * ∑ i : ι, (M - a i) ^ 2 =
      ((Fintype.card ι : ℝ) * M - ∑ i : ι, a i) ^ 2 +
        ((Fintype.card ι : ℝ) * ∑ i : ι, a i ^ 2 - (∑ i : ι, a i) ^ 2) := by
  have h1 : ∑ i : ι, (M - a i) ^ 2 =
      (Fintype.card ι : ℝ) * M ^ 2 - 2 * M * ∑ i : ι, a i + ∑ i : ι, a i ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  rw [h1]
  ring

private lemma sq_sum_sub_sum_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (∑ i : ι, d i) ^ 2 - ∑ i : ι, d i ^ 2 =
      ∑ i : ι, d i * ∑ j ∈ Finset.univ.erase i, d j := by
  rw [sq, Finset.sum_mul]
  have hsplit : ∀ i : ι, d i * ∑ j : ι, d j =
      d i ^ 2 + d i * ∑ j ∈ Finset.univ.erase i, d j := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i), mul_add, sq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  exact add_sub_cancel_left _ _

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) : ∑ i : ι, d i ^ 2 ≤ (∑ i : ι, d i) ^ 2 := by
  classical
  have hdiff : 0 ≤ (∑ i : ι, d i) ^ 2 - ∑ i : ι, d i ^ 2 := by
    rw [sq_sum_sub_sum_sq_eq]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hd i) (Finset.sum_nonneg fun j _ ↦ hd j)
  linarith

private lemma traceVariance_gap_identity {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (k : ℕ) :
    let N : ℝ := Fintype.card n
    let M : ℝ :=
      hA.isHermitian.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let d : Fin (Fintype.card n) → ℝ := fun i ↦ M ^ k - hA.isHermitian.eigenvaluesInc i ^ k
    (N - 1) * (N * M ^ k - RCLike.re (A ^ k).trace) ^ 2 -
        (N * RCLike.re (A ^ (2 * k)).trace - (RCLike.re (A ^ k).trace) ^ 2) =
      N * ((∑ i, d i) ^ 2 - ∑ i, d i ^ 2) := by
  intro N M d
  rw [re_pow_trace_eq_sum_eigenvaluesInc hA.isHermitian k,
    re_pow_trace_eq_sum_eigenvaluesInc hA.isHermitian (2 * k)]
  have h2k : ∑ i : Fin (Fintype.card n), hA.isHermitian.eigenvaluesInc i ^ (2 * k) =
      ∑ i : Fin (Fintype.card n), (hA.isHermitian.eigenvaluesInc i ^ k) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm k 2]
  have hd_sum : ∑ i : Fin (Fintype.card n), d i =
      N * M ^ k - ∑ i : Fin (Fintype.card n), hA.isHermitian.eigenvaluesInc i ^ k := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, N]
  have hvar := card_mul_sum_sq_sub_eq (fun i ↦ hA.isHermitian.eigenvaluesInc i ^ k) (M ^ k)
  simp only [Fintype.card_fin] at hvar
  rw [h2k, hd_sum]
  change (N - 1) * (N * M ^ k - ∑ i, hA.isHermitian.eigenvaluesInc i ^ k) ^ 2 -
      (N * ∑ i, (hA.isHermitian.eigenvaluesInc i ^ k) ^ 2 -
        (∑ i, hA.isHermitian.eigenvaluesInc i ^ k) ^ 2) =
    N * ((N * M ^ k - ∑ i, hA.isHermitian.eigenvaluesInc i ^ k) ^ 2 - ∑ i, d i ^ 2)
  have hvar' : N * ∑ i, d i ^ 2 =
      (N * M ^ k - ∑ i, hA.isHermitian.eigenvaluesInc i ^ k) ^ 2 +
        (N * ∑ i, (hA.isHermitian.eigenvaluesInc i ^ k) ^ 2 -
          (∑ i, hA.isHermitian.eigenvaluesInc i ^ k) ^ 2) := hvar
  linarith

/-- **Gap-squared trace-variance inequality**: for `hA : A.PosSemidef` and `2 ≤ Fintype.card n`,
`((|n| * Re tr(A^(2k)) - (Re tr(A^k))²) / (|n| - 1)) ≤ (|n| * λ_{n-1}↑(A)^k - Re tr(A^k))²`. -/
theorem PosSemidef.sq_card_mul_eigenvaluesInc_last_pow_sub_trace_ge {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hcard : 2 ≤ Fintype.card n) (k : ℕ) :
    ((Fintype.card n : ℝ) * RCLike.re (A ^ (2 * k)).trace - (RCLike.re (A ^ k).trace) ^ 2) /
        ((Fintype.card n : ℝ) - 1) ≤
      ((Fintype.card n : ℝ) *
          hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k -
        RCLike.re (A ^ k).trace) ^ 2 := by
  have hNm1 : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
    linarith
  rw [div_le_iff₀ hNm1, mul_comm]
  have hid := traceVariance_gap_identity hA k
  have hd_nn : ∀ i : Fin (Fintype.card n),
      0 ≤ hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k -
        hA.isHermitian.eigenvaluesInc i ^ k := fun i ↦
    sub_nonneg.mpr (pow_le_pow_left₀ (hA.eigenvaluesInc_nonneg i)
      (eigenvaluesInc_le_eigenvaluesInc_last hA.isHermitian i) k)
  have hge := sum_sq_le_sq_sum_of_nonneg hd_nn
  have hN_nn : (0 : ℝ) ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma traceVariance_base_le_eigenvaluesInc_last_pow {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hcard : 2 ≤ Fintype.card n) (k : ℕ) :
    let N : ℝ := Fintype.card n
    let V : ℝ := (N * RCLike.re (A ^ (2 * k)).trace - (RCLike.re (A ^ k).trace) ^ 2) /
      (N ^ 2 * (N - 1))
    (RCLike.re (A ^ k).trace) / N + Real.sqrt V ≤
      hA.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k := by
  intro N V
  have hN_pos : (0 : ℝ) < N := by positivity
  have hNm1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
    change (0 : ℝ) < (Fintype.card n : ℝ) - 1
    linarith
  have hgap := hA.sq_card_mul_eigenvaluesInc_last_pow_sub_trace_ge hcard k
  have hdiv : V ≤
      (hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k -
        (RCLike.re (A ^ k).trace) / N) ^ 2 := by
    have h1 : V = ((N * RCLike.re (A ^ (2 * k)).trace - (RCLike.re (A ^ k).trace) ^ 2) / (N - 1)) /
        N ^ 2 := by simp only [V]; field_simp
    have h2 :
        (hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k -
          (RCLike.re (A ^ k).trace) / N) ^ 2 =
        (N * hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k -
          RCLike.re (A ^ k).trace) ^ 2 / N ^ 2 := by
      field_simp
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hgap (sq_nonneg N)
  have htr_le : RCLike.re (A ^ k).trace ≤
      N * hA.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k := by
    rw [re_pow_trace_eq_sum_eigenvaluesInc hA.isHermitian k]
    calc ∑ i : Fin (Fintype.card n), hA.isHermitian.eigenvaluesInc i ^ k
        ≤ ∑ _i : Fin (Fintype.card n),
            hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hA.eigenvaluesInc_nonneg i)
            (eigenvaluesInc_le_eigenvaluesInc_last hA.isHermitian i) k
      _ = N * hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k := by simp [N]
  have hdiff_nn :
      0 ≤ hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k -
        (RCLike.re (A ^ k).trace) / N := by
    rw [sub_nonneg, div_le_iff₀ hN_pos]
    simpa only [mul_comm] using htr_le
  have hsqrt :
      Real.sqrt V ≤
        hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k -
          (RCLike.re (A ^ k).trace) / N := by
    calc Real.sqrt V ≤ Real.sqrt ((hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k -
            (RCLike.re (A ^ k).trace) / N) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k -
          (RCLike.re (A ^ k).trace) / N :=
          Real.sqrt_sq hdiff_nn
  linarith

omit [Nonempty n] in
private lemma re_pow_trace_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef) (k : ℕ) :
    0 ≤ RCLike.re (A ^ k).trace := by
  rw [re_pow_trace_eq_sum_eigenvaluesInc hA.isHermitian k]
  exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (hA.eigenvaluesInc_nonneg i) k

/-- **PSD trace-variance lower bound**: for `hA : A.PosSemidef`, `2 ≤ Fintype.card n`, and
`1 ≤ k`, `traceVarianceBound A k ≤ hA.isHermitian.eigenvaluesInc ⟨card n - 1, _⟩`. -/
theorem PosSemidef.traceVarianceBound_le_eigenvaluesInc_last {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hcard : 2 ≤ Fintype.card n) {k : ℕ} (hk : 1 ≤ k) :
    traceVarianceBound A k ≤
      hA.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [traceVarianceBound_def]
  have hbase_nn : 0 ≤ (RCLike.re (A ^ k).trace) / Fintype.card n +
      Real.sqrt (((Fintype.card n : ℝ) * RCLike.re (A ^ (2 * k)).trace -
          (RCLike.re (A ^ k).trace) ^ 2) /
        ((Fintype.card n : ℝ) ^ 2 * ((Fintype.card n : ℝ) - 1))) :=
    add_nonneg (div_nonneg (re_pow_trace_nonneg hA k) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hmax_nn : 0 ≤ hA.isHermitian.eigenvaluesInc
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    hA.eigenvaluesInc_nonneg _
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc _ ≤ (hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow hbase_nn (traceVariance_base_le_eigenvaluesInc_last_pow hA hcard k)
          (by positivity)
    _ = hA.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
        rw [← Real.rpow_natCast, one_div, Real.rpow_rpow_inv hmax_nn hk0]

/-- **Limit convergence of `traceVarianceBound`**: for `hA : A.PosSemidef` and
`2 ≤ Fintype.card n`, `traceVarianceBound A k → hA.isHermitian.eigenvaluesInc ⟨card n - 1, _⟩`
as `k → ∞`. -/
theorem PosSemidef.tendsto_traceVarianceBound {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hcard : 2 ≤ Fintype.card n) :
    Filter.Tendsto (fun k : ℕ ↦ traceVarianceBound A k) Filter.atTop
      (nhds (hA.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) := by
  have hmax_nn : 0 ≤ hA.isHermitian.eigenvaluesInc
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    hA.eigenvaluesInc_nonneg _
  have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by positivity
  rcases hmax_nn.eq_or_lt with hzero | hpos
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hup := hA.traceVarianceBound_le_eigenvaluesInc_last hcard hk
    have hlo : 0 ≤ traceVarianceBound A k := by
      rw [traceVarianceBound_def]
      exact Real.rpow_nonneg (add_nonneg (div_nonneg (re_pow_trace_nonneg hA k) hN_pos.le)
        (Real.sqrt_nonneg _)) _
    linarith
  · have hlower : ∀ᶠ k : ℕ in Filter.atTop,
        hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
          ((Fintype.card n : ℝ)⁻¹) ^ ((1 : ℝ) / k) ≤ traceVarianceBound A k := by
      refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hterm :
          hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k ≤
            RCLike.re (A ^ k).trace := by
        rw [re_pow_trace_eq_sum_eigenvaluesInc hA.isHermitian k]
        exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (hA.eigenvaluesInc_nonneg i) k)
          (Finset.mem_univ _)
      have hbase_ge :
          hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k *
            (Fintype.card n : ℝ)⁻¹ ≤
          (RCLike.re (A ^ k).trace) / Fintype.card n +
            Real.sqrt (((Fintype.card n : ℝ) * RCLike.re (A ^ (2 * k)).trace -
                (RCLike.re (A ^ k).trace) ^ 2) /
              ((Fintype.card n : ℝ) ^ 2 * ((Fintype.card n : ℝ) - 1))) := by
        calc hA.isHermitian.eigenvaluesInc
                ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k *
              (Fintype.card n : ℝ)⁻¹
            = hA.isHermitian.eigenvaluesInc
                ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k /
              Fintype.card n := by rw [div_eq_mul_inv]
          _ ≤ (RCLike.re (A ^ k).trace) / Fintype.card n :=
              div_le_div_of_nonneg_right hterm hN_pos.le
          _ ≤ _ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have hmul_pow :
          (hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ k *
            (Fintype.card n : ℝ)⁻¹) ^ ((1 : ℝ) / k) =
          hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
            ((Fintype.card n : ℝ)⁻¹) ^ ((1 : ℝ) / k) := by
        rw [Real.mul_rpow (pow_nonneg hmax_nn k) (inv_nonneg.mpr hN_pos.le),
          ← Real.rpow_natCast, one_div, Real.rpow_rpow_inv hmax_nn hk0]
      rw [← hmul_pow, traceVarianceBound_def]
      exact Real.rpow_le_rpow (mul_nonneg (pow_nonneg hmax_nn k) (inv_nonneg.mpr hN_pos.le))
        hbase_ge (by positivity)
    have hupper : ∀ᶠ k : ℕ in Filter.atTop,
        traceVarianceBound A k ≤
          hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
      Filter.eventually_atTop.mpr
        ⟨1, fun _ hk ↦ hA.traceVarianceBound_le_eigenvaluesInc_last hcard hk⟩
    have hlim_lo : Filter.Tendsto
        (fun k : ℕ ↦
          hA.isHermitian.eigenvaluesInc
              ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
            ((Fintype.card n : ℝ)⁻¹) ^ ((1 : ℝ) / k))
        Filter.atTop (nhds (hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) := by
      simpa only [mul_one] using
        tendsto_const_nhds.mul (tendsto_const_rpow_one_div_atTop (inv_pos.mpr hN_pos))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlower hupper

/-- **Exact equality characterization for `traceVarianceBound`**: for `hA : A.PosSemidef`,
`2 ≤ Fintype.card n`, and `1 ≤ k`, equality
`traceVarianceBound A k = hA.isHermitian.eigenvaluesInc ⟨card n - 1, _⟩` holds if and only if
all `n - 1` largest eigenvalues coincide with `λ_{n-1}↑(A)` (every `i : Fin (Fintype.card n)`
with `1 ≤ i.1` satisfies `hA.isHermitian.eigenvaluesInc i = λ_{n-1}↑(A)`). -/
theorem PosSemidef.traceVarianceBound_eq_eigenvaluesInc_last_iff {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hcard : 2 ≤ Fintype.card n) {k : ℕ} (hk : 1 ≤ k) :
    traceVarianceBound A k =
        hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ↔
      ∀ i : Fin (Fintype.card n), 1 ≤ i.val →
        hA.isHermitian.eigenvaluesInc i =
          hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let N : ℝ := Fintype.card n
  let M : ℝ :=
    hA.isHermitian.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let V : ℝ := (N * RCLike.re (A ^ (2 * k)).trace - (RCLike.re (A ^ k).trace) ^ 2) /
    (N ^ 2 * (N - 1))
  let B : ℝ := (RCLike.re (A ^ k).trace) / N + Real.sqrt V
  let d : Fin (Fintype.card n) → ℝ := fun i ↦ M ^ k - hA.isHermitian.eigenvaluesInc i ^ k
  have hN_pos : (0 : ℝ) < N := by positivity
  have hNm1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hcard
    change (0 : ℝ) < (Fintype.card n : ℝ) - 1
    linarith
  have hV_nn : 0 ≤ V := div_nonneg
    (sub_nonneg.mpr (hA.trace_sq_le_card_mul_trace_two_mul k))
    (mul_nonneg (sq_nonneg N) hNm1.le)
  have hB_nn : 0 ≤ B :=
    add_nonneg (div_nonneg (re_pow_trace_nonneg hA k) hN_pos.le) (Real.sqrt_nonneg V)
  have hM_nn : 0 ≤ M := hA.eigenvaluesInc_nonneg _
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦
    sub_nonneg.mpr (pow_le_pow_left₀ (hA.eigenvaluesInc_nonneg i)
      (eigenvaluesInc_le_eigenvaluesInc_last hA.isHermitian i) k)
  have hstep1 : traceVarianceBound A k = M ↔ B = M ^ k := by
    rw [traceVarianceBound_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hpow := congrArg (fun t : ℝ ↦ t ^ (k : ℝ)) h
      rwa [one_div, Real.rpow_inv_rpow hB_nn hk0, Real.rpow_natCast] at hpow
    · change B ^ ((1 : ℝ) / k) = M
      rw [h, ← Real.rpow_natCast, one_div, Real.rpow_rpow_inv hM_nn hk0]
  have hstep2 : B = M ^ k ↔
      (N - 1) * (N * M ^ k - RCLike.re (A ^ k).trace) ^ 2 -
        (N * RCLike.re (A ^ (2 * k)).trace - (RCLike.re (A ^ k).trace) ^ 2) = 0 := by
    have hle := traceVariance_base_le_eigenvaluesInc_last_pow hA hcard k
    have hsqrt_le : Real.sqrt V ≤ M ^ k - (RCLike.re (A ^ k).trace) / N := by
      change B ≤ M ^ k at hle; linarith
    have hdiff_nn : 0 ≤ M ^ k - (RCLike.re (A ^ k).trace) / N :=
      (Real.sqrt_nonneg V).trans hsqrt_le
    have heq_sqrt : B = M ^ k ↔ Real.sqrt V = M ^ k - (RCLike.re (A ^ k).trace) / N := by
      change (RCLike.re (A ^ k).trace) / N + Real.sqrt V = M ^ k ↔ _
      constructor <;> intro h <;> linarith
    have heq_sq : Real.sqrt V = M ^ k - (RCLike.re (A ^ k).trace) / N ↔
        V = (M ^ k - (RCLike.re (A ^ k).trace) / N) ^ 2 := by
      refine ⟨fun h ↦ by rw [← h, Real.sq_sqrt hV_nn], fun h ↦ ?_⟩
      rw [h, Real.sqrt_sq hdiff_nn]
    rw [heq_sqrt, heq_sq]
    have hden : N ^ 2 * (N - 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hN_pos.ne') hNm1.ne'
    have hring : (M ^ k - RCLike.re (A ^ k).trace / N) ^ 2 * (N ^ 2 * (N - 1)) =
        (N - 1) * (N * M ^ k - RCLike.re (A ^ k).trace) ^ 2 := by
      field_simp
    simp only [V]
    rw [div_eq_iff hden, hring, sub_eq_zero, eq_comm]
  have hstep3 :
      (N - 1) * (N * M ^ k - RCLike.re (A ^ k).trace) ^ 2 -
          (N * RCLike.re (A ^ (2 * k)).trace - (RCLike.re (A ^ k).trace) ^ 2) = 0 ↔
        ∑ i : Fin (Fintype.card n), d i * ∑ j ∈ Finset.univ.erase i, d j = 0 := by
    rw [traceVariance_gap_identity hA k, ← sq_sum_sub_sum_sq_eq]
    exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hN_pos.ne', fun h ↦ by rw [h, mul_zero]⟩
  rw [hstep1, hstep2, hstep3]
  refine ⟨fun hsum i hi ↦ ?_, fun hall ↦ ?_⟩
  · have hterm_zero : d i * ∑ j ∈ Finset.univ.erase i, d j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        mul_nonneg (hd_nn r) (Finset.sum_nonneg fun s _ ↦ hd_nn s)).mp hsum i (Finset.mem_univ i)
    have h0_mem : (⟨0, by omega⟩ : Fin (Fintype.card n)) ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega)), Finset.mem_univ _⟩
    have hd_mono : d i ≤ d ⟨0, by omega⟩ := by
      dsimp only [d]
      exact sub_le_sub_left (pow_le_pow_left₀ (hA.eigenvaluesInc_nonneg _)
        (hA.isHermitian.eigenvaluesInc_mono (Fin.zero_le i)) k) _
    have hd_sq_le : d i ^ 2 ≤ d i * ∑ j ∈ Finset.univ.erase i, d j := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (hd_mono.trans (Finset.single_le_sum (fun j _ ↦ hd_nn j) h0_mem)) (hd_nn i)
    have hdi0 : d i = 0 := by
      have hle0 : d i ^ 2 ≤ 0 := hd_sq_le.trans_eq hterm_zero
      exact sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
    have hpow_eq : hA.isHermitian.eigenvaluesInc i ^ k = M ^ k := by
      dsimp only [d] at hdi0; linarith
    exact (pow_left_inj₀ (hA.eigenvaluesInc_nonneg i) hM_nn (by omega)).mp hpow_eq
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      have herase : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (Fintype.card n)), d j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : 1 ≤ j.val :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1))
        simp only [d, hall j hj1]
        exact sub_self _
      rw [herase, mul_zero]
    · have hi1 : 1 ≤ i.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))
      have hdi : d i = 0 := by
        simp only [d, hall i hi1]
        exact sub_self _
      rw [hdi, zero_mul]

end TraceVarianceBound

/-! ### 6. Concrete `[Nontrivial]` `Fin 2` / `Fin 3` Witnesses -/

section Witnesses

private lemma finTwo_trace_det_eigenvalues (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    let hH := isHermitian_iff_isSymm.mpr hA
    hH.eigenvaluesInc 0 = (A.trace - Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2 ∧
      hH.eigenvaluesInc 1 = (A.trace + Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2 := by
  dsimp only
  set hH := isHermitian_iff_isSymm.mpr hA
  have h0_eq : hH.eigenvaluesInc 0 =
      hH.eigenvalues₀ ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    rw [IsHermitian.eigenvaluesInc_def]
    exact congrArg hH.eigenvalues₀ (Fin.ext (by simp [Fintype.card_fin]))
  have h1_eq : hH.eigenvaluesInc 1 = hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [IsHermitian.eigenvaluesInc_def]
    exact congrArg hH.eigenvalues₀ (Fin.ext (by simp))
  have hcard0 : (finCongr (Fintype.card_fin 2)).symm 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
  have hcard1 : (finCongr (Fintype.card_fin 2)).symm 1 =
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    Fin.ext (by change (1 : ℕ) = Fintype.card (Fin 2) - 1; rw [Fintype.card_fin])
  have hsum : hH.eigenvaluesInc 1 + hH.eigenvaluesInc 0 = A.trace := by
    rw [hH.trace_eq_sum_eigenvalues,
      ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))]
    simp only [hH.eigenvalues_apply_equivOfCardEq]
    rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two,
      hcard0, hcard1, h1_eq, h0_eq]
    simp
  have hprod : hH.eigenvaluesInc 1 * hH.eigenvaluesInc 0 = A.det := by
    rw [hH.det_eq_prod_eigenvalues,
      ← Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))]
    simp only [hH.eigenvalues_apply_equivOfCardEq]
    rw [← Equiv.prod_comp (finCongr (Fintype.card_fin 2)).symm, Fin.prod_univ_two,
      hcard0, hcard1, h1_eq, h0_eq]
    simp
  have hle : hH.eigenvaluesInc 0 ≤ hH.eigenvaluesInc 1 := hH.eigenvaluesInc_mono (Fin.zero_le 1)
  have hdisc : A.trace ^ 2 - 4 * A.det = (hH.eigenvaluesInc 1 - hH.eigenvaluesInc 0) ^ 2 := by
    rw [← hsum, ← hprod]; ring
  rw [hdisc, Real.sqrt_sq (sub_nonneg.mpr hle)]
  exact ⟨by linarith, by linarith⟩

/-- **Positive `Fin 2` attainment witness**: the rank-1 PSD matrix `![![1, -1], ![-1, 1]]` has
`λ_0 = 0 ≠ 2 = λ_1`, maximum diagonal entry `1 < 2 = λ_max`, and achieves exact equality
`traceVarianceBound A k = 2` for every `k ≥ 1`. -/
theorem hermitianExtremal_rank_one_traceVariance_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    ∃ hA : A.PosSemidef,
      hA.isHermitian.eigenvaluesInc 0 = 0 ∧
      hA.isHermitian.eigenvaluesInc 1 = 2 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i)) = 1 ∧
      (∀ k : ℕ, 1 ≤ k → traceVarianceBound A k = hA.isHermitian.eigenvaluesInc 1) ∧
      traceVarianceBound A 1 = 2 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
  have hvec : A = vecMulVec ![1, -1] (star ![1, -1]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, vecMulVec_apply]
  have hA : A.PosSemidef := hvec ▸ posSemidef_vecMulVec_self_star ![1, -1]
  have htr : A.trace = 2 := by simp [A, trace_fin_two]; norm_num
  have hdet : A.det = 0 := by simp [A, det_fin_two]
  obtain ⟨heig0, heig1⟩ := finTwo_trace_det_eigenvalues A hA.isHermitian.isSymm
  have heig0' : hA.isHermitian.eigenvaluesInc 0 = 0 := by
    rw [heig0, htr, hdet, show (2 : ℝ) ^ 2 - 4 * 0 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have heig1' : hA.isHermitian.eigenvaluesInc 1 = 2 := by
    rw [heig1, htr, hdet, show (2 : ℝ) ^ 2 - 4 * 0 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hlast :
      hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        hA.isHermitian.eigenvaluesInc 1 :=
    congrArg hA.isHermitian.eigenvaluesInc (Fin.ext (by simp [Fintype.card_fin]))
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i)) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [A]) ?_
    exact (by simp [A] : (1 : ℝ) ≤ RCLike.re (A 0 0)).trans
      (Finset.le_sup' (fun i ↦ RCLike.re (A i i)) (Finset.mem_univ 0))
  have heq : ∀ k : ℕ, 1 ≤ k → traceVarianceBound A k = hA.isHermitian.eigenvaluesInc 1 := by
    intro k hk
    rw [← hlast, hA.traceVarianceBound_eq_eigenvaluesInc_last_iff (by simp) hk]
    intro i hi
    rw [hlast]
    fin_cases i
    · dsimp at hi; omega
    · rfl
  exact ⟨hA, heig0', heig1', hsup, heq, (heq 1 le_rfl).trans heig1'⟩

/-- **Strict separation witness on `Fin 3`**: `B = diagonal ![0, 1, 2]` is positive semidefinite
with `λ_0 = 0, λ_1 = 1, λ_2 = 2`, satisfies strict inequality `traceVarianceBound B k < λ_max(B)`
for all `k ≥ 1`, and evaluates explicitly at `k = 1` to `1 + √(1 / 3) < 2`. -/
theorem hermitianExtremal_diag_strict_separation_witness_fin_three :
    let B : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 1, 2]
    ∃ hB : B.PosSemidef,
      hB.isHermitian.eigenvaluesInc 0 = 0 ∧
      hB.isHermitian.eigenvaluesInc 1 = 1 ∧
      hB.isHermitian.eigenvaluesInc 2 = 2 ∧
      (∀ k : ℕ, 1 ≤ k → traceVarianceBound B k < hB.isHermitian.eigenvaluesInc 2) ∧
      traceVarianceBound B 1 = 1 + Real.sqrt (1 / 3) ∧
      traceVarianceBound B 1 < 2 := by
  dsimp only
  set B : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(0 : ℝ), 1, 2]
  have hB : B.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hmono : Monotone (![(0 : ℝ), 1, 2]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have heig : ∀ i : Fin 3, hB.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm i) =
      (![(0 : ℝ), 1, 2]) i := fun i ↦ by
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using
      hB.isHermitian.eigenvaluesInc_diagonal hmono (Fin.cast (Fintype.card_fin 3).symm i)
  have heig0 : hB.isHermitian.eigenvaluesInc 0 = 0 := heig 0
  have heig1 : hB.isHermitian.eigenvaluesInc 1 = 1 := heig 1
  have heig2 : hB.isHermitian.eigenvaluesInc 2 = 2 := heig 2
  have hlast :
      hB.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        hB.isHermitian.eigenvaluesInc 2 :=
    congrArg hB.isHermitian.eigenvaluesInc (Fin.ext (by simp [Fintype.card_fin]))
  have hlt : ∀ k : ℕ, 1 ≤ k → traceVarianceBound B k < hB.isHermitian.eigenvaluesInc 2 := by
    intro k hk
    rw [← hlast]
    refine lt_of_le_of_ne (hB.traceVarianceBound_le_eigenvaluesInc_last (by simp) hk) fun heq ↦ ?_
    have h1 := ((hB.traceVarianceBound_eq_eigenvaluesInc_last_iff (by simp) hk).mp heq) 1 (by simp)
    rw [hlast, heig1, heig2] at h1; norm_num at h1
  have hk1 : traceVarianceBound B 1 = 1 + Real.sqrt (1 / 3) := by
    rw [traceVarianceBound_def]
    have htr1 : RCLike.re (B ^ 1).trace = 3 := by
      simp only [pow_one, trace_diagonal, RCLike.re_to_real, Fin.sum_univ_three, B]
      norm_num
    have htr2 : RCLike.re (B ^ (2 * 1)).trace = 5 := by
      simp only [mul_one, pow_two, diagonal_mul_diagonal, trace_diagonal, RCLike.re_to_real,
        Fin.sum_univ_three, B]
      norm_num
    rw [htr1, htr2]
    norm_num [Fintype.card_fin]
  have hk1_lt : traceVarianceBound B 1 < 2 := by rw [← heig2]; exact hlt 1 le_rfl
  exact ⟨hB, heig0, heig1, heig2, hlt, hk1, hk1_lt⟩

/-- **Similarity-Gershgorin sharpness witness on `Fin 2`**: for `M = ![![3, 2], ![2, 0]]`,
`λ_max(M) = 4`; uniform weights `![1, 1]` yield the strict overestimate `5`, whereas similarity
weights `![2, 1]` attain `4 = λ_max(M)`. -/
theorem hermitianExtremal_similarity_gershgorin_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 2], ![2, 0]]
    let c : Fin 2 → ℝ := ![2, 1]
    let u : Fin 2 → ℝ := ![1, 1]
    ∃ hM : M.IsHermitian,
      (∀ i, c i ≠ 0) ∧
      (∀ i, u i ≠ 0) ∧
      hM.eigenvaluesInc 1 = 4 ∧
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        RCLike.re (M i i) + ∑ j ∈ Finset.univ.erase i, (‖c j‖ / ‖c i‖) * ‖M i j‖) = 4 ∧
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        RCLike.re (M i i) + ∑ j ∈ Finset.univ.erase i, (‖u j‖ / ‖u i‖) * ‖M i j‖) = 5 ∧
      hM.eigenvaluesInc 1 <
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          RCLike.re (M i i) + ∑ j ∈ Finset.univ.erase i, (‖u j‖ / ‖u i‖) * ‖M i j‖) := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 2], ![2, 0]]
  set c : Fin 2 → ℝ := ![2, 1]
  set u : Fin 2 → ℝ := ![1, 1]
  have hMsymm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM : M.IsHermitian := isHermitian_iff_isSymm.mpr hMsymm
  have htr : M.trace = 3 := by simp [M, trace_fin_two]
  have hdet : M.det = -4 := by simp [M, det_fin_two]; norm_num
  have hmax : hM.eigenvaluesInc 1 = 4 := by
    obtain ⟨_, heig1⟩ := finTwo_trace_det_eigenvalues M hMsymm
    change hM.eigenvaluesInc 1 = _ at heig1
    rw [htr, hdet, show (3 : ℝ) ^ 2 - 4 * (-4) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      at heig1
    linarith
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [c]
  have hu : ∀ i, u i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [u]
  have hsim : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      RCLike.re (M i i) + ∑ j ∈ Finset.univ.erase i, (‖c j‖ / ‖c i‖) * ‖M i j‖) = 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [M, c, Fin.univ_succ]
    · have h0 : (4 : ℝ) ≤ RCLike.re (M 0 0) +
          ∑ j ∈ Finset.univ.erase 0, (‖c j‖ / ‖c 0‖) * ‖M 0 j‖ := by
        norm_num [M, c, Fin.univ_succ]
      exact h0.trans (Finset.le_sup' (fun i ↦ RCLike.re (M i i) +
        ∑ j ∈ Finset.univ.erase i, (‖c j‖ / ‖c i‖) * ‖M i j‖) (Finset.mem_univ 0))
  have hunif : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      RCLike.re (M i i) + ∑ j ∈ Finset.univ.erase i, (‖u j‖ / ‖u i‖) * ‖M i j‖) = 5 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [M, u, Fin.univ_succ]
    · have h0 : (5 : ℝ) ≤ RCLike.re (M 0 0) +
          ∑ j ∈ Finset.univ.erase 0, (‖u j‖ / ‖u 0‖) * ‖M 0 j‖ := by
        norm_num [M, u, Fin.univ_succ]
      exact h0.trans (Finset.le_sup' (fun i ↦ RCLike.re (M i i) +
        ∑ j ∈ Finset.univ.erase i, (‖u j‖ / ‖u i‖) * ‖M i j‖) (Finset.mem_univ 0))
  exact ⟨hM, hc, hu, hmax, hsim, hunif, by linarith⟩

end Witnesses

end Matrix
