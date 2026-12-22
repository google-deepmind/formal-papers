module

public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
public import PaperLib.LinearAlgebra.Matrix.SingularValueLimit

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Weyl's Multiplicative and Additive Eigenvalue–Singular-Value Inequalities

This module develops Weyl's multiplicative, log-majorization, additive, power, and convex
eigenvalue-vs-singular-value inequalities for square complex and real matrices, together with
extreme singular-value sandwiches and non-vacuity/sharpness witnesses on `Fin 2`.

## Main declarations

- `Matrix.norm_le_l2OpNorm_of_mulVec_eq_smul`, `Matrix.norm_le_l2OpNorm_of_isRoot_charpoly`,
  `Matrix.maxEigenModulus_le_l2OpNorm`: every eigenvalue modulus of a square matrix over `ℝ` or `ℂ`
  is bounded above by its Euclidean `ℓ²` operator norm.
- `Matrix.prod_eigenModuli_le_prod_singularValues`,
  `Matrix.prod_eigenModuli_eq_prod_singularValues`,
  `Matrix.isLogMajorizedBy_eigenModuli_singularValues`: Weyl's multiplicative inequality, full
  product equality, and the log-majorization relation
  `TauCeti.IsLogMajorizedBy (eigenModuli A) (fun j ↦ (toEuclideanLin A).singularValues j)`.
- `Matrix.sum_eigenModuli_rpow_le_sum_singularValues_rpow`,
  `Matrix.sum_eigenModuli_le_sum_singularValues`,
  `Matrix.sum_map_eigenModuli_le_sum_map_singularValues`: Weyl's power, additive, and convex
  partial-sum inequalities.
- `Matrix.eigenModuli_zero_le_singularValues_zero`,
  `Matrix.singularValues_last_le_eigenModuli_last`,
  `Matrix.singularValues_last_le_norm_of_isRoot_charpoly`,
  `Matrix.norm_le_singularValues_zero_of_isRoot_charpoly`,
  `Matrix.singularValues_last_le_norm_diag_of_isUpperTriangular`,
  `Matrix.norm_diag_le_singularValues_zero_of_isUpperTriangular`: extreme eigenvalue-modulus
  sandwiches and upper-triangular diagonal bounds.
- `Matrix.prod_realEigenModuli_le_prod_singularValues`,
  `Matrix.prod_realEigenModuli_eq_prod_singularValues`,
  `Matrix.isLogMajorizedBy_realEigenModuli_singularValues`,
  `Matrix.sum_realEigenModuli_rpow_le_sum_singularValues_rpow`,
  `Matrix.sum_realEigenModuli_le_sum_singularValues`,
  `Matrix.realEigenModuli_zero_le_singularValues_zero`,
  `Matrix.singularValues_last_le_realEigenModuli_last`,
  `Matrix.singularValues_last_le_norm_diag_of_isUpperTriangular_real`: real matrix counterparts
  via `Matrix.realEigenModuli` and `Matrix.singularValues_map_real_complex`.
- `Matrix.exists_strict_weyl_witness_fin_two`, `Matrix.exists_singular_weyl_witness_fin_two`:
  `Fin 2` upper-triangular strict-inequality and singular sharpness witnesses.

## References

* Pierre Matalon, Nicole Spillane, *Any nonincreasing convergence curves are simultaneously
  possible for GMRES and weighted GMRES, as well as for left and right preconditioned GMRES*,
  arXiv:2506.17193 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace Matrix

/-! ### Eigenvalue–Operator-Norm Bounds -/

section EigenOpNorm

/-- Any scalar `ξ` admitting a nonzero eigenvector `v` for `A : Matrix ι ι 𝕜` satisfies
`‖ξ‖ ≤ ‖toEuclideanCLM A‖`. -/
theorem norm_le_l2OpNorm_of_mulVec_eq_smul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} {ξ : 𝕜} {v : ι → 𝕜} (hv : v ≠ 0) (hAv : A *ᵥ v = ξ • v) :
    ‖ξ‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ := by
  let x : EuclideanSpace 𝕜 ι := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hAx : toEuclideanCLM (n := ι) (𝕜 := 𝕜) A x = ξ • x := by
    change WithLp.toLp 2 (A *ᵥ v) = ξ • WithLp.toLp 2 v
    rw [hAv]; rfl
  have hle : ‖ξ‖ * ‖x‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ * ‖x‖ := by
    calc ‖ξ‖ * ‖x‖
        = ‖ξ • x‖ := (norm_smul ξ x).symm
      _ = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A x‖ := by rw [hAx]
      _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ x
  exact le_of_mul_le_mul_right hle hx_pos

/-- Any root `ξ` of the characteristic polynomial of `A : Matrix ι ι 𝕜` satisfies
`‖ξ‖ ≤ ‖toEuclideanCLM A‖`. -/
theorem norm_le_l2OpNorm_of_isRoot_charpoly {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} {ξ : 𝕜} (hξ : A.charpoly.IsRoot ξ) :
    ‖ξ‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ := by
  have hev : A.charpoly.eval ξ = 0 := hξ
  rw [eval_charpoly] at hev
  have hneg : scalar ι ξ - A = -(A - ξ • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, mul_eq_zero] at hev
  have hdet : (A - ξ • 1).det = 0 :=
    hev.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = ξ • v :=
    sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)
  exact norm_le_l2OpNorm_of_mulVec_eq_smul hv_ne hAv

/-- The maximum eigenvalue modulus of `A : Matrix ι ι ℂ` is at most `‖toEuclideanCLM A‖`. -/
theorem maxEigenModulus_le_l2OpNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    maxEigenModulus A ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := by
  rw [maxEigenModulus_def]
  exact_mod_cast (Finset.sup_le fun z hz ↦ by
    rw [Multiset.mem_toFinset] at hz
    exact_mod_cast norm_le_l2OpNorm_of_isRoot_charpoly (isRoot_of_mem_roots hz) :
    A.charpoly.roots.toFinset.sup (fun z : ℂ ↦ ‖z‖₊) ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖₊)

end EigenOpNorm

/-! ### Multiplicative Weyl Inequality and Log-Majorization -/

section MultiplicativeWeyl

private lemma prod_filter_val_lt_eq_prod_castLE {n k : ℕ} (hk : k ≤ n) (v : Fin n → ℝ) :
    (∏ j : Fin n with j.val < k, v j) = ∏ i : Fin k, v (Fin.castLE hk i) := by
  have hmap := Finset.prod_map Finset.univ (Fin.castLEEmb hk) v
  simp only [Fin.castLEEmb_apply] at hmap
  rw [← hmap]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩

/-- **Weyl's multiplicative inequality**: for any `A : Matrix (Fin n) (Fin n) ℂ` and `k ≤ n`,
the product of the `k` largest eigenvalue moduli of `A` is bounded above by the product of the
`k` largest singular values of `A`. -/
theorem prod_eigenModuli_le_prod_singularValues {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (∏ j : Fin k, eigenModuli A (Fin.castLE hk j)) ≤
      ∏ j : Fin k, (toEuclideanLin A).singularValues (Fin.castLE hk j) := by
  rw [← maxEigenModulus_compoundMatrix hk A, ← l2OpNorm_compoundMatrix hk A]
  exact maxEigenModulus_le_l2OpNorm _

/-- **Full product equality**: for `A : Matrix (Fin n) (Fin n) ℂ`, the product of all `n`
eigenvalue moduli equals the product of all `n` singular values (both equal `‖A.det‖`). -/
theorem prod_eigenModuli_eq_prod_singularValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∏ j : Fin n, eigenModuli A j) = ∏ j : Fin n, (toEuclideanLin A).singularValues j := by
  rw [prod_singularValues_eq_norm_det, det_eq_prod_roots_charpoly,
    Finset.prod_eq_multiset_prod (Finset.univ : Finset (Fin n)) (eigenModuli A),
    multiset_map_eigenModuli]
  exact (({ toFun := norm, map_one' := norm_one, map_mul' := norm_mul } :
    ℂ →* ℝ).map_multiset_prod A.charpoly.roots).symm

/-- **Weyl log-majorization**: for every `A : Matrix (Fin n) (Fin n) ℂ`, the nonincreasing tuple
of eigenvalue moduli is log-majorized by the nonincreasing tuple of singular values. -/
theorem isLogMajorizedBy_eigenModuli_singularValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsLogMajorizedBy (eigenModuli A)
      (fun j : Fin n ↦ (toEuclideanLin A).singularValues j) := by
  rw [TauCeti.isLogMajorizedBy_iff]
  refine ⟨eigenModuli_antitone A,
    fun _ _ hij ↦ (toEuclideanLin A).singularValues_antitone hij,
    eigenModuli_nonneg A, fun j ↦ (toEuclideanLin A).singularValues_nonneg j, fun k ↦ ?_⟩
  by_cases hk : k ≤ n
  · rw [prod_filter_val_lt_eq_prod_castLE hk, prod_filter_val_lt_eq_prod_castLE hk]
    exact prod_eigenModuli_le_prod_singularValues hk A
  · push Not at hk
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.val < k) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.isLt.trans hk
    rw [hfilt, prod_eigenModuli_eq_prod_singularValues]

end MultiplicativeWeyl

/-! ### Additive, Power, and Convex Weyl Inequalities -/

section AdditiveWeyl

/-- **Weyl's power inequality**: for `0 < r` and `k ≤ n`, the sum of the `r`-th powers of the
`k` largest eigenvalue moduli of `A : Matrix (Fin n) (Fin n) ℂ` is at most the sum of the
`r`-th powers of its `k` largest singular values. -/
theorem sum_eigenModuli_rpow_le_sum_singularValues_rpow {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) {r : ℝ} (hr : 0 < r) :
    (∑ j : Fin k, (eigenModuli A (Fin.castLE hk j)) ^ r) ≤
      ∑ j : Fin k, ((toEuclideanLin A).singularValues (Fin.castLE hk j)) ^ r := by
  have h := (isLogMajorizedBy_eigenModuli_singularValues A).prefixSum_rpow_le hr k
  rwa [TauCeti.prefixSum_eq_sum_castLE hk, TauCeti.prefixSum_eq_sum_castLE hk] at h

/-- **Weyl's additive inequality**: for `k ≤ n`, the sum of the `k` largest eigenvalue moduli of
`A : Matrix (Fin n) (Fin n) ℂ` is at most the sum of its `k` largest singular values. -/
theorem sum_eigenModuli_le_sum_singularValues {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ j : Fin k, eigenModuli A (Fin.castLE hk j)) ≤
      ∑ j : Fin k, (toEuclideanLin A).singularValues (Fin.castLE hk j) := by
  simpa only [Real.rpow_one] using sum_eigenModuli_rpow_le_sum_singularValues_rpow hk A one_pos

/-- **Weyl's convex majorization inequality**: for any `k ≤ n` and any function `ψ : ℝ → ℝ`
monotone on `[0, ∞)` such that `t ↦ ψ (Real.exp t)` is convex on `ℝ`,
`∑ j : Fin k, ψ (eigenModuli A j) ≤ ∑ j : Fin k, ψ (σ_j(A))`. -/
theorem sum_map_eigenModuli_le_sum_map_singularValues {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) {ψ : ℝ → ℝ} (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_conv : ConvexOn ℝ Set.univ (fun t ↦ ψ (Real.exp t))) :
    (∑ j : Fin k, ψ (eigenModuli A (Fin.castLE hk j))) ≤
      ∑ j : Fin k, ψ ((toEuclideanLin A).singularValues (Fin.castLE hk j)) :=
  ((isLogMajorizedBy_eigenModuli_singularValues A).take hk).sum_map_le hψ_mono hψ_conv

end AdditiveWeyl

/-! ### Extreme Eigenvalue-Modulus Sandwich and Upper-Triangular Diagonal Bounds -/

section Sandwich

/-- For `0 < n`, the largest eigenvalue modulus of `A : Matrix (Fin n) (Fin n) ℂ` is at most its
largest singular value. -/
theorem eigenModuli_zero_le_singularValues_zero {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    eigenModuli A ⟨0, hn⟩ ≤ (toEuclideanLin A).singularValues 0 := by
  rw [← maxEigenModulus_eq_eigenModuli_zero hn, singularValues_zero_eq_l2OpNorm]
  exact maxEigenModulus_le_l2OpNorm A

/-- For `0 < n`, the smallest singular value of `A : Matrix (Fin n) (Fin n) ℂ` is at most its
smallest eigenvalue modulus. -/
theorem singularValues_last_le_eigenModuli_last {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (toEuclideanLin A).singularValues (n - 1) ≤
      eigenModuli A ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rcases n with _ | m
  · exact absurd hn (lt_irrefl 0)
  simp only [Nat.add_sub_cancel]
  set σ : ℕ → ℝ := fun j ↦ (toEuclideanLin A).singularValues j
  rcases eq_or_lt_of_le ((toEuclideanLin A).singularValues_nonneg m) with hzero | hpos
  · rw [← hzero]; exact eigenModuli_nonneg A ⟨m, Nat.lt_succ_self m⟩
  · have hσ_pos : ∀ j : Fin (m + 1), 0 < σ j := fun j ↦
      hpos.trans_le ((toEuclideanLin A).singularValues_antitone (Nat.le_of_lt_succ j.isLt))
    have hprod_σ_pos : 0 < ∏ j : Fin m, σ (Fin.castLE (Nat.le_succ m) j) :=
      Finset.prod_pos fun j _ ↦ hσ_pos _
    have hprod_eq : (∏ j : Fin (m + 1), eigenModuli A j) = ∏ j : Fin (m + 1), σ j :=
      prod_eigenModuli_eq_prod_singularValues A
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc] at hprod_eq
    have hcast_eig : ∀ j : Fin m, eigenModuli A j.castSucc =
        eigenModuli A (Fin.castLE (Nat.le_succ m) j) := fun _ ↦ rfl
    have hcast_σ : ∀ j : Fin m, σ j.castSucc = σ (Fin.castLE (Nat.le_succ m) j) := fun _ ↦ rfl
    simp_rw [hcast_eig, hcast_σ] at hprod_eq
    have hlast_eig : eigenModuli A (Fin.last m) = eigenModuli A ⟨m, Nat.lt_succ_self m⟩ := rfl
    have hlast_σ : (σ (Fin.last m) : ℝ) = σ m := rfl
    rw [hlast_eig, hlast_σ] at hprod_eq
    have hprod_eig_pos : 0 < ∏ j : Fin m, eigenModuli A (Fin.castLE (Nat.le_succ m) j) := by
      have htot_pos : 0 < (∏ j : Fin m, eigenModuli A (Fin.castLE (Nat.le_succ m) j)) *
          eigenModuli A ⟨m, Nat.lt_succ_self m⟩ := by
        rw [hprod_eq]; exact mul_pos hprod_σ_pos hpos
      exact pos_of_mul_pos_left htot_pos (eigenModuli_nonneg A _)
    have hpref := prod_eigenModuli_le_prod_singularValues (Nat.le_succ m) A
    have hmul : (∏ j : Fin m, eigenModuli A (Fin.castLE (Nat.le_succ m) j)) * σ m ≤
        (∏ j : Fin m, eigenModuli A (Fin.castLE (Nat.le_succ m) j)) *
          eigenModuli A ⟨m, Nat.lt_succ_self m⟩ := by
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_right hpref hpos.le
    exact le_of_mul_le_mul_left hmul hprod_eig_pos

private lemma exists_eigenModuli_eq_norm_of_isRoot_charpoly {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {ξ : ℂ} (hξ : A.charpoly.IsRoot ξ) :
    ∃ j : Fin n, eigenModuli A j = ‖ξ‖ := by
  have hmem : ξ ∈ A.charpoly.roots := (mem_roots (charpoly_monic A).ne_zero).mpr hξ
  have hnorm : ‖ξ‖ ∈ Finset.univ.val.map (eigenModuli A) := by
    rw [multiset_map_eigenModuli]; exact Multiset.mem_map_of_mem _ hmem
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hnorm
  exact ⟨j, hj⟩

/-- For `0 < n`, every characteristic root `ξ` of `A : Matrix (Fin n) (Fin n) ℂ` satisfies
`(toEuclideanLin A).singularValues (n - 1) ≤ ‖ξ‖`. -/
theorem singularValues_last_le_norm_of_isRoot_charpoly {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} {ξ : ℂ} (hξ : A.charpoly.IsRoot ξ) :
    (toEuclideanLin A).singularValues (n - 1) ≤ ‖ξ‖ := by
  obtain ⟨j, hj⟩ := exists_eigenModuli_eq_norm_of_isRoot_charpoly hξ
  refine (singularValues_last_le_eigenModuli_last hn A).trans ?_
  rw [← hj]
  exact eigenModuli_antitone A (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))

/-- Every characteristic root `ξ` of `A : Matrix (Fin n) (Fin n) ℂ` satisfies
`‖ξ‖ ≤ (toEuclideanLin A).singularValues 0`. -/
theorem norm_le_singularValues_zero_of_isRoot_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {ξ : ℂ} (hξ : A.charpoly.IsRoot ξ) :
    ‖ξ‖ ≤ (toEuclideanLin A).singularValues 0 := by
  rw [singularValues_zero_eq_l2OpNorm]
  exact norm_le_l2OpNorm_of_isRoot_charpoly hξ

/-- For an upper-triangular complex matrix `T`, its smallest singular value is at most the modulus
of every diagonal entry `T i i`. -/
theorem singularValues_last_le_norm_diag_of_isUpperTriangular {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) (i : Fin n) :
    (toEuclideanLin T).singularValues (n - 1) ≤ ‖T i i‖ := by
  have hroot : T.charpoly.IsRoot (T i i) := by
    rw [IsRoot.def, charpoly_of_isUpperTriangular T hT, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  exact singularValues_last_le_norm_of_isRoot_charpoly (Nat.zero_lt_of_lt i.isLt) hroot

/-- For an upper-triangular matrix `T` over `ℝ` or `ℂ`, the modulus of every diagonal entry `T i i`
is at most its largest singular value. -/
theorem norm_diag_le_singularValues_zero_of_isUpperTriangular {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [LinearOrder ι] {T : Matrix ι ι 𝕜} (hT : T.IsUpperTriangular) (i : ι) :
    ‖T i i‖ ≤ (toEuclideanLin T).singularValues 0 := by
  have hroot : T.charpoly.IsRoot (T i i) := by
    rw [IsRoot.def, charpoly_of_isUpperTriangular T hT, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [singularValues_zero_eq_l2OpNorm]
  exact norm_le_l2OpNorm_of_isRoot_charpoly hroot

end Sandwich

/-! ### Real Matrix Counterparts via `realEigenModuli` -/

section RealWeyl

private lemma isUpperTriangular_map_ofReal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperTriangular) : (T.map Complex.ofReal).IsUpperTriangular :=
  fun _ _ hij ↦ by simp [hT hij]

/-- **Real Weyl multiplicative inequality**: for `A : Matrix (Fin n) (Fin n) ℝ` and `k ≤ n`,
`∏ j < k, realEigenModuli A j ≤ ∏ j < k, (toEuclideanLin A).singularValues j`. -/
theorem prod_realEigenModuli_le_prod_singularValues {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∏ j : Fin k, realEigenModuli A (Fin.castLE hk j)) ≤
      ∏ j : Fin k, (toEuclideanLin A).singularValues (Fin.castLE hk j) := by
  rw [realEigenModuli_def]
  simpa only [singularValues_map_real_complex] using
    prod_eigenModuli_le_prod_singularValues hk (A.map Complex.ofReal)

/-- **Real full product equality**: for `A : Matrix (Fin n) (Fin n) ℝ`, the product of all
`realEigenModuli` equals the product of all singular values. -/
theorem prod_realEigenModuli_eq_prod_singularValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∏ j : Fin n, realEigenModuli A j) = ∏ j : Fin n, (toEuclideanLin A).singularValues j := by
  rw [realEigenModuli_def]
  simpa only [singularValues_map_real_complex] using
    prod_eigenModuli_eq_prod_singularValues (A.map Complex.ofReal)

/-- **Real Weyl log-majorization**: for every `A : Matrix (Fin n) (Fin n) ℝ`,
`realEigenModuli A` is log-majorized by the singular values of `A`. -/
theorem isLogMajorizedBy_realEigenModuli_singularValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.IsLogMajorizedBy (realEigenModuli A)
      (fun j : Fin n ↦ (toEuclideanLin A).singularValues j) := by
  rw [realEigenModuli_def]
  simpa only [singularValues_map_real_complex] using
    isLogMajorizedBy_eigenModuli_singularValues (A.map Complex.ofReal)

/-- **Real Weyl power inequality**: for `0 < r` and `k ≤ n`,
`∑ j < k, (realEigenModuli A j) ^ r ≤ ∑ j < k, (σ_j(A)) ^ r`. -/
theorem sum_realEigenModuli_rpow_le_sum_singularValues_rpow {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {r : ℝ} (hr : 0 < r) :
    (∑ j : Fin k, (realEigenModuli A (Fin.castLE hk j)) ^ r) ≤
      ∑ j : Fin k, ((toEuclideanLin A).singularValues (Fin.castLE hk j)) ^ r := by
  rw [realEigenModuli_def]
  simpa only [singularValues_map_real_complex] using
    sum_eigenModuli_rpow_le_sum_singularValues_rpow hk (A.map Complex.ofReal) hr

/-- **Real Weyl additive inequality**: for `k ≤ n`,
`∑ j < k, realEigenModuli A j ≤ ∑ j < k, σ_j(A)`. -/
theorem sum_realEigenModuli_le_sum_singularValues {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ j : Fin k, realEigenModuli A (Fin.castLE hk j)) ≤
      ∑ j : Fin k, (toEuclideanLin A).singularValues (Fin.castLE hk j) := by
  simpa only [Real.rpow_one] using
    sum_realEigenModuli_rpow_le_sum_singularValues_rpow hk A one_pos

/-- For `0 < n`, `realEigenModuli A ⟨0, hn⟩ ≤ (toEuclideanLin A).singularValues 0`. -/
theorem realEigenModuli_zero_le_singularValues_zero {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    realEigenModuli A ⟨0, hn⟩ ≤ (toEuclideanLin A).singularValues 0 := by
  rw [realEigenModuli_def, ← singularValues_map_real_complex]
  exact eigenModuli_zero_le_singularValues_zero hn (A.map Complex.ofReal)

/-- For `0 < n`, `(toEuclideanLin A).singularValues (n - 1) ≤ realEigenModuli A ⟨n - 1, _⟩`. -/
theorem singularValues_last_le_realEigenModuli_last {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (toEuclideanLin A).singularValues (n - 1) ≤
      realEigenModuli A ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [realEigenModuli_def, ← singularValues_map_real_complex]
  exact singularValues_last_le_eigenModuli_last hn (A.map Complex.ofReal)

/-- For an upper-triangular real matrix `T`, its smallest singular value is at most `|T i i|`. -/
theorem singularValues_last_le_norm_diag_of_isUpperTriangular_real {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperTriangular) (i : Fin n) :
    (toEuclideanLin T).singularValues (n - 1) ≤ ‖T i i‖ := by
  have h := singularValues_last_le_norm_diag_of_isUpperTriangular
    (isUpperTriangular_map_ofReal hT) i
  rw [singularValues_map_real_complex] at h
  simpa using h

end RealWeyl

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity and strict-inequality witness on `Fin 2`: the upper-triangular shear matrix
`![![1, 1], ![0, 1]]` has both eigenvalues equal to `1` (`eigenModuli = ![1, 1]` and
`‖A i i‖ = 1`), yet strict singular-value sandwich `σ₁(A) < 1 < σ₀(A)` and strict additive Weyl
inequality `∑ j, eigenModuli A j < ∑ j, σ_j(A)`. -/
theorem exists_strict_weyl_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.IsUpperTriangular ∧
      eigenModuli A = ![1, 1] ∧
      (∀ i : Fin 2, ‖A i i‖ = 1) ∧
      (toEuclideanLin A).singularValues 1 < 1 ∧
      1 < (toEuclideanLin A).singularValues 0 ∧
      (∑ j : Fin 2, eigenModuli A j) < ∑ j : Fin 2, (toEuclideanLin A).singularValues j := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
  have hT : A.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have heig : eigenModuli A = ![1, 1] := by
    refine eigenModuli_eq_of_antitone_of_map_eq A ![1, 1]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) ?_
    rw [charpoly_of_isUpperTriangular A hT]
    have hprod : (∏ i : Fin 2, (X - C (A i i))) =
        (({(1 : ℂ), 1} : Multiset ℂ).map fun a ↦ X - C a).prod := by
      simp [A, Fin.prod_univ_two]
    rw [hprod, roots_multiset_prod_X_sub_C]
    have huniv : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0 := by
      decide
    rw [huniv]
    change Multiset.map (![(1 : ℝ), 1]) ((0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0) =
      Multiset.map (fun z : ℂ ↦ ‖z‖) ((1 : ℂ) ::ₘ (1 : ℂ) ::ₘ 0)
    simp
  have hdiag : ∀ i : Fin 2, ‖A i i‖ = 1 := fun i ↦ by fin_cases i <;> simp [A]
  have hdet : A.det = 1 := by simp [A, det_fin_two]
  have hprod_sv :
      (toEuclideanLin A).singularValues 0 * (toEuclideanLin A).singularValues 1 = 1 := by
    have hp := prod_singularValues_eq_norm_det A
    rw [Fin.prod_univ_two, hdet, norm_one] at hp
    exact hp
  have hsv0_gt : 1 < (toEuclideanLin A).singularValues 0 := by
    rw [singularValues_zero_eq_l2OpNorm]
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hx_sq : ‖x‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; norm_num [x]
    have hAx_sq : ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x‖ ^ 2 = 5 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have h0 : (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x).ofLp 0 = 2 := by
        simp [A, x]; norm_num
      have h1 : (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x).ofLp 1 = 1 := by
        simp [A, x]
      rw [Fin.sum_univ_two, h0, h1]; norm_num
    have hle := ContinuousLinearMap.le_opNorm (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) x
    have hsq : 5 ≤ ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ ^ 2 * 2 := by
      have hle2 : ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x‖ ^ 2 ≤
          (‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ * ‖x‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x)]) hle
      rw [mul_pow, hx_sq, hAx_sq] at hle2
      exact hle2
    nlinarith [norm_nonneg (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A)]
  have hsv1_lt : (toEuclideanLin A).singularValues 1 < 1 := by
    have hnonneg : 0 ≤ (toEuclideanLin A).singularValues 1 :=
      (toEuclideanLin A).singularValues_nonneg 1
    nlinarith
  have hsum :
      (∑ j : Fin 2, eigenModuli A j) < ∑ j : Fin 2, (toEuclideanLin A).singularValues j := by
    rw [heig, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
    have hpos1 : 0 < (toEuclideanLin A).singularValues 1 := by
      by_contra hle
      have hz : (toEuclideanLin A).singularValues 1 = 0 :=
        le_antisymm (not_lt.mp hle) ((toEuclideanLin A).singularValues_nonneg 1)
      rw [hz, mul_zero] at hprod_sv
      exact zero_ne_one hprod_sv
    have hdiff : 0 < ((toEuclideanLin A).singularValues 0 - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hsv0_gt.ne')
    nlinarith
  exact ⟨A, hT, heig, hdiag, hsv1_lt, hsv0_gt, hsum⟩

/-- Singular matrix witness on `Fin 2`: the nilpotent matrix `![![0, 1], ![0, 0]]` has all
eigenvalue moduli equal to `0` (`eigenModuli = ![0, 0]`), yet `σ₀(A) = 1 > 0` (and `σ₁(A) = 0`). -/
theorem exists_singular_weyl_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.IsUpperTriangular ∧
      eigenModuli A = ![0, 0] ∧
      (toEuclideanLin A).singularValues 0 = 1 ∧
      (toEuclideanLin A).singularValues 1 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  have hT : A.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have heig : eigenModuli A = ![0, 0] := by
    refine eigenModuli_eq_of_antitone_of_map_eq A ![0, 0]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) ?_
    rw [charpoly_of_isUpperTriangular A hT]
    have hprod : (∏ i : Fin 2, (X - C (A i i))) =
        (({(0 : ℂ), 0} : Multiset ℂ).map fun a ↦ X - C a).prod := by
      simp [A, Fin.prod_univ_two]
    rw [hprod, roots_multiset_prod_X_sub_C]
    have huniv : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0 := by
      decide
    rw [huniv]
    change Multiset.map (![(0 : ℝ), 0]) ((0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0) =
      Multiset.map (fun z : ℂ ↦ ‖z‖) ((0 : ℂ) ::ₘ (0 : ℂ) ::ₘ 0)
    simp
  have hsv0 : (toEuclideanLin A).singularValues 0 = 1 := by
    rw [singularValues_zero_eq_l2OpNorm]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x).ofLp 0 = x.ofLp 1 := by
        simp [ofLp_toEuclideanCLM, A, mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x).ofLp 1 = 0 := by
        simp [ofLp_toEuclideanCLM, A, mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1, norm_zero, zero_pow two_ne_zero, add_zero]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have he1_sq : ‖e1‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [e1]
      have he1_norm : ‖e1‖ = 1 := by nlinarith [norm_nonneg e1]
      have hAe1_sq : ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e1‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have h0 : (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e1).ofLp 0 = 1 := by
          simp [A, e1]
        have h1 : (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e1).ofLp 1 = 0 := by
          simp [A, e1]
        rw [h0, h1]; norm_num
      have hAe1_norm : ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e1‖ = 1 := by
        nlinarith [norm_nonneg (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e1)]
      have hle := ContinuousLinearMap.le_opNorm (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) e1
      rwa [he1_norm, mul_one, hAe1_norm] at hle
  have hsv1 : (toEuclideanLin A).singularValues 1 = 0 := by
    have hp := prod_singularValues_eq_norm_det A
    rw [Fin.prod_univ_two, show A.det = 0 by simp [A, det_fin_two], norm_zero,
      Fin.val_zero, Fin.val_one, hsv0, one_mul] at hp
    exact hp
  exact ⟨A, hT, heig, hsv0, hsv1⟩

end Witnesses

end Matrix
