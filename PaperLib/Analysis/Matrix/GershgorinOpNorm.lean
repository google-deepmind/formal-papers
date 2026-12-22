module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Gershgorin Operator-Norm Bounds and Perturbed-Identity Conditioning for Hermitian Matrices

For finite Hermitian matrices `A : Matrix n n 𝕜` over an `RCLike` scalar field (`ℝ` or `ℂ`), this
module establishes entrywise Gershgorin upper bounds on the Euclidean `ℓ₂` operator norm,
invertibility and inverse-norm estimates for Hermitian perturbations of the identity, and upper
bounds on the Euclidean spectral condition number:

1. **Hermitian Gershgorin `ℓ₂` operator-norm bounds**: via the Rayleigh-quotient quadratic bound
   and polarization for the self-adjoint operator `Matrix.toEuclideanCLM A`, any Hermitian matrix
   whose absolute row sums `‖A i i‖ + A.offDiagRowSum i` are bounded by `C ≥ 0` satisfies
   `‖A‖ ≤ C` (`Matrix.IsHermitian.l2_opNorm_le_sup_rowAbsSum`), and on `[Nonempty n]` satisfies
   `‖A‖ ≤ max_i (‖A i i‖ + A.offDiagRowSum i)` (`Matrix.IsHermitian.l2_opNorm_le_max_rowAbsSum`).
2. **Invertibility, inverse norm, and condition number of Hermitian perturbations of `1`**: when
   `A - 1` is Hermitian with absolute row sums bounded by `r ∈ [0, 1)`, `A` is a unit with
   `‖A⁻¹‖ ≤ (1 - r)⁻¹` (`Matrix.IsHermitian.isUnit_and_l2_opNorm_inv_le_of_sub_one_opNorm_lt_one`)
   and `A.l2CondNumber ≤ (1 + r) / (1 - r)`
   (`Matrix.IsHermitian.l2CondNumber_le_of_sub_one_opNorm_lt_one`).
3. **Concrete `2 × 2` witness**: `Matrix.hermitian_l2_opNorm_gershgorin_fin_two_witness` verifies
   these bounds on `Matrix.of ![![1, 1 / 4], ![1 / 4, 1]]` over `[RCLike 𝕜]`.

## Main declarations

- `Matrix.IsHermitian.l2_opNorm_le_sup_rowAbsSum`: uniform absolute-row-sum upper bound `‖A‖ ≤ C`
  for Hermitian matrices over `[RCLike 𝕜]`.
- `Matrix.IsHermitian.l2_opNorm_le_max_rowAbsSum`: maximum absolute-row-sum bound on
  `[Nonempty n]`.
- `Matrix.IsHermitian.isUnit_and_l2_opNorm_inv_le_of_sub_one_opNorm_lt_one`: invertibility and
  inverse-norm bound `‖A⁻¹‖ ≤ (1 - r)⁻¹` when `A - 1` is Hermitian with row sums at most `r < 1`.
- `Matrix.IsHermitian.l2CondNumber_le_of_sub_one_opNorm_lt_one`: condition-number upper bound
  `A.l2CondNumber ≤ (1 + r) / (1 - r)` under the same hypotheses.
- `Matrix.hermitian_l2_opNorm_gershgorin_fin_two_witness`: concrete `Fin 2` non-vacuity witness
  over `[RCLike 𝕜]`.

## References

* Hai Le, Alexei Novikov, *Thresholding Greedy Pursuit for Sparse Recovery Problems*,
  arXiv:2103.11893 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix.Norms.L2Operator InnerProductSpace

section HermitianGershgorin

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanCLM_eq_sum (A : Matrix n n 𝕜) (u v : EuclideanSpace 𝕜 n) :
    ⟪u, toEuclideanCLM (n := n) (𝕜 := 𝕜) A v⟫_𝕜 =
      ∑ i : n, ∑ j : n, starRingEnd 𝕜 (u.ofLp i) * (A i j * v.ofLp j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ofLp_toEuclideanCLM, mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_toEuclideanCLM_symm {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (u v : EuclideanSpace 𝕜 n) :
    ⟪toEuclideanCLM (n := n) (𝕜 := 𝕜) A u, v⟫_𝕜 =
      ⟪u, toEuclideanCLM (n := n) (𝕜 := 𝕜) A v⟫_𝕜 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ofLp_toEuclideanCLM, mulVec, dotProduct,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : starRingEnd 𝕜 (A i j) = A j i := hA.apply j i
  rw [hij]
  ring

private lemma norm_inner_toEuclideanCLM_self_le {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {C : ℝ} (hrow : ∀ i : n, ‖A i i‖ + A.offDiagRowSum i ≤ C) (x : EuclideanSpace 𝕜 n) :
    ‖⟪x, toEuclideanCLM (n := n) (𝕜 := 𝕜) A x⟫_𝕜‖ ≤ C * ‖x‖ ^ 2 := by
  have htri : ‖⟪x, toEuclideanCLM (n := n) (𝕜 := 𝕜) A x⟫_𝕜‖ ≤
      ∑ i : n, ∑ j : n, ‖A i j‖ * ‖x.ofLp i‖ * ‖x.ofLp j‖ := by
    rw [inner_toEuclideanCLM_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact le_of_eq (by ring)
  have hamgm : (∑ i : n, ∑ j : n, ‖A i j‖ * ‖x.ofLp i‖ * ‖x.ofLp j‖) ≤
      (1 / 2 : ℝ) * ∑ i : n, ∑ j : n, ‖A i j‖ * (‖x.ofLp i‖ ^ 2 + ‖x.ofLp j‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (‖x.ofLp i‖ - ‖x.ofLp j‖), norm_nonneg (A i j)]
  have hswap : (∑ i : n, ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ ^ 2) =
      ∑ i : n, ∑ j : n, ‖A i j‖ * ‖x.ofLp i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hA.apply i j, norm_star]
  have hdiag_split : ∀ i : n, (∑ j : n, ‖A i j‖) = ‖A i i‖ + A.offDiagRowSum i := fun i ↦ by
    rw [offDiagRowSum_def, Finset.add_sum_erase Finset.univ (fun j ↦ ‖A i j‖) (Finset.mem_univ i)]
  have hcollapse : (1 / 2 : ℝ) * ∑ i : n, ∑ j : n, ‖A i j‖ * (‖x.ofLp i‖ ^ 2 + ‖x.ofLp j‖ ^ 2) =
      ∑ i : n, (‖A i i‖ + A.offDiagRowSum i) * ‖x.ofLp i‖ ^ 2 := by
    have hsplit : (∑ i : n, ∑ j : n, ‖A i j‖ * (‖x.ofLp i‖ ^ 2 + ‖x.ofLp j‖ ^ 2)) =
        (∑ i : n, ∑ j : n, ‖A i j‖ * ‖x.ofLp i‖ ^ 2) +
          ∑ i : n, ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hswap, ← two_mul]
    have hhalf : (1 / 2 : ℝ) * (2 * ∑ i : n, ∑ j : n, ‖A i j‖ * ‖x.ofLp i‖ ^ 2) =
        ∑ i : n, ∑ j : n, ‖A i j‖ * ‖x.ofLp i‖ ^ 2 := by ring
    rw [hhalf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hdiag_split i]
  have hbound : (∑ i : n, (‖A i i‖ + A.offDiagRowSum i) * ‖x.ofLp i‖ ^ 2) ≤ C * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  exact htri.trans (hamgm.trans (hcollapse ▸ hbound))

private lemma two_mul_re_inner_toEuclideanCLM_le {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {C : ℝ} (hrow : ∀ i : n, ‖A i i‖ + A.offDiagRowSum i ≤ C) (x y : EuclideanSpace 𝕜 n) :
    2 * RCLike.re ⟪y, toEuclideanCLM (n := n) (𝕜 := 𝕜) A x⟫_𝕜 ≤ C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  set T := toEuclideanCLM (n := n) (𝕜 := 𝕜) A
  have hpol : 4 * RCLike.re ⟪y, T x⟫_𝕜 =
      RCLike.re ⟪x + y, T (x + y)⟫_𝕜 - RCLike.re ⟪x - y, T (x - y)⟫_𝕜 := by
    have hadd : ⟪x + y, T (x + y)⟫_𝕜 =
        ⟪x, T x⟫_𝕜 + ⟪x, T y⟫_𝕜 + ⟪y, T x⟫_𝕜 + ⟪y, T y⟫_𝕜 := by
      simp only [map_add, inner_add_left, inner_add_right]
      ring
    have hsub : ⟪x - y, T (x - y)⟫_𝕜 =
        ⟪x, T x⟫_𝕜 - ⟪x, T y⟫_𝕜 - ⟪y, T x⟫_𝕜 + ⟪y, T y⟫_𝕜 := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    have hconj : RCLike.re ⟪x, T y⟫_𝕜 = RCLike.re ⟪y, T x⟫_𝕜 := by
      rw [← inner_toEuclideanCLM_symm hA x y, ← inner_conj_symm, RCLike.conj_re]
    rw [hadd, hsub]
    simp only [map_add, map_sub, hconj]
    ring
  have hre_plus : RCLike.re ⟪x + y, T (x + y)⟫_𝕜 ≤ C * ‖x + y‖ ^ 2 :=
    (RCLike.re_le_norm _).trans (norm_inner_toEuclideanCLM_self_le hA hrow (x + y))
  have hre_minus : -RCLike.re ⟪x - y, T (x - y)⟫_𝕜 ≤ C * ‖x - y‖ ^ 2 := by
    have hneg : -RCLike.re ⟪x - y, T (x - y)⟫_𝕜 ≤ ‖⟪x - y, T (x - y)⟫_𝕜‖ := by
      rw [← map_neg, ← norm_neg]
      exact RCLike.re_le_norm _
    exact hneg.trans (norm_inner_toEuclideanCLM_self_le hA hrow (x - y))
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hp := parallelogram_law_with_norm ℝ x y
    linarith [sq ‖x + y‖, sq ‖x - y‖, sq ‖x‖, sq ‖y‖]
  have hsum : C * ‖x + y‖ ^ 2 + C * ‖x - y‖ ^ 2 = 2 * C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [← mul_add, hpar]
    ring
  linarith

private lemma l2_opNorm_one_le_local : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro _
  simp

/-- **Hermitian Gershgorin `ℓ₂` operator-norm bound**: if `A : Matrix n n 𝕜` over `[RCLike 𝕜]` is
Hermitian and `‖A i i‖ + A.offDiagRowSum i ≤ C` for every `i : n` with `0 ≤ C`, then `‖A‖ ≤ C`. -/
theorem IsHermitian.l2_opNorm_le_sup_rowAbsSum {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (hrow : ∀ i : n, ‖A i i‖ + A.offDiagRowSum i ≤ C) :
    ‖A‖ ≤ C := by
  rw [← l2_opNorm_toEuclideanCLM (n := n) (𝕜 := 𝕜) A]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  set T := toEuclideanCLM (n := n) (𝕜 := 𝕜) A
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    exact mul_nonneg hC (norm_nonneg x)
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, mul_zero]
  set a : ℝ := ‖T x‖
  set b : ℝ := ‖x‖
  have ha : 0 < a := norm_pos_iff.mpr hTx
  have hb : 0 < b := norm_pos_iff.mpr hx
  have hpol := two_mul_re_inner_toEuclideanCLM_le hA hrow ((a : 𝕜) • x) ((b : 𝕜) • T x)
  have hlhs : RCLike.re ⟪(b : 𝕜) • T x, T ((a : 𝕜) • x)⟫_𝕜 = b * a * a ^ 2 := by
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K]
    simp only [a, ← RCLike.ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    ring
  have hrhs : ‖(a : 𝕜) • x‖ ^ 2 + ‖(b : 𝕜) • T x‖ ^ 2 = 2 * b ^ 2 * a ^ 2 := by
    rw [norm_smul, norm_smul, RCLike.norm_of_nonneg ha.le, RCLike.norm_of_nonneg hb.le]
    simp only [a, b]
    ring
  rw [hlhs, hrhs] at hpol
  have hpos_fac : 0 < 2 * b * a ^ 2 := by positivity
  have hmul : (2 * b * a ^ 2) * a ≤ (2 * b * a ^ 2) * (C * b) := by linarith
  exact le_of_mul_le_mul_left hmul hpos_fac

/-- **Maximum-row-sum Hermitian Gershgorin `ℓ₂` operator-norm bound**: on `[Nonempty n]`, any
Hermitian matrix `A : Matrix n n 𝕜` over `[RCLike 𝕜]` satisfies
`‖A‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖A i i‖ + A.offDiagRowSum i)`. -/
theorem IsHermitian.l2_opNorm_le_max_rowAbsSum [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    ‖A‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖A i i‖ + A.offDiagRowSum i) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine hA.l2_opNorm_le_sup_rowAbsSum ?_ fun i ↦
    Finset.le_sup' (fun k ↦ ‖A k k‖ + A.offDiagRowSum k) (Finset.mem_univ i)
  exact (add_nonneg (norm_nonneg _) (A.offDiagRowSum_nonneg i₀)).trans
    (Finset.le_sup' (fun k ↦ ‖A k k‖ + A.offDiagRowSum k) (Finset.mem_univ i₀))

/-- **Invertibility and inverse `ℓ₂` norm bound for Hermitian perturbations of `1`**: if `A - 1` is
Hermitian and `‖(A - 1) i i‖ + (A - 1).offDiagRowSum i ≤ r` for all `i : n` with `0 ≤ r < 1`, then
`IsUnit A ∧ ‖A⁻¹‖ ≤ (1 - r)⁻¹`. -/
theorem IsHermitian.isUnit_and_l2_opNorm_inv_le_of_sub_one_opNorm_lt_one {A : Matrix n n 𝕜}
    (hH : (A - 1).IsHermitian) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrow : ∀ i : n, ‖(A - 1) i i‖ + (A - 1).offDiagRowSum i ≤ r) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ (1 - r)⁻¹ := by
  have hE : ‖A - 1‖ ≤ r := hH.l2_opNorm_le_sup_rowAbsSum hr0 hrow
  have hone : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := l2_opNorm_one_le_local
  have hprod_le : ‖(1 : Matrix n n 𝕜)‖ * ‖A - 1‖ ≤ r :=
    (mul_le_mul hone hE (norm_nonneg _) zero_le_one).trans_eq (one_mul r)
  have hprod_inv : ‖(1 : Matrix n n 𝕜)⁻¹‖ * ‖A - 1‖ < 1 := by
    rw [inv_one]
    exact hprod_le.trans_lt hr1
  obtain ⟨hunit, hinv_le⟩ :=
    isUnit_add_and_l2_opNorm_inv_le (isUnit_one : IsUnit (1 : Matrix n n 𝕜)) hprod_inv
  rw [add_sub_cancel] at hunit hinv_le
  refine ⟨hunit, hinv_le.trans ?_⟩
  rw [inv_one, ← one_div]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hden_le : 1 - r ≤ 1 - ‖(1 : Matrix n n 𝕜)‖ * ‖A - 1‖ := by linarith
  calc
    ‖(1 : Matrix n n 𝕜)‖ / (1 - ‖(1 : Matrix n n 𝕜)‖ * ‖A - 1‖)
        ≤ 1 / (1 - ‖(1 : Matrix n n 𝕜)‖ * ‖A - 1‖) :=
      div_le_div_of_nonneg_right hone (h1r_pos.trans_le hden_le).le
    _ ≤ 1 / (1 - r) := one_div_le_one_div_of_le h1r_pos hden_le

/-- **Euclidean condition-number bound for Hermitian perturbations of `1`**: if `A - 1` is
Hermitian and `‖(A - 1) i i‖ + (A - 1).offDiagRowSum i ≤ r` for all `i : n` with `0 ≤ r < 1`, then
`A.l2CondNumber ≤ (1 + r) / (1 - r)`. -/
theorem IsHermitian.l2CondNumber_le_of_sub_one_opNorm_lt_one {A : Matrix n n 𝕜}
    (hH : (A - 1).IsHermitian) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrow : ∀ i : n, ‖(A - 1) i i‖ + (A - 1).offDiagRowSum i ≤ r) :
    A.l2CondNumber ≤ (1 + r) / (1 - r) := by
  have hE : ‖A - 1‖ ≤ r := hH.l2_opNorm_le_sup_rowAbsSum hr0 hrow
  have hA_le : ‖A‖ ≤ 1 + r := by
    calc
      ‖A‖ = ‖1 + (A - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : Matrix n n 𝕜)‖ + ‖A - 1‖ := norm_add_le _ _
      _ ≤ 1 + r := add_le_add l2_opNorm_one_le_local hE
  have hinv_le : ‖A⁻¹‖ ≤ (1 - r)⁻¹ :=
    (hH.isUnit_and_l2_opNorm_inv_le_of_sub_one_opNorm_lt_one hr0 hr1 hrow).2
  rw [l2CondNumber_def, div_eq_mul_inv]
  exact mul_le_mul hA_le hinv_le (norm_nonneg _) (by linarith)

end HermitianGershgorin

section Witness

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Concrete `2 × 2` Hermitian non-vacuity witness**: over `[RCLike 𝕜]`, the Hermitian matrix
`A = Matrix.of ![![1, 1 / 4], ![1 / 4, 1]]` satisfies `‖A‖ ≤ 5 / 4`, is a unit with
`‖A⁻¹‖ ≤ 4 / 3`, and has `A.l2CondNumber ≤ 5 / 3`. -/
theorem hermitian_l2_opNorm_gershgorin_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 1 / 4], ![1 / 4, 1]]
    A.IsHermitian ∧ (A - 1).IsHermitian ∧
      ‖A‖ ≤ 5 / 4 ∧ IsUnit A ∧ ‖A⁻¹‖ ≤ 4 / 3 ∧ A.l2CondNumber ≤ 5 / 3 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 1 / 4], ![1 / 4, 1]]
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hH : (A - 1).IsHermitian := hA.sub isHermitian_one
  have hrowA : ∀ i : Fin 2, ‖A i i‖ + A.offDiagRowSum i ≤ 5 / 4 := fun i ↦ by
    fin_cases i
    · change ‖A 0 0‖ + A.offDiagRowSum 0 ≤ 5 / 4
      simp [A, offDiagRowSum_def, Fin.sum_univ_two]
      norm_num
    · change ‖A 1 1‖ + A.offDiagRowSum 1 ≤ 5 / 4
      simp [A, offDiagRowSum_def, Fin.sum_univ_two]
      norm_num
  have hrowH : ∀ i : Fin 2, ‖(A - 1) i i‖ + (A - 1).offDiagRowSum i ≤ 1 / 4 := fun i ↦ by
    fin_cases i
    · change ‖(A - 1) 0 0‖ + (A - 1).offDiagRowSum 0 ≤ 1 / 4
      simp [A, offDiagRowSum_def, Fin.sum_univ_two]
    · change ‖(A - 1) 1 1‖ + (A - 1).offDiagRowSum 1 ≤ 1 / 4
      simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hr0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hr1 : (1 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨hunit, hinv⟩ := hH.isUnit_and_l2_opNorm_inv_le_of_sub_one_opNorm_lt_one hr0 hr1 hrowH
  have hcond := hH.l2CondNumber_le_of_sub_one_opNorm_lt_one hr0 hr1 hrowH
  refine ⟨hA, hH, hA.l2_opNorm_le_sup_rowAbsSum (by norm_num) hrowA, hunit, ?_, ?_⟩
  · exact hinv.trans_eq (by norm_num)
  · exact hcond.trans_eq (by norm_num)

end Witness

end Matrix
