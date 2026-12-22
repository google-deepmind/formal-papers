module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.RandomMatrix.EvenWalkCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Even-Moment Trace-Method Operator-Norm Bounds for Random Symmetric Matrices

Sharp non-asymptotic operator-norm tail bounds for real symmetric zero-diagonal random matrices
with independent centered bounded upper-triangular entries, proved via the even-walk counting
bound from `PaperLib.Probability.RandomMatrix.EvenWalkCounting` and Rademacher-free product
symmetrization (avoiding any extra `√(log n)` factor on `√(σ² n)`).

## Main declarations

* `Matrix.IsSymm.l2_opNorm_pow_two_mul_le_trace`: deterministic bound
  `‖M‖ ^ (2 * k) ≤ (M ^ (2 * k)).trace` for symmetric `M : Matrix n n ℝ` and `0 < k`.
* `ProbabilityTheory.integral_trace_pow_two_mul_sub_integral_le`: Rademacher-free symmetrization
  bound `∫ ω, ((Y ω - ∫ ω', Y ω' ∂μ) ^ (2 * k)).trace ∂μ ≤`
  `∫ p, ((Y p.1 - Y p.2) ^ (2 * k)).trace ∂(μ.prod μ)`.
* `ProbabilityTheory.integral_trace_pow_two_mul_symmetrized_le`: sharp moment bound
  `∫ p, ((Δ p.1 - Δ p.2) ^ (2 * k)).trace ∂(μ.prod μ) ≤`
  `n * (k + 1) * (8 * (√(σ² * n) + B * (k + 1))) ^ (2 * k)`.
* `ProbabilityTheory.measureReal_opNorm_sub_integral_ge_le_of_indep_symm_entries`,
  `ProbabilityTheory.measureReal_opNorm_ge_le_of_indep_symm_entries`: non-asymptotic Markov tail
  bounds for `‖Y ω - ∫ ω', Y ω' ∂μ‖` and centered `‖Δ ω‖` under `Matrix.Norms.L2Operator`.
* `ProbabilityTheory.exists_const_measureReal_opNorm_sub_integral_ge_le_rpow`,
  `ProbabilityTheory.exists_const_measureReal_opNorm_ge_le_rpow`: polynomial-tail corollaries
  `μ.real {ω | t ≤ ‖Δ ω‖} ≤ (n : ℝ) ^ (-c)` for `t ≥ C * (√(σ² * n) + B * log n)`.
* `ProbabilityTheory.exists_rademacher_symm_opNorm_tail_witness_fin_two`: concrete non-vacuity
  witness on `Fin 2`.

## References

* Laurentiu Marchis, Olga Klopp, Po-Ling Loh, Ilias Zadik, *Near-optimal node-private community
  estimation in polynomial-time*, arXiv:2607.09441 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Deterministic spectral norm vs. even trace moment -/

section SpectralTools

open scoped RealInnerProductSpace

private lemma isHermitian_of_isSymm {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j

private lemma trace_pow_eq_sum_eigenvalues_pow {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (r : ℕ) :
    (M ^ r).trace = ∑ a : n, hM.eigenvalues a ^ r := by
  have hpow : M ^ r = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary
      (Matrix.diagonal fun a ↦ hM.eigenvalues a ^ r) := by
    conv_lhs => rw [hM.spectral_theorem]
    rw [← map_pow, Matrix.diagonal_pow]
    rfl
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.prop, one_mul, Matrix.trace_diagonal]

private lemma toEuclideanLin_pow_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (r : ℕ) (a : n) :
    (M ^ r).toEuclideanLin (hM.eigenvectorBasis a) =
      (hM.eigenvalues a ^ r) • hM.eigenvectorBasis a := by
  induction r with
  | zero => simp [Matrix.toEuclideanLin]
  | succ r ih =>
    rw [pow_succ, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have h1 : M.toEuclideanLin (hM.eigenvectorBasis a) =
        hM.eigenvalues a • hM.eigenvectorBasis a := by
      ext i; simpa [Matrix.toLpLin_apply] using congrFun (hM.mulVec_eigenvectorBasis a) i
    change (M ^ r).toEuclideanLin (M.toEuclideanLin (hM.eigenvectorBasis a)) = _
    rw [h1, map_smul, ih, smul_smul, pow_succ']

private lemma trace_eq_sum_inner_orthonormalBasis {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (e : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) :
    X.trace = ∑ a : n, ⟪e a, X.toEuclideanLin (e a)⟫ := by
  obtain ⟨U, hU, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner X e
  have htr : ∑ a : n, ⟪e a, X.toEuclideanLin (e a)⟫ = (U * X * star U).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun a _ ↦ (hdiag a).symm
  rw [htr, Matrix.trace_mul_comm (U * X) (star U), ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem hU, one_mul]

private lemma inner_pow_two_mul_le_inner_pow {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) {v : EuclideanSpace ℝ n} (hv : ‖v‖ = 1) (k : ℕ) :
    ⟪v, B.toEuclideanLin v⟫ ^ (2 * k) ≤ ⟪v, (B ^ (2 * k)).toEuclideanLin v⟫ := by
  have hH := isHermitian_of_isSymm hB
  set e := hH.eigenvectorBasis
  set μ := hH.eigenvalues
  have hv_repr : v = ∑ a : n, ⟪e a, v⟫ • e a := (e.sum_repr' v).symm
  have hinner_pow (r : ℕ) :
      ⟪v, (B ^ r).toEuclideanLin v⟫ = ∑ a : n, ⟪e a, v⟫ ^ 2 * μ a ^ r := by
    have hBv : (B ^ r).toEuclideanLin v = ∑ a : n, (⟪e a, v⟫ * μ a ^ r) • e a := by
      conv_lhs => rw [hv_repr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, toEuclideanLin_pow_eigenvectorBasis hH r a, smul_smul]
    rw [hBv]
    nth_rw 1 [hv_repr]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.1 a]; ring
    · intro b _ hba
      rw [real_inner_smul_left, real_inner_smul_right, e.orthonormal.2 hba.symm]; ring
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hw_sum : ∑ a : n, ⟪e a, v⟫ ^ 2 = 1 := by
    have hp := e.sum_sq_norm_inner_right v
    rw [hv, one_pow] at hp
    rw [← hp]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hjensen := (even_two_mul k).convexOn_pow (𝕜 := ℝ) |>.map_sum_le
    (t := Finset.univ) (w := fun a ↦ ⟪e a, v⟫ ^ 2) (p := μ)
    (fun _ _ ↦ sq_nonneg _) hw_sum (fun _ _ ↦ Set.mem_univ _)
  have h1 : ⟪v, B.toEuclideanLin v⟫ = ∑ a : n, ⟪e a, v⟫ ^ 2 * μ a := by
    simpa only [pow_one] using hinner_pow 1
  rw [h1, hinner_pow (2 * k)]
  simpa only [smul_eq_mul] using hjensen

end SpectralTools

namespace Matrix

/-- For every real symmetric matrix `M` and positive integer `k`, the `2 * k`-th power of the
Euclidean operator norm is bounded by `tr(M ^ (2 * k))`. -/
theorem IsSymm.l2_opNorm_pow_two_mul_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {k : ℕ} (hk : 0 < k) :
    ‖M‖ ^ (2 * k) ≤ (M ^ (2 * k)).trace := by
  by_cases hne : Nonempty n
  · have hH := isHermitian_of_isSymm hM
    obtain ⟨a₀, _, ha₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : n ↦ ‖hH.eigenvalues a‖₊)
    have hsup : Finset.univ.sup (fun a : n ↦ ‖hH.eigenvalues a‖₊) =
        Finset.univ.sup' Finset.univ_nonempty (fun a : n ↦ ‖hH.eigenvalues a‖₊) :=
      le_antisymm (Finset.sup_le fun a ha ↦ Finset.le_sup' (fun b : n ↦ ‖hH.eigenvalues b‖₊) ha)
        (Finset.sup'_le _ _ fun a ha ↦ Finset.le_sup (f := fun b : n ↦ ‖hH.eigenvalues b‖₊) ha)
    have hnorm : ‖M‖ = |hH.eigenvalues a₀| := by
      rw [hH.l2_opNorm_eq_norm_eigenvalues, Pi.norm_def, hsup, ha₀]
      simp [Real.norm_eq_abs]
    rw [hnorm, pow_mul, sq_abs, ← pow_mul, trace_pow_eq_sum_eigenvalues_pow hH (2 * k)]
    refine Finset.single_le_sum (f := fun a : n ↦ hH.eigenvalues a ^ (2 * k))
      (fun a _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k) (Finset.mem_univ a₀)
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hzero : M = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero, zero_pow (by omega : 2 * k ≠ 0)]
    simp [Matrix.trace]

end Matrix

/-! ### 2. Rademacher-free symmetrization via orthonormal-eigenbasis Jensen -/

namespace ProbabilityTheory

section Symmetrization

open scoped RealInnerProductSpace

private lemma measurable_matrix_pow_apply {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] {M : Ω → Matrix n n ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ M ω i j) (r : ℕ) (i j : n) :
    Measurable fun ω ↦ (M ω ^ r) i j := by
  induction r generalizing i j with
  | zero => simpa only [pow_zero] using measurable_const
  | succ r ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ ↦ (ih i l).mul (hmeas l j)

private lemma matrix_pow_apply_abs_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {R : ℝ} (hM : ∀ i j, |M i j| ≤ R) (r : ℕ) (i j : n) :
    |(M ^ r) i j| ≤ ((Fintype.card n : ℝ) * max R 1) ^ r := by
  induction r generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ r ih =>
    simp only [pow_succ, Matrix.mul_apply]
    calc |∑ l : n, (M ^ r) i l * M l j|
        ≤ ∑ l : n, |(M ^ r) i l * M l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : n, ((Fintype.card n : ℝ) * max R 1) ^ r * max R 1 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (ih i l) ((hM l j).trans (le_max_left R 1))
            (abs_nonneg _) (by positivity)
      _ = ((Fintype.card n : ℝ) * max R 1) ^ (r + 1) := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul, pow_succ]; ring

private lemma integrable_trace_pow_of_bound {Ω n : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype n] [DecidableEq n]
    {M : Ω → Matrix n n ℝ} (hmeas : ∀ i j, Measurable fun ω ↦ M ω i j)
    {R : ℝ} (hbound : ∀ ω i j, |M ω i j| ≤ R) (r : ℕ) :
    Integrable (fun ω ↦ (M ω ^ r).trace) μ := by
  have hm : Measurable fun ω ↦ (M ω ^ r).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_matrix_pow_apply hmeas r i i
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * max R 1) ^ r) (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Matrix.trace, Matrix.diag_apply]
  calc |∑ i : n, (M ω ^ r) i i|
      ≤ ∑ i : n, |(M ω ^ r) i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : n, ((Fintype.card n : ℝ) * max R 1) ^ r :=
        Finset.sum_le_sum fun i _ ↦ matrix_pow_apply_abs_le (M ω) (hbound ω) r i i
    _ = (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * max R 1) ^ r := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma inner_toEuclideanLin_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    ⟪v, M.toEuclideanLin v⟫ = ∑ i : n, ∑ j : n, v.ofLp i * M i j * v.ofLp j := by
  change ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫ = _
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_inner_pow_of_bound {Ω n : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype n] [DecidableEq n]
    {M : Ω → Matrix n n ℝ} (hmeas : ∀ i j, Measurable fun ω ↦ M ω i j)
    {R : ℝ} (hbound : ∀ ω i j, |M ω i j| ≤ R)
    (v : EuclideanSpace ℝ n) (r m : ℕ) :
    Integrable (fun ω ↦ ⟪v, (M ω ^ r).toEuclideanLin v⟫ ^ m) μ := by
  have hm_lin : Measurable fun ω ↦ ⟪v, (M ω ^ r).toEuclideanLin v⟫ := by
    simp_rw [inner_toEuclideanLin_eq_sum]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_const.mul (measurable_matrix_pow_apply hmeas r i j)).mul measurable_const)
  let K : ℝ := ∑ i : n, ∑ j : n, |v.ofLp i| * (((Fintype.card n : ℝ) * max R 1) ^ r) * |v.ofLp j|
  refine Integrable.of_bound (hm_lin.pow_const m).aestronglyMeasurable (K ^ m)
    (ae_of_all _ fun ω ↦ ?_)
  have hbd : |⟪v, (M ω ^ r).toEuclideanLin v⟫| ≤ K := by
    rw [inner_toEuclideanLin_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (matrix_pow_apply_abs_le (M ω) (hbound ω) r i j) (abs_nonneg _)) (abs_nonneg _)
  simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hbd m

private lemma integral_matrix_eq_sum_single {Ω n : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype n] [DecidableEq n]
    {Y : Ω → Matrix n n ℝ} (hmeas : ∀ i j, Measurable fun ω ↦ Y ω i j)
    {C : ℝ} (hbound : ∀ ω i j, |Y ω i j| ≤ C) :
    Integrable Y μ ∧
      (∀ i j, (∫ ω, Y ω ∂μ) i j = ∫ ω, Y ω i j ∂μ) ∧
      ((∫ ω, Y ω ∂μ).IsSymm ↔ ∀ i j, ∫ ω, Y ω i j ∂μ = ∫ ω, Y ω j i ∂μ) := by
  have hint_ij (i j : n) : Integrable (fun ω ↦ Y ω i j) μ :=
    Integrable.of_bound (hmeas i j).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hbound ω i j)
  have hdecomp (ω : Ω) : Y ω = ∑ i : n, ∑ j : n, Y ω i j • Matrix.single i j (1 : ℝ) := by
    ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hint_Y : Integrable Y μ := by
    rw [show Y = fun ω ↦ ∑ i : n, ∑ j : n, Y ω i j • Matrix.single i j (1 : ℝ) from funext hdecomp]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_ij i j).smul_const _
  have hint_eq : ∫ ω, Y ω ∂μ = ∑ i : n, ∑ j : n, (∫ ω, Y ω i j ∂μ) • Matrix.single i j (1 : ℝ) := by
    rw [integral_congr_ae (ae_of_all _ hdecomp), integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_ij i j).smul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_ij i j).smul_const _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_smul_const _ _
  have hcoord (i j : n) : (∫ ω, Y ω ∂μ) i j = ∫ ω, Y ω i j ∂μ := by
    rw [hint_eq]; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  refine ⟨hint_Y, hcoord, ?_⟩
  constructor
  · intro hsym i j; rw [← hcoord i j, ← hcoord j i]; exact (congrFun (congrFun hsym i) j).symm
  · intro hsym; ext i j; rw [Matrix.transpose_apply, hcoord j i, hcoord i j, hsym j i]

/-- **Rademacher-free product symmetrization**: for a measurable bounded symmetric random matrix
`Y : Ω → Matrix n n ℝ` on a probability space, every even trace moment around the mean satisfies
`∫ ω, ((Y ω - ∫ ω', Y ω' ∂μ) ^ (2 * k)).trace ∂μ ≤`
`∫ p, ((Y p.1 - Y p.2) ^ (2 * k)).trace ∂(μ.prod μ)`. -/
theorem integral_trace_pow_two_mul_sub_integral_le
    {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype n] [DecidableEq n] {Y : Ω → Matrix n n ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ Y ω i j) (hsymm : ∀ ω, (Y ω).IsSymm)
    {C : ℝ} (hbound : ∀ ω i j, |Y ω i j| ≤ C) (k : ℕ) :
    ∫ ω, ((Y ω - ∫ ω', Y ω' ∂μ) ^ (2 * k)).trace ∂μ ≤
      ∫ p : Ω × Ω, ((Y p.1 - Y p.2) ^ (2 * k)).trace ∂(μ.prod μ) := by
  have hbound' (ω : Ω) (i j : n) : |Y ω i j| ≤ max C 0 := (hbound ω i j).trans (le_max_left C 0)
  obtain ⟨_, hcoord, hsym_iff⟩ := integral_matrix_eq_sum_single (μ := μ) hmeas hbound'
  set A : Matrix n n ℝ := ∫ ω', Y ω' ∂μ
  have hAsymm : A.IsSymm := hsym_iff.mpr fun i j ↦
    integral_congr_ae (ae_of_all _ fun ω ↦ (congrFun (congrFun (hsymm ω) i) j).symm)
  let Δ : Ω → Matrix n n ℝ := fun ω ↦ Y ω - A
  have hΔsymm (ω : Ω) : (Δ ω).IsSymm := by
    simp only [Δ, Matrix.IsSymm, Matrix.transpose_sub]; rw [hsymm ω, hAsymm]
  have hΔmeas (i j : n) : Measurable fun ω ↦ Δ ω i j := (hmeas i j).sub measurable_const
  have hΔbound (ω : Ω) (i j : n) : |Δ ω i j| ≤ 2 * max C 0 := by
    have hAij : |A i j| ≤ max C 0 := by
      rw [hcoord i j]
      have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω' ↦ Y ω' i j)
        (ae_of_all _ fun ω' ↦ by simpa only [Real.norm_eq_abs] using hbound' ω' i j)
      simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
        mul_one] using hb
    have hsub : |Δ ω i j| ≤ |Y ω i j| + |A i j| := by
      simpa only [Δ, Matrix.sub_apply] using abs_sub (Y ω i j) (A i j)
    linarith [hbound' ω i j]
  let D : Ω × Ω → Matrix n n ℝ := fun p ↦ Y p.1 - Y p.2
  have hDsymm (p : Ω × Ω) : (D p).IsSymm := by
    simp only [D, Matrix.IsSymm, Matrix.transpose_sub]; rw [hsymm p.1, hsymm p.2]
  have hDmeas (i j : n) : Measurable fun p : Ω × Ω ↦ D p i j :=
    ((hmeas i j).comp measurable_fst).sub ((hmeas i j).comp measurable_snd)
  have hDbound (p : Ω × Ω) (i j : n) : |D p i j| ≤ 2 * max C 0 := by
    have hsub : |D p i j| ≤ |Y p.1 i j| + |Y p.2 i j| := by
      simpa only [D, Matrix.sub_apply] using abs_sub (Y p.1 i j) (Y p.2 i j)
    linarith [hbound' p.1 i j, hbound' p.2 i j]
  have hpt (ω : Ω) : (Δ ω ^ (2 * k)).trace ≤ ∫ ω', (D (ω, ω') ^ (2 * k)).trace ∂μ := by
    have hH := isHermitian_of_isSymm (hΔsymm ω)
    set e := hH.eigenvectorBasis
    have htr_eq : (Δ ω ^ (2 * k)).trace =
        ∑ a : n, ⟪e a, (Δ ω).toEuclideanLin (e a)⟫ ^ (2 * k) := by
      rw [trace_pow_eq_sum_eigenvalues_pow hH (2 * k)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h1 := toEuclideanLin_pow_eigenvectorBasis hH 1 a
      simp only [pow_one] at h1
      rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 a]; ring
    have hD_meas_ω (i j : n) : Measurable fun x ↦ D (ω, x) i j := by
      simpa only [D, Matrix.sub_apply] using (hmeas i j).const_sub (Y ω i j)
    have hD_bd_ω (x : Ω) (i j : n) : |D (ω, x) i j| ≤ 2 * max C 0 := hDbound (ω, x) i j
    have ha_le (a : n) : ⟪e a, (Δ ω).toEuclideanLin (e a)⟫ ^ (2 * k) ≤
        ∫ ω', ⟪e a, (D (ω, ω') ^ (2 * k)).toEuclideanLin (e a)⟫ ∂μ := by
      have havg : ⟪e a, (Δ ω).toEuclideanLin (e a)⟫ =
          ∫ ω', ⟪e a, (D (ω, ω')).toEuclideanLin (e a)⟫ ∂μ := by
        simp_rw [inner_toEuclideanLin_eq_sum]
        have hint_term (i j : n) :
            Integrable (fun ω' ↦ (e a).ofLp i * D (ω, ω') i j * (e a).ofLp j) μ :=
          Integrable.of_bound
            (((measurable_const.mul (hD_meas_ω i j)).mul measurable_const).aestronglyMeasurable)
            (|(e a).ofLp i| * (2 * max C 0) * |(e a).ofLp j|)
            (ae_of_all _ fun ω' ↦ by
              simp only [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD_bd_ω ω' i j)
                (abs_nonneg _)) (abs_nonneg _))
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint_term i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hYint : Integrable (fun ω' ↦ Y ω' i j) μ :=
          Integrable.of_bound (hmeas i j).aestronglyMeasurable (max C 0)
            (ae_of_all _ fun ω' ↦ hbound' ω' i j)
        have hDint : ∫ ω', D (ω, ω') i j ∂μ = Δ ω i j := by
          simp_rw [D, Matrix.sub_apply]
          rw [integral_sub (integrable_const _) hYint, integral_const, smul_eq_mul,
            measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, ← hcoord i j]; rfl
        simp_rw [mul_assoc, integral_const_mul, ← mul_assoc]
        rw [integral_mul_const, hDint, mul_assoc]
      have hjensen := ConvexOn.map_integral_le (μ := μ) ((even_two_mul k).convexOn_pow (𝕜 := ℝ))
        (continuous_pow (2 * k)).continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
        (by simpa only [pow_one] using integrable_inner_pow_of_bound hD_meas_ω hD_bd_ω (e a) 1 1)
        (by simpa only [pow_one, Function.comp_def] using
          integrable_inner_pow_of_bound hD_meas_ω hD_bd_ω (e a) 1 (2 * k))
      have hspec : ∫ ω', ⟪e a, (D (ω, ω')).toEuclideanLin (e a)⟫ ^ (2 * k) ∂μ ≤
          ∫ ω', ⟪e a, (D (ω, ω') ^ (2 * k)).toEuclideanLin (e a)⟫ ∂μ :=
        integral_mono
          (by simpa only [pow_one] using
            integrable_inner_pow_of_bound hD_meas_ω hD_bd_ω (e a) 1 (2 * k))
          (by simpa only [pow_one] using
            integrable_inner_pow_of_bound hD_meas_ω hD_bd_ω (e a) (2 * k) 1)
          fun ω' ↦ inner_pow_two_mul_le_inner_pow (hDsymm (ω, ω')) (e.orthonormal.1 a) k
      rw [havg]; exact hjensen.trans hspec
    calc (Δ ω ^ (2 * k)).trace
        = ∑ a : n, ⟪e a, (Δ ω).toEuclideanLin (e a)⟫ ^ (2 * k) := htr_eq
      _ ≤ ∑ a : n, ∫ ω', ⟪e a, (D (ω, ω') ^ (2 * k)).toEuclideanLin (e a)⟫ ∂μ :=
          Finset.sum_le_sum fun a _ ↦ ha_le a
      _ = ∫ ω', (∑ a : n, ⟪e a, (D (ω, ω') ^ (2 * k)).toEuclideanLin (e a)⟫) ∂μ := by
          rw [← integral_finsetSum _ fun a _ ↦ by
            simpa only [pow_one] using
              integrable_inner_pow_of_bound hD_meas_ω hD_bd_ω (e a) (2 * k) 1]
      _ = ∫ ω', (D (ω, ω') ^ (2 * k)).trace ∂μ := integral_congr_ae (ae_of_all _ fun ω' ↦
          (trace_eq_sum_inner_orthonormalBasis (D (ω, ω') ^ (2 * k)) e).symm)
  have hint_D : Integrable (fun p : Ω × Ω ↦ (D p ^ (2 * k)).trace) (μ.prod μ) :=
    integrable_trace_pow_of_bound hDmeas hDbound (2 * k)
  calc ∫ ω, (Δ ω ^ (2 * k)).trace ∂μ
      ≤ ∫ ω, (∫ ω', (D (ω, ω') ^ (2 * k)).trace ∂μ) ∂μ :=
        integral_mono (integrable_trace_pow_of_bound hΔmeas hΔbound (2 * k))
          hint_D.integral_prod_left hpt
    _ = ∫ p : Ω × Ω, (D p ^ (2 * k)).trace ∂(μ.prod μ) :=
        (integral_prod (fun p : Ω × Ω ↦ (D p ^ (2 * k)).trace) hint_D).symm

end Symmetrization

/-! ### 3. Symmetrized even trace-moment bound -/

section SymmetrizedTraceMoment

private def walkEdge {n k : ℕ} (u : Fin (2 * k + 1) → Fin n) (t : Fin (2 * k)) :
    Sym2 (Fin n) :=
  s(u t.castSucc, u t.succ)

private lemma matrix_pow_apply_eq_sum_walks {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) (i j : Fin n) :
    (M ^ m) i j = ∑ u : Fin (m + 1) → Fin n,
      if u 0 = i ∧ u ⟨m, Nat.lt_succ_self m⟩ = j then
        ∏ t : Fin m, M (u t.castSucc) (u t.succ)
      else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Fin.isValue]
    rw [Finset.sum_eq_single (fun _ ↦ i)]
    · by_cases hij : i = j <;> simp [hij]
    · intro u _ hne
      have hu0 : u 0 ≠ i := fun h ↦ hne (funext fun x ↦ by rw [Fin.eq_zero x, h])
      simp [hu0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hL : ∑ u : Fin (m + 1) → Fin n, ∑ l : Fin n,
        (if u 0 = i ∧ u ⟨m, Nat.lt_succ_self m⟩ = l then
          ∏ t : Fin m, M (u t.castSucc) (u t.succ) else 0) * M l j =
        ∑ u : Fin (m + 1) → Fin n, if u 0 = i then
          (∏ t : Fin m, M (u t.castSucc) (u t.succ)) * M (u ⟨m, Nat.lt_succ_self m⟩) j
        else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single (u ⟨m, Nat.lt_succ_self m⟩)]
      · by_cases hu0 : u 0 = i <;> simp [hu0]
      · intro l _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    let e : (Fin (m + 1) → Fin n) × Fin n ≃ (Fin (m + 2) → Fin n) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun u ↦ (Fin.init u, u (Fin.last (m + 1)))
        left_inv := fun ⟨v, x⟩ ↦ Prod.ext (by ext i; simp) (by simp)
        right_inv := fun u ↦ Fin.snoc_init_self u }
    rw [hL, ← Fintype.sum_equiv e _ (fun u ↦ if u 0 = i ∧ u ⟨m + 1, Nat.lt_succ_self _⟩ = j
        then ∏ t : Fin (m + 1), M (u t.castSucc) (u t.succ) else 0) (fun _ ↦ rfl),
      Fintype.sum_prod_type_right, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h0 : e (v, j) 0 = v 0 := Fin.snoc_apply_zero (α := fun _ ↦ Fin n) j v
      have hlast : e (v, j) ⟨m + 1, Nat.lt_succ_self _⟩ = j :=
        Fin.snoc_last (α := fun _ ↦ Fin n) j v
      have hprod : ∏ t : Fin (m + 1), M (e (v, j) t.castSucc) (e (v, j) t.succ) =
          (∏ t : Fin m, M (v t.castSucc) (v t.succ)) * M (v ⟨m, Nat.lt_succ_self m⟩) j := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.succ_castSucc]
        · simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc,
            show (Fin.last m).succ = Fin.last (m + 1) from rfl, Fin.snoc_last]; rfl
      rw [h0, hlast, hprod]; simp
    · intro x _ hne
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hx : e (v, x) ⟨m + 1, Nat.lt_succ_self _⟩ = x :=
        Fin.snoc_last (α := fun _ ↦ Fin n) x v
      simp [hx, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma trace_pow_eq_sum_closed_walks {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, M i i = 0) (m : ℕ) :
    (M ^ m).trace = ∑ u : Fin (m + 1) → Fin n,
      if u 0 = u ⟨m, Nat.lt_succ_self m⟩ ∧ (∀ t : Fin m, u t.castSucc ≠ u t.succ) then
        ∏ t : Fin m, M (u t.castSucc) (u t.succ)
      else 0 := by
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, matrix_pow_apply_eq_sum_walks M m]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hclose : u 0 = u ⟨m, Nat.lt_succ_self m⟩
  · rw [Finset.sum_eq_single (u 0)]
    · by_cases hloop : ∀ t : Fin m, u t.castSucc ≠ u t.succ
      · simp [hclose, hloop]
      · push Not at hloop; obtain ⟨t, ht⟩ := hloop
        have hzero : ∏ s : Fin m, M (u s.castSucc) (u s.succ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht, hdiag])
        simp [hclose, hzero]
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun i _ ↦ ?_]
    · simp [hclose]
    · split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hclose
      · rfl

private def edgePair {n : ℕ} (a b : Fin n) : Fin n × Fin n :=
  if a ≤ b then (a, b) else (b, a)

private lemma edgePair_symm {n : ℕ} (a b : Fin n) : edgePair a b = edgePair b a := by
  simp only [edgePair]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h.le, h.not_ge]
  · rfl
  · simp [h.le, h.not_ge]

private def sym2Pair {n : ℕ} : Sym2 (Fin n) → Fin n × Fin n :=
  Sym2.lift ⟨edgePair, edgePair_symm⟩

private lemma sym2Pair_lt {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (sym2Pair s(a, b)).1 < (sym2Pair s(a, b)).2 := by
  simp only [sym2Pair, Sym2.lift_mk, edgePair]
  split_ifs with h
  · exact lt_of_le_of_ne h hab
  · exact not_le.mp h

private lemma sym2Pair_inj {n : ℕ} {e₁ e₂ : Sym2 (Fin n)}
    (he₁ : ¬e₁.IsDiag) (he₂ : ¬e₂.IsDiag) (h : sym2Pair e₁ = sym2Pair e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  simp only [Sym2.mk_isDiag_iff] at he₁ he₂
  simp only [sym2Pair, Sym2.lift_mk, edgePair] at h
  split_ifs at h with h₁ h₂
  · obtain ⟨h1', h2'⟩ := Prod.ext_iff.mp h; dsimp only at h1' h2'; rw [h1', h2']
  · obtain ⟨h1', h2'⟩ := Prod.ext_iff.mp h; dsimp only at h1' h2'; rw [h1', h2', Sym2.eq_swap]
  · obtain ⟨h1', h2'⟩ := Prod.ext_iff.mp h; dsimp only at h1' h2'; rw [← h1', ← h2', Sym2.eq_swap]
  · obtain ⟨h1', h2'⟩ := Prod.ext_iff.mp h; dsimp only at h1' h2'; rw [h1', h2']

private lemma isSymm_apply_sym2Pair {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (a b : Fin n) :
    M a b = M (sym2Pair s(a, b)).1 (sym2Pair s(a, b)).2 := by
  simp only [sym2Pair, Sym2.lift_mk, edgePair]
  split_ifs
  · rfl
  · exact (congrFun (congrFun hM a) b).symm

private lemma integral_prod_symm_diff_pow {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {W : ι → Ω → ℝ}
    (hW_meas : ∀ e, Measurable (W e)) (hW_ind : iIndepFun W μ)
    {B : ℝ} (hW_bd : ∀ e ω, |W e ω| ≤ B) (m : ι → ℕ) :
    ∫ p : Ω × Ω, ∏ e : ι, (W e p.1 - W e p.2) ^ m e ∂(μ.prod μ) =
      ∏ e : ι, ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ m e ∂(μ.prod μ) := by
  have hint_e (e : ι) : Integrable (fun p : Ω × Ω ↦ (W e p.1 - W e p.2) ^ m e) (μ.prod μ) := by
    have hm : Measurable fun p : Ω × Ω ↦ (W e p.1 - W e p.2) ^ m e :=
      (((hW_meas e).comp measurable_fst).sub ((hW_meas e).comp measurable_snd)).pow_const _
    refine Integrable.of_bound hm.aestronglyMeasurable ((2 * max B 0) ^ m e)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ (m e)
    have h1 := (hW_bd e p.1).trans (le_max_left B 0)
    have h2 := (hW_bd e p.2).trans (le_max_left B 0)
    linarith [abs_sub (W e p.1) (W e p.2)]
  have hint_prod : Integrable (fun p : Ω × Ω ↦ ∏ e : ι, (W e p.1 - W e p.2) ^ m e)
      (μ.prod μ) := by
    have hm : Measurable fun p : Ω × Ω ↦ ∏ e : ι, (W e p.1 - W e p.2) ^ m e :=
      Finset.measurable_prod _ fun e _ ↦
        (((hW_meas e).comp measurable_fst).sub ((hW_meas e).comp measurable_snd)).pow_const _
    refine Integrable.of_bound hm.aestronglyMeasurable (∏ e : ι, (2 * max B 0) ^ m e)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ (m e)
    have h1 := (hW_bd e p.1).trans (le_max_left B 0)
    have h2 := (hW_bd e p.2).trans (le_max_left B 0)
    linarith [abs_sub (W e p.1) (W e p.2)]
  let H (e : ι) (x : ℝ) : ℝ := ∫ ω₂, (x - W e ω₂) ^ m e ∂μ
  have hH_cont (e : ι) : Continuous (H e) := by
    have hint_neg (j : ℕ) : Integrable (fun ω₂ ↦ (-W e ω₂) ^ (m e - j)) μ :=
      Integrable.of_bound (((hW_meas e).neg.pow_const _).aestronglyMeasurable)
        ((max B 0) ^ (m e - j)) (ae_of_all _ fun ω₂ ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_neg]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hW_bd e ω₂).trans (le_max_left B 0)) _)
    have hH_eq (x : ℝ) : H e x = ∑ j ∈ Finset.range (m e + 1),
        (((m e).choose j : ℝ) * ∫ ω₂, (-W e ω₂) ^ (m e - j) ∂μ) * x ^ j := by
      have hexp (ω₂ : Ω) : (x - W e ω₂) ^ m e = ∑ j ∈ Finset.range (m e + 1),
          ((m e).choose j : ℝ) * x ^ j * (-W e ω₂) ^ (m e - j) := by
        rw [sub_eq_add_neg, add_pow]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [H, hexp]; rw [integral_finsetSum _ fun j _ ↦ (hint_neg j).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_const_mul]; ring
    rw [show H e = _ from funext hH_eq]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow j)
  rw [integral_prod _ hint_prod]
  have hinner (ω₁ : Ω) : ∫ ω₂, ∏ e : ι, (W e ω₁ - W e ω₂) ^ m e ∂μ =
      ∏ e : ι, H e (W e ω₁) := by
    let g : ι → ℝ → ℝ := fun e x ↦ (W e ω₁ - x) ^ m e
    have hcomp : (fun ω₂ ↦ ∏ e : ι, (W e ω₁ - W e ω₂) ^ m e) =
        fun ω₂ ↦ ∏ e : ι, g e (W e ω₂) := rfl
    rw [hcomp]
    refine (hW_ind.integral_fun_prod_comp (fun e ↦ (hW_meas e).aemeasurable) fun e ↦
      (Continuous.pow (continuous_const.sub continuous_id) (m e)).aestronglyMeasurable).trans
      ?_
    rfl
  simp_rw [hinner]
  rw [hW_ind.integral_fun_prod_comp (fun e ↦ (hW_meas e).aemeasurable)
    (fun e ↦ (hH_cont e).aestronglyMeasurable)]
  exact Finset.prod_congr rfl fun e _ ↦ (integral_prod _ (hint_e e)).symm

private lemma integral_prod_sub_pow_odd_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] {f : Ω → ℝ} {m : ℕ} (hm : Odd m) :
    ∫ p : Ω × Ω, (f p.1 - f p.2) ^ m ∂(μ.prod μ) = 0 := by
  have heq : ∫ p : Ω × Ω, (f p.1 - f p.2) ^ m ∂(μ.prod μ) =
      -∫ p : Ω × Ω, (f p.1 - f p.2) ^ m ∂(μ.prod μ) := by
    conv_lhs => rw [← integral_prod_swap (μ := μ) (ν := μ) fun p ↦ (f p.1 - f p.2) ^ m]
    have hpt (p : Ω × Ω) : (f p.2 - f p.1) ^ m = -((f p.1 - f p.2) ^ m) := by
      rw [← neg_sub, hm.neg_pow]
    simp_rw [Prod.fst_swap, Prod.snd_swap, hpt]
    exact integral_neg _
  linarith

private lemma integral_prod_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    {R : ℝ} (hf_bd : ∀ ω, |f ω| ≤ R) :
    ∫ p : Ω × Ω, (f p.1 - f p.2) ^ 2 ∂(μ.prod μ) =
      2 * ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ := by
  let c : ℝ := ∫ ω', f ω' ∂μ
  let g : Ω → ℝ := fun ω ↦ f ω - c
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable (max R 0)
    (ae_of_all _ fun ω ↦ (hf_bd ω).trans (le_max_left R 0))
  have hc_bd : |c| ≤ max R 0 := by
    have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := f)
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using (hf_bd ω).trans (le_max_left R 0))
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
      mul_one] using hb
  have hg_bd (ω : Ω) : |g ω| ≤ 2 * max R 0 := by
    have h1 := (hf_bd ω).trans (le_max_left R 0)
    have hsub : |g ω| ≤ |f ω| + |c| := abs_sub (f ω) c
    linarith
  have hg_int : Integrable g μ :=
    Integrable.of_bound (hf_meas.sub measurable_const).aestronglyMeasurable (2 * max R 0)
      (ae_of_all _ hg_bd)
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) μ :=
    Integrable.of_bound ((hf_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((2 * max R 0) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd ω) 2)
  have hg0 : ∫ ω, g ω ∂μ = 0 := by
    simp only [g]
    rw [integral_sub hf_int (integrable_const c), integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have hp1 : Integrable (fun p : Ω × Ω ↦ g p.1 ^ 2) (μ.prod μ) := hg2_int.comp_fst μ
  have hp2 : Integrable (fun p : Ω × Ω ↦ g p.2 ^ 2) (μ.prod μ) := hg2_int.comp_snd μ
  have hp12 : Integrable (fun p : Ω × Ω ↦ 2 * (g p.1 * g p.2)) (μ.prod μ) :=
    (hg_int.mul_prod hg_int).const_mul 2
  have hp_sub : Integrable (fun p : Ω × Ω ↦ g p.1 ^ 2 - 2 * (g p.1 * g p.2)) (μ.prod μ) :=
    hp1.sub hp12
  have hsub_eq (p : Ω × Ω) : (f p.1 - f p.2) ^ 2 =
      (g p.1 ^ 2 - 2 * (g p.1 * g p.2)) + g p.2 ^ 2 := by simp only [g]; ring
  simp_rw [hsub_eq]
  rw [integral_add hp_sub hp2, integral_sub hp1 hp12]
  have hI1 : ∫ p : Ω × Ω, g p.1 ^ 2 ∂(μ.prod μ) = ∫ ω, g ω ^ 2 ∂μ := by
    rw [integral_prod _ hp1]; simp
  have hI2 : ∫ p : Ω × Ω, g p.2 ^ 2 ∂(μ.prod μ) = ∫ ω, g ω ^ 2 ∂μ := by
    rw [integral_prod _ hp2]; simp
  have hI12 : ∫ p : Ω × Ω, 2 * (g p.1 * g p.2) ∂(μ.prod μ) = 0 := by
    rw [integral_const_mul, integral_prod _ (hg_int.mul_prod hg_int)]
    simp_rw [integral_const_mul, hg0, mul_zero, integral_zero, mul_zero]
  rw [hI1, hI2, hI12]; ring

/-- **Symmetrized even trace-moment bound**: for a symmetric zero-diagonal `n × n` random matrix
`Δ` whose strictly upper-triangular entries are mutually independent, uniformly bounded by `B`, and
have variance at most `sigmaSq`,
`∫ p, ((Δ p.1 - Δ p.2) ^ (2 * k)).trace ∂(μ.prod μ) ≤`
`n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k)`. -/
theorem integral_trace_pow_two_mul_symmetrized_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} {Δ : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ Δ ω i j) (hsymm : ∀ ω, (Δ ω).IsSymm)
    (hdiag : ∀ ω i, Δ ω i i = 0)
    (hindep : iIndepFun (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ fun ω ↦ Δ ω p.val.1 p.val.2) μ)
    {sigmaSq B : ℝ} (hbound : ∀ ω i j, |Δ ω i j| ≤ B)
    (hvar : ∀ i j, ∫ ω, (Δ ω i j - ∫ ω', Δ ω' i j ∂μ) ^ 2 ∂μ ≤ sigmaSq) :
    ∫ p : Ω × Ω, ((Δ p.1 - Δ p.2) ^ (2 * k)).trace ∂(μ.prod μ) ≤
      n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Matrix.trace]
  have hω₀ : Nonempty Ω := by_contra fun h ↦ by
    have hu : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ h ⟨x⟩
    have h1 := IsProbabilityMeasure.measure_univ (μ := μ)
    rw [hu, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hω₀
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbound ω₀ ⟨0, hn⟩ ⟨0, hn⟩)
  have hσ : 0 ≤ sigmaSq := (integral_nonneg fun ω ↦ sq_nonneg _).trans (hvar ⟨0, hn⟩ ⟨0, hn⟩)
  let Z : Ω × Ω → Matrix (Fin n) (Fin n) ℝ := fun p ↦ Δ p.1 - Δ p.2
  have hZ_symm (p : Ω × Ω) : (Z p).IsSymm := by
    simp only [Z, Matrix.IsSymm, Matrix.transpose_sub]; rw [hsymm p.1, hsymm p.2]
  have hZ_diag (p : Ω × Ω) (i : Fin n) : Z p i i = 0 := by simp [Z, hdiag]
  have hZ_meas (i j : Fin n) : Measurable fun p : Ω × Ω ↦ Z p i j :=
    ((hmeas i j).comp measurable_fst).sub ((hmeas i j).comp measurable_snd)
  have hZ_bd (p : Ω × Ω) (i j : Fin n) : |Z p i j| ≤ 2 * B := by
    have hsub : |Z p i j| ≤ |Δ p.1 i j| + |Δ p.2 i j| := by
      simpa only [Z, Matrix.sub_apply] using abs_sub (Δ p.1 i j) (Δ p.2 i j)
    linarith [hbound p.1 i j, hbound p.2 i j]
  let f (u : Fin (2 * k + 1) → Fin n) (p : Ω × Ω) : ℝ :=
    if u 0 = u ⟨2 * k, Nat.lt_succ_self _⟩ ∧ (∀ t : Fin (2 * k), u t.castSucc ≠ u t.succ) then
      ∏ t : Fin (2 * k), Z p (u t.castSucc) (u t.succ) else 0
  have hint_f (u : Fin (2 * k + 1) → Fin n) : Integrable (f u) (μ.prod μ) := by
    have hm : Measurable (f u) := by
      by_cases hc : u 0 = u ⟨2 * k, Nat.lt_succ_self _⟩ ∧
          (∀ t : Fin (2 * k), u t.castSucc ≠ u t.succ)
      · have hf_eq : f u = fun p ↦ ∏ t : Fin (2 * k), Z p (u t.castSucc) (u t.succ) := by
          ext p; dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
        rw [hf_eq]
        exact Finset.measurable_prod _ fun (t : Fin (2 * k)) _ ↦ hZ_meas (u t.castSucc) (u t.succ)
      · simpa only [f, hc, ↓reduceIte] using measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable ((2 * B) ^ (2 * k))
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [f]; split_ifs
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ t : Fin (2 * k), |Z p (u t.castSucc) (u t.succ)|
          ≤ ∏ _ : Fin (2 * k), (2 * B) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ hZ_bd p _ _
        _ = (2 * B) ^ (2 * k) := by simp
    · simp only [norm_zero]; positivity
  have hexp : ∫ p : Ω × Ω, ((Δ p.1 - Δ p.2) ^ (2 * k)).trace ∂(μ.prod μ) =
      ∑ u : Fin (2 * k + 1) → Fin n, ∫ p : Ω × Ω, f u p ∂(μ.prod μ) := by
    have hpt (p : Ω × Ω) : ((Z p) ^ (2 * k)).trace = ∑ u : Fin (2 * k + 1) → Fin n, f u p :=
      trace_pow_eq_sum_closed_walks (Z p) (hZ_diag p) (2 * k)
    simp_rw [show (fun p : Ω × Ω ↦ ((Δ p.1 - Δ p.2) ^ (2 * k)).trace) =
        fun p : Ω × Ω ↦ ∑ u : Fin (2 * k + 1) → Fin n, f u p from funext hpt]
    exact integral_finsetSum _ fun u _ ↦ hint_f u
  let _ := Classical.decPred fun u : Fin (2 * k + 1) → Fin n ↦ IsClosedEvenWalk u
  let boundWalk (u : Fin (2 * k + 1) → Fin n) : ℝ :=
    if IsClosedEvenWalk u then
      (2 * sigmaSq) ^ ((Finset.univ.image u).card - 1) *
        (2 * B) ^ (2 * (k + 1 - (Finset.univ.image u).card))
    else 0
  have hwalk_le (u : Fin (2 * k + 1) → Fin n) :
      ∫ p : Ω × Ω, f u p ∂(μ.prod μ) ≤ boundWalk u := by
    by_cases hc : u 0 = u ⟨2 * k, Nat.lt_succ_self _⟩ ∧
        (∀ t : Fin (2 * k), u t.castSucc ≠ u t.succ)
    · rcases hc with ⟨hu_closed, hu_loop⟩
      let E := Finset.univ.image (walkEdge u)
      have hE_nondiag (e : E) : ¬e.val.IsDiag := by
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp e.property
        rw [← ht, walkEdge, Sym2.mk_isDiag_iff]; exact hu_loop t
      let g : E → {q : Fin n × Fin n // q.1 < q.2} := fun e ↦ ⟨sym2Pair e.val, by
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp e.property
        rw [← ht, walkEdge]; exact sym2Pair_lt (hu_loop t)⟩
      have hg_inj : Function.Injective g := fun e₁ e₂ h ↦ Subtype.ext
        (sym2Pair_inj (hE_nondiag e₁) (hE_nondiag e₂) (congrArg Subtype.val h))
      let W (e : E) (ω : Ω) : ℝ := Δ ω (g e).val.1 (g e).val.2
      let mult (e : E) : ℕ := (Finset.univ.filter fun t : Fin (2 * k) ↦ walkEdge u t = e.val).card
      have hprod_eq (p : Ω × Ω) : f u p = ∏ e : E, (W e p.1 - W e p.2) ^ mult e := by
        dsimp only [f]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hu_closed, hu_loop⟩).elim)]
        have hstep (t : Fin (2 * k)) : Z p (u t.castSucc) (u t.succ) =
            Z p (sym2Pair (walkEdge u t)).1 (sym2Pair (walkEdge u t)).2 :=
          isSymm_apply_sym2Pair (hZ_symm p) (u t.castSucc) (u t.succ)
        simp_rw [hstep]
        have hfib := Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := E)
          (g := walkEdge u) (fun t _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ t))
          (fun e ↦ Z p (sym2Pair e).1 (sym2Pair e).2)
        rw [← hfib, ← Finset.prod_coe_sort E fun e ↦
          ∏ _ ∈ Finset.univ.filter (fun t : Fin (2 * k) ↦ walkEdge u t = e),
            Z p (sym2Pair e).1 (sym2Pair e).2]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        simp only [Finset.prod_const]
        rfl
      have hW_ind : iIndepFun W μ := hindep.precomp hg_inj
      have hW_meas (e : E) : Measurable (W e) := hmeas (g e).val.1 (g e).val.2
      have hW_bd (e : E) (ω : Ω) : |W e ω| ≤ B := hbound ω _ _
      rw [show (fun p ↦ f u p) = fun p ↦ ∏ e : E, (W e p.1 - W e p.2) ^ mult e from funext hprod_eq,
        integral_prod_symm_diff_pow hW_meas hW_ind hW_bd mult]
      by_cases heven : ∀ e : E, Even (mult e)
      · have hu : IsClosedEvenWalk u := by
          rw [isClosedEvenWalk_def]
          refine ⟨hu_closed, hu_loop, fun e ↦ ?_⟩
          by_cases he : e ∈ E
          · exact heven ⟨e, he⟩
          · have h0 : Finset.univ.filter (fun t : Fin (2 * k) ↦ walkEdge u t = e) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro t _ h; exact he (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t))
            change Even (Finset.univ.filter fun t : Fin (2 * k) ↦ walkEdge u t = e).card
            rw [h0, Finset.card_empty]; exact Even.zero
        have hm_pos (e : E) : 2 ≤ mult e := by
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp e.property
          have hpos : 0 < mult e :=
            Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
          obtain ⟨r, hr⟩ := heven e; omega
        have hm_sum : ∑ e : E, mult e = 2 * k := by
          have hs := Finset.card_eq_sum_card_fiberwise (f := walkEdge u) (s := Finset.univ)
            (t := E) (fun t _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ t))
          rw [← Finset.sum_coe_sort E fun e ↦
            (Finset.univ.filter fun t : Fin (2 * k) ↦ walkEdge u t = e).card,
            Finset.card_univ, Fintype.card_fin] at hs
          exact hs.symm
        have hfac_nonneg (e : E) : 0 ≤ ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ mult e ∂(μ.prod μ) := by
          refine integral_nonneg fun p ↦ ?_
          obtain ⟨r, hr⟩ := heven e; rw [hr, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) r
        have hfac_bd (e : E) :
            ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ mult e ∂(μ.prod μ) ≤ (2 * B) ^ mult e := by
          have hint_e : Integrable (fun p : Ω × Ω ↦ (W e p.1 - W e p.2) ^ mult e) (μ.prod μ) :=
            Integrable.of_bound
              ((((hW_meas e).comp measurable_fst).sub
                ((hW_meas e).comp measurable_snd)).pow_const _).aestronglyMeasurable
              ((2 * B) ^ mult e) (ae_of_all _ fun p ↦ by
                rw [Real.norm_eq_abs, abs_pow]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (by linarith [abs_sub (W e p.1) (W e p.2), hW_bd e p.1, hW_bd e p.2]) _)
          refine (integral_mono hint_e (integrable_const ((2 * B) ^ mult e)) fun p ↦ ?_).trans
            (by rw [integral_const, smul_eq_mul, measureReal_def, measure_univ,
              ENNReal.toReal_one, one_mul])
          obtain ⟨r, hr⟩ := heven e
          rw [hr, ← two_mul, pow_mul, pow_mul, ← sq_abs (W e p.1 - W e p.2)]
          refine pow_le_pow_left₀ (sq_nonneg _) ?_ r
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by linarith [abs_sub (W e p.1) (W e p.2), hW_bd e p.1, hW_bd e p.2]) 2
        have hfac_var (e : E) :
            ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ mult e ∂(μ.prod μ) ≤
              (2 * sigmaSq) * (2 * B) ^ (mult e - 2) := by
          have h2_int : Integrable (fun p : Ω × Ω ↦ (W e p.1 - W e p.2) ^ 2) (μ.prod μ) :=
            Integrable.of_bound
              ((((hW_meas e).comp measurable_fst).sub
                ((hW_meas e).comp measurable_snd)).pow_const 2).aestronglyMeasurable
              ((2 * B) ^ 2) (ae_of_all _ fun p ↦ by
                rw [Real.norm_eq_abs, abs_pow]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (by linarith [abs_sub (W e p.1) (W e p.2), hW_bd e p.1, hW_bd e p.2]) 2)
          have hm_int : Integrable (fun p : Ω × Ω ↦ (W e p.1 - W e p.2) ^ mult e) (μ.prod μ) :=
            Integrable.of_bound
              ((((hW_meas e).comp measurable_fst).sub
                ((hW_meas e).comp measurable_snd)).pow_const _).aestronglyMeasurable
              ((2 * B) ^ mult e) (ae_of_all _ fun p ↦ by
                rw [Real.norm_eq_abs, abs_pow]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (by linarith [abs_sub (W e p.1) (W e p.2), hW_bd e p.1, hW_bd e p.2]) _)
          have hpt_e (p : Ω × Ω) :
              (W e p.1 - W e p.2) ^ mult e ≤ (W e p.1 - W e p.2) ^ 2 * (2 * B) ^ (mult e - 2) := by
            conv_lhs => rw [show mult e = 2 + (mult e - 2) by have := hm_pos e; omega, pow_add]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have he2 : Even (mult e - 2) := (Nat.even_sub (hm_pos e)).mpr (by simp [heven e])
            obtain ⟨r, hr⟩ := he2
            have hlhs : (W e p.1 - W e p.2) ^ (mult e - 2) =
                ((W e p.1 - W e p.2) ^ 2) ^ r := by
              rw [hr, ← two_mul, pow_mul]
            have hpow : (2 * B) ^ (mult e - 2) = ((2 * B) ^ 2) ^ r := by
              rw [hr, ← two_mul, pow_mul]
            rw [hlhs, hpow, ← sq_abs (W e p.1 - W e p.2)]
            refine pow_le_pow_left₀ (sq_nonneg _) ?_ r
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by linarith [abs_sub (W e p.1) (W e p.2), hW_bd e p.1, hW_bd e p.2]) 2
          calc ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ mult e ∂(μ.prod μ)
              ≤ ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ 2 * (2 * B) ^ (mult e - 2) ∂(μ.prod μ) :=
                integral_mono hm_int (h2_int.mul_const _) hpt_e
            _ = (∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ 2 ∂(μ.prod μ)) * (2 * B) ^ (mult e - 2) :=
                integral_mul_const _ _
            _ ≤ (2 * sigmaSq) * (2 * B) ^ (mult e - 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [integral_prod_sub_sq_eq (hW_meas e) (hW_bd e)]
                exact mul_le_mul_of_nonneg_left (hvar _ _) (by norm_num)
        have hed := card_image_s_edge_ge u
        have hcard_E : (Finset.univ.image u).card - 1 ≤ (Finset.univ : Finset E).card := by
          rw [Finset.card_univ, Fintype.card_coe]
          exact hed
        obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hcard_E
        rw [← Finset.prod_mul_prod_compl S]
        have hS1 : ∏ e ∈ S, ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ mult e ∂(μ.prod μ) ≤
            ∏ e ∈ S, ((2 * sigmaSq) * (2 * B) ^ (mult e - 2)) :=
          Finset.prod_le_prod₀ (fun e _ ↦ hfac_nonneg e) fun e _ ↦ hfac_var e
        have hS2 : ∏ e ∈ Sᶜ, ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ mult e ∂(μ.prod μ) ≤
            ∏ e ∈ Sᶜ, (2 * B) ^ mult e :=
          Finset.prod_le_prod₀ (fun e _ ↦ hfac_nonneg e) fun e _ ↦ hfac_bd e
        have hprod_bound :
            (∏ e ∈ S, ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ mult e ∂(μ.prod μ)) *
              (∏ e ∈ Sᶜ, ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ mult e ∂(μ.prod μ)) ≤
              (∏ e ∈ S, ((2 * sigmaSq) * (2 * B) ^ (mult e - 2))) * (∏ e ∈ Sᶜ, (2 * B) ^ mult e) :=
          mul_le_mul hS1 hS2 (Finset.prod_nonneg fun e _ ↦ hfac_nonneg e)
            (Finset.prod_nonneg fun e _ ↦ by positivity)
        have hsum_exp : (∑ e ∈ S, (mult e - 2)) + ∑ e ∈ Sᶜ, mult e =
            2 * (k + 1 - (Finset.univ.image u).card) := by
          have h1 : ∑ e ∈ S, (mult e - 2) + 2 * S.card = ∑ e ∈ S, mult e := by
            rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ ↦ ?_; have := hm_pos e; omega
          have h2 : ∑ e ∈ S, mult e + ∑ e ∈ Sᶜ, mult e = 2 * k := by
            rw [Finset.sum_add_sum_compl]; exact hm_sum
          have h1u := hu.one_le_card_image
          have hku := hu.card_image_le
          omega
        refine hprod_bound.trans_eq ?_
        have hrhs' :
            (∏ e ∈ S, (2 * sigmaSq) * (2 * B) ^ (mult e - 2)) * ∏ e ∈ Sᶜ, (2 * B) ^ mult e =
              (2 * sigmaSq) ^ S.card *
                ((2 * B) ^ (∑ e ∈ S, (mult e - 2) : ℕ) * (2 * B) ^ (∑ e ∈ Sᶜ, mult e : ℕ)) := by
          rw [Finset.prod_mul_distrib (f := fun _ ↦ 2 * sigmaSq), Finset.prod_const,
            Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, mul_assoc]
        rw [hrhs', hScard, ← pow_add, hsum_exp]
        dsimp only [boundWalk]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hu).elim)]
      · push Not at heven
        obtain ⟨e₀, he₀⟩ := heven
        have hz : ∏ e : E, ∫ p : Ω × Ω, (W e p.1 - W e p.2) ^ mult e ∂(μ.prod μ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e₀) (integral_prod_sub_pow_odd_eq_zero he₀)
        rw [hz]
        dsimp only [boundWalk]; split_ifs <;> positivity
    · have h0 : f u = 0 := by ext p; simp [f, hc]
      simp only [h0, Pi.zero_apply, integral_zero]
      dsimp only [boundWalk]; split_ifs <;> positivity
  have hsum_walks : ∑ u : Fin (2 * k + 1) → Fin n, boundWalk u ≤
      n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) := by
    have hrew1 : ∑ u : Fin (2 * k + 1) → Fin n, boundWalk u =
        ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * k + 1) → Fin n ↦ IsClosedEvenWalk u),
          (2 * sigmaSq) ^ ((Finset.univ.image u).card - 1) *
            (2 * B) ^ (2 * (k + 1 - (Finset.univ.image u).card)) := by
      dsimp only [boundWalk]
      rw [← Finset.sum_filter]
    have hfib :
        ∑ u ∈ Finset.univ.filter (fun u : Fin (2 * k + 1) → Fin n ↦ IsClosedEvenWalk u),
          (2 * sigmaSq) ^ ((Finset.univ.image u).card - 1) *
            (2 * B) ^ (2 * (k + 1 - (Finset.univ.image u).card)) =
        ∑ v ∈ Finset.Icc 1 (k + 1),
          ((Finset.univ.filter fun u : Fin (2 * k + 1) → Fin n ↦
              IsClosedEvenWalk u ∧ (Finset.univ.image u).card = v).card : ℝ) *
            ((2 * sigmaSq) ^ (v - 1) * (2 * B) ^ (2 * (k + 1 - v))) := by
      rw [← Finset.sum_fiberwise_of_maps_to'
        (s := Finset.univ.filter (fun u : Fin (2 * k + 1) → Fin n ↦ IsClosedEvenWalk u))
        (t := Finset.Icc 1 (k + 1)) (g := fun u ↦ (Finset.univ.image u).card)
        (fun u hu ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_filter.mp hu).2.one_le_card_image,
           (Finset.mem_filter.mp hu).2.card_image_le⟩)
        (fun v ↦ (2 * sigmaSq) ^ (v - 1) * (2 * B) ^ (2 * (k + 1 - v)))]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
    have hv_bd (v : ℕ) (hv : v ∈ Finset.Icc 1 (k + 1)) :
        ((Finset.univ.filter fun u : Fin (2 * k + 1) → Fin n ↦
            IsClosedEvenWalk u ∧ (Finset.univ.image u).card = v).card : ℝ) *
          ((2 * sigmaSq) ^ (v - 1) * (2 * B) ^ (2 * (k + 1 - v))) ≤
          n * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) := by
      rcases Finset.mem_Icc.mp hv with ⟨hv1, hvk⟩
      have hcard : ((Finset.univ.filter fun u : Fin (2 * k + 1) → Fin n ↦
            IsClosedEvenWalk u ∧ (Finset.univ.image u).card = v).card : ℝ) ≤
          (n : ℝ) ^ v * 4 ^ (2 * k) * (v : ℝ) ^ (2 * (k + 1 - v)) := by
        exact_mod_cast (by convert card_isClosedEvenWalk_le n k v)
      have hn_split : (n : ℝ) ^ v = (n : ℝ) * (n : ℝ) ^ (v - 1) := by
        rw [← pow_succ', show v - 1 + 1 = v by omega]
      have hsig_bd : (2 * sigmaSq * n) ^ (v - 1) ≤ (2 * √(sigmaSq * n)) ^ (2 * (v - 1)) := by
        rw [pow_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ (v - 1)
        have hsq : (2 * √(sigmaSq * n)) ^ 2 = 4 * (sigmaSq * n) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        linarith [mul_nonneg hσ (Nat.cast_nonneg n)]
      have hB_bd : (2 * B * v) ^ (2 * (k + 1 - v)) ≤
          (2 * B * (k + 1)) ^ (2 * (k + 1 - v)) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hvk) (by positivity)
      set S : ℝ := √(sigmaSq * n) + B * (k + 1)
      have hS_pow : (2 * √(sigmaSq * n)) ^ (2 * (v - 1)) * (2 * B * (k + 1)) ^ (2 * (k + 1 - v)) ≤
          (2 * S) ^ (2 * k) := by
        have h1 : (2 * √(sigmaSq * n)) ^ (2 * (v - 1)) ≤ (2 * S) ^ (2 * (v - 1)) :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [mul_nonneg hB (by positivity : (0 : ℝ) ≤ k + 1)]) _
        have h2 : (2 * B * (k + 1)) ^ (2 * (k + 1 - v)) ≤ (2 * S) ^ (2 * (k + 1 - v)) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_nonneg (sigmaSq * n)]) _
        calc (2 * √(sigmaSq * n)) ^ (2 * (v - 1)) * (2 * B * (k + 1)) ^ (2 * (k + 1 - v))
            ≤ (2 * S) ^ (2 * (v - 1)) * (2 * S) ^ (2 * (k + 1 - v)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (2 * S) ^ (2 * k) := by
              rw [← pow_add, show 2 * (v - 1) + 2 * (k + 1 - v) = 2 * k by omega]
      calc ((Finset.univ.filter fun u : Fin (2 * k + 1) → Fin n ↦
              IsClosedEvenWalk u ∧ (Finset.univ.image u).card = v).card : ℝ) *
            ((2 * sigmaSq) ^ (v - 1) * (2 * B) ^ (2 * (k + 1 - v)))
          ≤ ((n : ℝ) ^ v * 4 ^ (2 * k) * (v : ℝ) ^ (2 * (k + 1 - v))) *
              ((2 * sigmaSq) ^ (v - 1) * (2 * B) ^ (2 * (k + 1 - v))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (n : ℝ) * (4 : ℝ) ^ (2 * k) *
              ((2 * sigmaSq * n) ^ (v - 1) * (2 * B * v) ^ (2 * (k + 1 - v))) := by
            rw [hn_split, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ (n : ℝ) * (4 : ℝ) ^ (2 * k) *
              ((2 * √(sigmaSq * n)) ^ (2 * (v - 1)) * (2 * B * (k + 1)) ^ (2 * (k + 1 - v))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul hsig_bd hB_bd (by positivity) (by positivity)) (by positivity)
        _ ≤ (n : ℝ) * (4 : ℝ) ^ (2 * k) * (2 * S) ^ (2 * k) :=
            mul_le_mul_of_nonneg_left hS_pow (by positivity)
        _ = (n : ℝ) * (8 * S) ^ (2 * k) := by
            rw [mul_assoc, ← mul_pow]; ring_nf
    rw [hrew1, hfib]
    calc ∑ v ∈ Finset.Icc 1 (k + 1),
          ((Finset.univ.filter fun u : Fin (2 * k + 1) → Fin n ↦
              IsClosedEvenWalk u ∧ (Finset.univ.image u).card = v).card : ℝ) *
            ((2 * sigmaSq) ^ (v - 1) * (2 * B) ^ (2 * (k + 1 - v)))
        ≤ ∑ _ ∈ Finset.Icc 1 (k + 1), (n : ℝ) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) :=
          Finset.sum_le_sum hv_bd
      _ = n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) := by
          simp [Finset.sum_const, Nat.card_Icc]; ring
  exact hexp ▸ (Finset.sum_le_sum fun u _ ↦ hwalk_le u).trans hsum_walks

end SymmetrizedTraceMoment

/-! ### 4. Non-asymptotic Markov and polynomial operator-norm tail bounds -/

section OperatorNormTail

private lemma measurable_l2_opNorm {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] {M : Ω → Matrix n n ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ M ω i j) :
    Measurable fun ω ↦ ‖M ω‖ := by
  let L : (n → n → ℝ) →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hF_cont : Continuous fun A : n → n → ℝ ↦ ‖L A‖ := L.continuous_of_finiteDimensional.norm
  have hM_meas : Measurable fun ω i j ↦ M ω i j :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hmeas i j
  exact hF_cont.measurable.comp hM_meas

/-- **Non-asymptotic Markov operator-norm tail bound (uncentered)**: for a measurable bounded
symmetric zero-diagonal random matrix `Y : Ω → Matrix (Fin n) (Fin n) ℝ` with independent
upper-triangular entries, entrywise bound `|Y ω i j| ≤ B`, and entrywise variance at most
`sigmaSq`, every positive integer `k` and threshold `t > 0` satisfy
`μ.real {ω | t ≤ ‖Y ω - ∫ ω', Y ω' ∂μ‖} ≤`
`n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) / t ^ (2 * k)`. -/
theorem measureReal_opNorm_sub_integral_ge_le_of_indep_symm_entries
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : 0 < k) {Y : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ Y ω i j) (hsymm : ∀ ω, (Y ω).IsSymm)
    (hdiag : ∀ ω i, Y ω i i = 0)
    (hindep : iIndepFun (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ fun ω ↦ Y ω p.val.1 p.val.2) μ)
    {sigmaSq B t : ℝ} (hbound : ∀ ω i j, |Y ω i j| ≤ B)
    (hvar : ∀ i j, ∫ ω, (Y ω i j - ∫ ω', Y ω' i j ∂μ) ^ 2 ∂μ ≤ sigmaSq) (ht : 0 < t) :
    μ.real {ω | t ≤ ‖Y ω - ∫ ω', Y ω' ∂μ‖} ≤
      n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) / t ^ (2 * k) := by
  have hbound' (ω : Ω) (i j : Fin n) : |Y ω i j| ≤ max B 0 := (hbound ω i j).trans (le_max_left B 0)
  obtain ⟨_, hcoord, hsym_iff⟩ := integral_matrix_eq_sum_single (μ := μ) hmeas hbound'
  set A : Matrix (Fin n) (Fin n) ℝ := ∫ ω', Y ω' ∂μ
  have hAsymm : A.IsSymm := hsym_iff.mpr fun i j ↦
    integral_congr_ae (ae_of_all _ fun ω ↦ (congrFun (congrFun (hsymm ω) i) j).symm)
  let M : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ Y ω - A
  have hM_symm (ω : Ω) : (M ω).IsSymm := by
    simp only [M, Matrix.IsSymm, Matrix.transpose_sub]; rw [hsymm ω, hAsymm]
  have hM_meas (i j : Fin n) : Measurable fun ω ↦ M ω i j := (hmeas i j).sub measurable_const
  have hM_bd (ω : Ω) (i j : Fin n) : |M ω i j| ≤ 2 * max B 0 := by
    have hAij : |A i j| ≤ max B 0 := by
      rw [hcoord i j]
      have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω' ↦ Y ω' i j)
        (ae_of_all _ fun ω' ↦ by simpa only [Real.norm_eq_abs] using hbound' ω' i j)
      simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
        mul_one] using hb
    have hsub : |M ω i j| ≤ |Y ω i j| + |A i j| := by
      simpa only [M, Matrix.sub_apply] using abs_sub (Y ω i j) (A i j)
    linarith [hbound' ω i j]
  have htr_int : Integrable (fun ω ↦ (M ω ^ (2 * k)).trace) μ :=
    integrable_trace_pow_of_bound hM_meas hM_bd (2 * k)
  have hnorm_meas : Measurable fun ω ↦ ‖M ω‖ ^ (2 * k) :=
    (measurable_l2_opNorm hM_meas).pow_const (2 * k)
  have hnorm_le (ω : Ω) : ‖M ω‖ ^ (2 * k) ≤ (M ω ^ (2 * k)).trace :=
    (hM_symm ω).l2_opNorm_pow_two_mul_le_trace hk
  have hnorm_int : Integrable (fun ω ↦ ‖M ω‖ ^ (2 * k)) μ :=
    htr_int.mono' hnorm_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hnorm_le ω)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ pow_nonneg (norm_nonneg (M ω)) (2 * k)) hnorm_int (t ^ (2 * k))
  have hset_eq : {ω | t ≤ ‖M ω‖} = {ω | t ^ (2 * k) ≤ ‖M ω‖ ^ (2 * k)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact (pow_le_pow_iff_left₀ ht.le (norm_nonneg _) (by omega : 2 * k ≠ 0)).symm
  change μ.real {ω | t ≤ ‖M ω‖} ≤ _
  rw [le_div_iff₀ (pow_pos ht (2 * k)), mul_comm, hset_eq]
  calc t ^ (2 * k) * μ.real {ω | t ^ (2 * k) ≤ ‖M ω‖ ^ (2 * k)}
      ≤ ∫ ω, ‖M ω‖ ^ (2 * k) ∂μ := hmarkov
    _ ≤ ∫ ω, (M ω ^ (2 * k)).trace ∂μ := integral_mono hnorm_int htr_int hnorm_le
    _ ≤ ∫ p : Ω × Ω, ((Y p.1 - Y p.2) ^ (2 * k)).trace ∂(μ.prod μ) :=
        integral_trace_pow_two_mul_sub_integral_le hmeas hsymm hbound k
    _ ≤ n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) :=
        integral_trace_pow_two_mul_symmetrized_le hmeas hsymm hdiag hindep hbound hvar

/-- **Non-asymptotic Markov operator-norm tail bound (centered)**: for a centered symmetric
zero-diagonal random matrix `Δ : Ω → Matrix (Fin n) (Fin n) ℝ` with independent upper-triangular
entries bounded by `B` and second moments at most `sigmaSq`,
`μ.real {ω | t ≤ ‖Δ ω‖} ≤`
`n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) / t ^ (2 * k)`. -/
theorem measureReal_opNorm_ge_le_of_indep_symm_entries
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : 0 < k) {Δ : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ Δ ω i j) (hsymm : ∀ ω, (Δ ω).IsSymm)
    (hdiag : ∀ ω i, Δ ω i i = 0)
    (hindep : iIndepFun (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ fun ω ↦ Δ ω p.val.1 p.val.2) μ)
    (hmean : ∀ i j, ∫ ω, Δ ω i j ∂μ = 0)
    {sigmaSq B t : ℝ} (hbound : ∀ ω i j, |Δ ω i j| ≤ B)
    (hvar : ∀ i j, ∫ ω, Δ ω i j ^ 2 ∂μ ≤ sigmaSq) (ht : 0 < t) :
    μ.real {ω | t ≤ ‖Δ ω‖} ≤
      n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) / t ^ (2 * k) := by
  have hbound' (ω : Ω) (i j : Fin n) : |Δ ω i j| ≤ max B 0 := (hbound ω i j).trans (le_max_left B 0)
  obtain ⟨_, hcoord, _⟩ := integral_matrix_eq_sum_single (μ := μ) hmeas hbound'
  have hA0 : ∫ ω', Δ ω' ∂μ = 0 := by ext i j; simp [hcoord i j, hmean i j]
  have hvar' (i j : Fin n) : ∫ ω, (Δ ω i j - ∫ ω', Δ ω' i j ∂μ) ^ 2 ∂μ ≤ sigmaSq := by
    simpa [hmean i j] using hvar i j
  simpa only [hA0, sub_zero] using
    measureReal_opNorm_sub_integral_ge_le_of_indep_symm_entries hk hmeas hsymm hdiag hindep
      hbound hvar' ht

universe u in
/-- **Polynomial-tail operator-norm bound (uncentered)**: there exist universal constants `C, c > 0`
such that for every symmetric zero-diagonal `n × n` random matrix `Y` with independent
upper-triangular entries bounded by `B` and entrywise variance at most `sigmaSq`, whenever `0 < t`
and `C * (√(sigmaSq * n) + B * Real.log n) ≤ t`,
`μ.real {ω | t ≤ ‖Y ω - ∫ ω', Y ω' ∂μ‖} ≤ (n : ℝ) ^ (-c)`. -/
theorem exists_const_measureReal_opNorm_sub_integral_ge_le_rpow :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ} {Y : Ω → Matrix (Fin n) (Fin n) ℝ},
        (∀ i j, Measurable fun ω ↦ Y ω i j) →
        (∀ ω, (Y ω).IsSymm) →
        (∀ ω i, Y ω i i = 0) →
        iIndepFun (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ fun ω ↦ Y ω p.val.1 p.val.2) μ →
        ∀ {sigmaSq B t : ℝ},
          (∀ ω i j, |Y ω i j| ≤ B) →
          (∀ i j, ∫ ω, (Y ω i j - ∫ ω', Y ω' i j ∂μ) ^ 2 ∂μ ≤ sigmaSq) →
          0 < t → C * (√(sigmaSq * n) + B * Real.log n) ≤ t →
          μ.real {ω | t ≤ ‖Y ω - ∫ ω', Y ω' ∂μ‖} ≤ (n : ℝ) ^ (-c) := by
  refine ⟨360, 2, by norm_num, by norm_num,
    fun {Ω} _ {μ} _ {n} {Y} hmeas hsymm hdiag hindep {sigmaSq B t} hbound hvar ht ht_ge ↦ ?_⟩
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this
    have hset : {ω | t ≤ ‖Y ω - ∫ ω', Y ω' ∂μ‖} = ∅ := by
      ext ω; simp [Subsingleton.elim (Y ω - ∫ ω', Y ω' ∂μ) 0, ht.not_ge]
    simp [hset]
  · have hle : μ.real {ω | t ≤ ‖Y ω - ∫ ω', Y ω' ∂μ‖} ≤ 1 := by
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using
        measureReal_mono (μ := μ) (Set.subset_univ {ω | t ≤ ‖Y ω - ∫ ω', Y ω' ∂μ‖})
    simp [hle]
  · have hn_pos : (0 : ℝ) < n := by positivity
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlog_ge : (1 : ℝ) / 2 < Real.log n := by
      have h2 := Real.log_two_gt_d9
      have hle : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn_ge2
      linarith
    let k : ℕ := Nat.ceil (Real.log n)
    have hk_pos : 0 < k := Nat.ceil_pos.mpr (by linarith)
    have hk_ge : Real.log n ≤ k := Nat.le_ceil (Real.log n)
    have hk1_le_log : (k : ℝ) + 1 ≤ 5 * Real.log n := by
      have hlt : (k : ℝ) < Real.log n + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hk1_le_n : (k : ℝ) + 1 ≤ n := by
      have hle_n1 : Real.log n ≤ ((n - 1 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos hn_pos
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hk_le : k ≤ n - 1 := Nat.ceil_le.mpr hle_n1
      exact_mod_cast (by omega : k + 1 ≤ n)
    have hω₀ : Nonempty Ω := by_contra fun h ↦ by
      have hu : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ h ⟨x⟩
      have h1 := IsProbabilityMeasure.measure_univ (μ := μ)
      rw [hu, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨ω₀⟩ := hω₀
    have hB : 0 ≤ B := (abs_nonneg _).trans (hbound ω₀ ⟨0, by omega⟩ ⟨0, by omega⟩)
    have hmarkov := measureReal_opNorm_sub_integral_ge_le_of_indep_symm_entries
      (n := n) hk_pos hmeas hsymm hdiag hindep hbound hvar ht
    have hnum_le : 8 * (√(sigmaSq * n) + B * ((k : ℝ) + 1)) ≤ t / 9 := by
      have h1 : B * ((k : ℝ) + 1) ≤ B * (5 * Real.log n) := mul_le_mul_of_nonneg_left hk1_le_log hB
      have h2 : √(sigmaSq * n) ≤ 5 * √(sigmaSq * n) := by linarith [Real.sqrt_nonneg (sigmaSq * n)]
      linarith
    have hpow_le : (8 * (√(sigmaSq * n) + B * ((k : ℝ) + 1))) ^ (2 * k) ≤ (t / 9) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) hnum_le _
    have hexp9 : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 < 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 2) he2.le
    calc μ.real {ω | t ≤ ‖Y ω - ∫ ω', Y ω' ∂μ‖}
        ≤ n * (k + 1) * (8 * (√(sigmaSq * n) + B * (k + 1))) ^ (2 * k) / t ^ (2 * k) := hmarkov
      _ ≤ (n : ℝ) * n * (t / 9) ^ (2 * k) / t ^ (2 * k) := by
          gcongr
      _ = (n : ℝ) ^ 2 * (1 / 9 : ℝ) ^ (2 * k) := by
          rw [div_pow]; field_simp [ht.ne']; rw [← mul_pow]; norm_num
      _ ≤ (n : ℝ) ^ 2 * (Real.exp (-2)) ^ (2 * k) := by
          gcongr
      _ = (n : ℝ) ^ 2 * Real.exp (-4 * (k : ℝ)) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring_nf
      _ ≤ (n : ℝ) ^ 2 * Real.exp (-4 * Real.log n) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
      _ = (n : ℝ) ^ (-2 : ℝ) := by
          rw [show (-4 * Real.log n) = Real.log n * (-4 : ℝ) by ring, ← Real.rpow_def_of_pos hn_pos,
            ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
          norm_num

universe u in
/-- **Polynomial-tail operator-norm bound (centered)**: there exist universal constants `C, c > 0`
such that for every centered symmetric zero-diagonal `n × n` random matrix `Δ` with independent
upper-triangular entries bounded by `B` and second moments at most `sigmaSq`, whenever `0 < t` and
`C * (√(sigmaSq * n) + B * Real.log n) ≤ t`, `μ.real {ω | t ≤ ‖Δ ω‖} ≤ (n : ℝ) ^ (-c)`. -/
theorem exists_const_measureReal_opNorm_ge_le_rpow :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ} {Δ : Ω → Matrix (Fin n) (Fin n) ℝ},
        (∀ i j, Measurable fun ω ↦ Δ ω i j) →
        (∀ ω, (Δ ω).IsSymm) →
        (∀ ω i, Δ ω i i = 0) →
        iIndepFun (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ fun ω ↦ Δ ω p.val.1 p.val.2) μ →
        (∀ i j, ∫ ω, Δ ω i j ∂μ = 0) →
        ∀ {sigmaSq B t : ℝ},
          (∀ ω i j, |Δ ω i j| ≤ B) →
          (∀ i j, ∫ ω, Δ ω i j ^ 2 ∂μ ≤ sigmaSq) →
          0 < t → C * (√(sigmaSq * n) + B * Real.log n) ≤ t →
          μ.real {ω | t ≤ ‖Δ ω‖} ≤ (n : ℝ) ^ (-c) := by
  obtain ⟨C, c, hC, hc, hmain⟩ := exists_const_measureReal_opNorm_sub_integral_ge_le_rpow.{u}
  refine ⟨C, c, hC, hc,
    fun {Ω} _ {μ} _ {n} {Δ} hmeas hsymm hdiag hindep hmean {sigmaSq B t} hbound hvar ht ht_ge ↦ ?_⟩
  have hbound' (ω : Ω) (i j : _) : |Δ ω i j| ≤ max B 0 := (hbound ω i j).trans (le_max_left B 0)
  obtain ⟨_, hcoord, _⟩ := integral_matrix_eq_sum_single (μ := μ) hmeas hbound'
  have hA0 : ∫ ω', Δ ω' ∂μ = 0 := by ext i j; simp [hcoord i j, hmean i j]
  have hvar' (i j : _) : ∫ ω, (Δ ω i j - ∫ ω', Δ ω' i j ∂μ) ^ 2 ∂μ ≤ sigmaSq := by
    simpa [hmean i j] using hvar i j
  simpa only [hA0, sub_zero] using hmain hmeas hsymm hdiag hindep hbound hvar' ht ht_ge

end OperatorNormTail

/-! ### 5. Concrete `Fin 2` Rademacher witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 2`: a symmetric zero-diagonal matrix with independent
Rademacher off-diagonal entries satisfies every hypothesis of
`measureReal_opNorm_ge_le_of_indep_symm_entries` and
`exists_const_measureReal_opNorm_ge_le_rpow` with `sigmaSq = 1` and `B = 1`, attains operator norm
`1` almost surely under `TauCeti.Probability.rademacherMeasure`, and satisfies the Markov tail
bound. -/
theorem exists_rademacher_symm_opNorm_tail_witness_fin_two :
    ∃ Δ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, Measurable fun x ↦ Δ x i j) ∧
      (∀ x, (Δ x).IsSymm) ∧
      (∀ x i, Δ x i i = 0) ∧
      iIndepFun (fun p : {p : Fin 2 × Fin 2 // p.1 < p.2} ↦ fun x ↦ Δ x p.val.1 p.val.2)
        TauCeti.Probability.rademacherMeasure ∧
      (∀ i j, ∫ x, Δ x i j ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      (∀ x i j, |Δ x i j| ≤ 1) ∧
      (∀ i j, ∫ x, Δ x i j ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤ 1) ∧
      TauCeti.Probability.rademacherMeasure.real {x | 1 ≤ ‖Δ x‖} = 1 ∧
      ∀ {k : ℕ}, 0 < k → ∀ {t : ℝ}, 0 < t →
        TauCeti.Probability.rademacherMeasure.real {x | t ≤ ‖Δ x‖} ≤
          (2 : ℝ) * (k + 1) * (8 * (√((1 : ℝ) * 2) + 1 * (k + 1))) ^ (2 * k) / t ^ (2 * k) := by
  let ε₀ : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  let Δ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ Matrix.of fun i j ↦ if i = j then 0 else ε₀ x
  have hmeas : ∀ i j, Measurable fun x ↦ Δ x i j := fun i j ↦ by
    by_cases hij : i = j
    · simp [Δ, hij]
    · simp only [Δ, Matrix.of_apply, hij, ↓reduceIte]
      exact (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hsymm : ∀ x, (Δ x).IsSymm := fun x ↦ by
    ext i j; simp only [Δ, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  have hdiag : ∀ x i, Δ x i i = 0 := fun x i ↦ by simp [Δ]
  have hindep :
      iIndepFun (fun p : {p : Fin 2 × Fin 2 // p.1 < p.2} ↦ fun x ↦ Δ x p.val.1 p.val.2)
        TauCeti.Probability.rademacherMeasure := by
    have hsub : Subsingleton {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨fun a b ↦ Subtype.ext (by
      rcases a with ⟨⟨a1, a2⟩, ha⟩; rcases b with ⟨⟨b1, b2⟩, hb⟩
      change a1.val < a2.val at ha; change b1.val < b2.val at hb
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        first | rfl | omega)⟩
    rw [iIndepFun_iff]
    intro s f' _
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hs : s = {a} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ha, fun b _ ↦ Subsingleton.elim b a⟩
      simp [hs]
  have hmean : ∀ i j, ∫ x, Δ x i j ∂TauCeti.Probability.rademacherMeasure = 0 := fun i j ↦ by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    by_cases hij : i = j <;> simp [Δ, ε₀, hij]
  have hbound : ∀ x i j, |Δ x i j| ≤ 1 := fun x i j ↦ by
    by_cases hij : i = j
    · simp [Δ, hij]
    · simp only [Δ, Matrix.of_apply, hij, ↓reduceIte, ε₀]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hvar : ∀ i j, ∫ x, Δ x i j ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤ 1 := fun i j ↦ by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    by_cases hij : i = j <;> norm_num [Δ, ε₀, hij]
  have hnorm_eq (x : ℝ) : ‖Δ x‖ = |ε₀ x| := by
    have hmul : (Δ x)ᴴ * Δ x = Matrix.diagonal (fun _ : Fin 2 ↦ ε₀ x ^ 2) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Δ, Matrix.mul_apply, Fin.sum_univ_two, sq]
    have hsq : ‖Δ x‖ * ‖Δ x‖ = |ε₀ x| * |ε₀ x| := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul, Matrix.l2_opNorm_diagonal, Pi.norm_def]
      simp only [Finset.sup_const (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty),
        coe_nnNorm, Real.norm_eq_abs, sq, abs_mul_self]
      rw [← sq, ← sq, sq_abs]
    nlinarith [norm_nonneg (Δ x), abs_nonneg (ε₀ x)]
  have hae : TauCeti.Probability.rademacherMeasure.real {x | 1 ≤ ‖Δ x‖} = 1 := by
    have hsub : {(-1 : ℝ), 1} ⊆ {x | 1 ≤ ‖Δ x‖} := by
      intro x hx; rcases hx with rfl | rfl <;> simp [hnorm_eq, ε₀]
    have h1 : (1 : ℝ) ≤ TauCeti.Probability.rademacherMeasure.real {x | 1 ≤ ‖Δ x‖} := by
      have hm := measureReal_mono (μ := TauCeti.Probability.rademacherMeasure) hsub
      have hpair : TauCeti.Probability.rademacherMeasure.real {(-1 : ℝ), 1} = 1 := by
        rw [measureReal_def, Set.insert_eq,
          measure_union (by norm_num) (MeasurableSet.singleton 1)]
        simp [TauCeti.Probability.rademacherMeasure_singleton, ENNReal.inv_two_add_inv_two]
      linarith
    have h2 : TauCeti.Probability.rademacherMeasure.real {x | 1 ≤ ‖Δ x‖} ≤ 1 := by
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using
        measureReal_mono (μ := TauCeti.Probability.rademacherMeasure) (Set.subset_univ _)
    linarith
  exact ⟨Δ, hmeas, hsymm, hdiag, hindep, hmean, hbound, hvar, hae,
    fun {k} hk {t} ht ↦ measureReal_opNorm_ge_le_of_indep_symm_entries hk hmeas hsymm hdiag hindep
      hmean hbound hvar ht⟩

end Witness

end ProbabilityTheory
