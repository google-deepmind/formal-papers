module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Algebra.Order.BigOperators.Majorization

import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular Value Tuples, Spectral Entropy, and Spectral Concentration

For a finite matrix $A \in M_{m \times n}(\mathbb{K})$ over `[RCLike 𝕜]` ($\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$), this module develops:

1. **Ordered finite singular value tuples (`Matrix.singularValuesFin`)**: the first
   $\min(|m|, |n|)$ singular values $\sigma_0(A) \ge \dots \ge \sigma_{d - 1}(A) \ge 0$, with
   Frobenius sum-of-squares (`‖A‖_F^2`), operator-norm (`σ_0(A) = ‖A‖_op`), unitary/adjoint
   invariance, and PSD `eigenvalues₀` specialization.
2. **Normalized spectral weights (`Matrix.spectralWeights`)**: probability weights
   $p_i(A) = \sigma_i(A)^2 / \sum_j \sigma_j(A)^2$, with simplex, antitonicity, unitary/scaling
   invariance, and rank-one / `Matrix.vecMulVec` characterizations.
3. **Spectral entropy (`Matrix.spectralEntropy`)**: $H(A) = \sum_i \mathrm{negMulLog}(p_i(A))$,
   vanishing iff `A.rank ≤ 1`, bounds $H(A) \le \log(\mathrm{rank}(A)) \le \log \min(|m|, |n|)$
   with equality characterizations, invariances, and Schur-concavity (`TauCeti.Majorizes`).
4. **Spectral concentration & min-entropy (`Matrix.spectralConcentration`,
   `Matrix.spectralMinEntropy`)**: $C(A) = p_0(A) = \|A\|_{\mathrm{op}}^2 / \|A\|_{\mathrm{F}}^2$,
   bounds $1 / \mathrm{rank}(A) \le C(A) \le 1$, PSD trace formula, $H_\infty(A) = -\log C(A)$, and
   two-sided entropy-concentration bounds.
5. **Concrete `Fin 2` witnesses**: rank-1 outer product, scaled identity, orthogonal matrix,
   unequal diagonal, non-diagonal PSD, and strict Schur-concavity witnesses.

## References

* Ronald Katende, *A Unified Matrix-Spectral Framework for Stability and Interpretability in
  Deep Learning*, arXiv:2602.01136 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Ordered Finite Singular Value Tuple -/

section SingularValuesFin

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Ordered finite tuple of the first `min (Fintype.card m) (Fintype.card n)` singular values
of `A : Matrix m n 𝕜`. -/
def singularValuesFin (A : Matrix m n 𝕜) : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ :=
  let _ := Classical.decEq n; fun i ↦ A.toEuclideanLin.singularValues (i : ℕ)

private lemma toEuclideanLin_singularValues_congr {d₁ d₂ : DecidableEq n} (A : Matrix m n 𝕜) :
    (let _ := d₁; A.toEuclideanLin.singularValues) =
      (let _ := d₂; A.toEuclideanLin.singularValues) := by cases Subsingleton.elim d₁ d₂; rfl

/-- Definitional expansion of `Matrix.singularValuesFin` via `Matrix.toEuclideanLin`. -/
theorem singularValuesFin_def [DecidableEq n] (A : Matrix m n 𝕜) :
    A.singularValuesFin =
      fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        A.toEuclideanLin.singularValues (i : ℕ) := by
  unfold singularValuesFin; ext i
  exact congrFun (congrArg DFunLike.coe (toEuclideanLin_singularValues_congr A)) (i : ℕ)

/-- Entrywise evaluation of `Matrix.singularValuesFin` via `Matrix.toEuclideanLin`. -/
theorem singularValuesFin_apply [DecidableEq n] (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    A.singularValuesFin i = A.toEuclideanLin.singularValues (i : ℕ) := by rw [singularValuesFin_def]

/-- Every entry of `Matrix.singularValuesFin` is nonnegative. -/
theorem singularValuesFin_nonneg (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) : 0 ≤ A.singularValuesFin i := by
  classical
  rw [singularValuesFin_apply]; exact A.toEuclideanLin.singularValues_nonneg i

/-- `Matrix.singularValuesFin` lists singular values in nonincreasing (antitone) order. -/
theorem singularValuesFin_antitone (A : Matrix m n 𝕜) : Antitone A.singularValuesFin := by
  classical
  rw [singularValuesFin_def]; exact fun _ _ hij ↦ A.toEuclideanLin.singularValues_antitone hij

/-- All singular values of the zero matrix vanish. -/
@[simp, grind =]
theorem singularValuesFin_zero : (0 : Matrix m n 𝕜).singularValuesFin = 0 := by
  classical
  ext i; simp [singularValuesFin_apply]

/-- Scaling a matrix by `c : 𝕜` scales its singular values by `‖c‖`. -/
theorem singularValuesFin_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    (c • A).singularValuesFin = fun i ↦ ‖c‖ * A.singularValuesFin i := by
  classical
  ext i; rw [singularValuesFin_apply, singularValuesFin_apply, map_smul,
    LinearMap.singularValues_smul, smul_apply, smul_eq_mul]

/-- Scaling a matrix by a real scalar `c : ℝ` scales its singular values by `|c|`. -/
theorem singularValuesFin_real_smul (c : ℝ) (A : Matrix m n 𝕜) :
    (c • A).singularValuesFin = fun i ↦ |c| * A.singularValuesFin i := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c A, singularValuesFin_smul]
  simp only [RCLike.norm_ofReal]

private lemma rank_le_min_card (A : Matrix m n 𝕜) :
    A.rank ≤ min (Fintype.card m) (Fintype.card n) :=
  le_min A.rank_le_card_height A.rank_le_card_width

/-- A singular value `A.singularValuesFin i` is strictly positive iff `(i : ℕ) < A.rank`. -/
theorem singularValuesFin_pos_iff_lt_rank (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    0 < A.singularValuesFin i ↔ (i : ℕ) < A.rank := by
  classical
  rw [singularValuesFin_apply, LinearMap.singularValues_pos_iff_lt_finrank_range,
    Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- A singular value `A.singularValuesFin i` vanishes iff `A.rank ≤ (i : ℕ)`. -/
theorem singularValuesFin_eq_zero_iff_rank_le (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    A.singularValuesFin i = 0 ↔ A.rank ≤ (i : ℕ) := by
  classical
  rw [singularValuesFin_apply, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- Matrix rank equals the number of strictly positive entries of `Matrix.singularValuesFin`. -/
theorem rank_eq_card_pos_singularValuesFin (A : Matrix m n 𝕜) :
    A.rank = #{i : Fin (min (Fintype.card m) (Fintype.card n)) | 0 < A.singularValuesFin i} := by
  classical
  simp_rw [singularValuesFin_pos_iff_lt_rank]
  have hbij :
      (Finset.univ.filter fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦ (i : ℕ) < A.rank) =
        Finset.univ.map (Fin.castLEEmb (rank_le_min_card A)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma sum_singularValuesFin_comp_eq_sum_card (A : Matrix m n 𝕜) [DecidableEq n]
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : Fin (min (Fintype.card m) (Fintype.card n)), f (A.singularValuesFin i) =
      ∑ i : Fin (Fintype.card n), f (A.toEuclideanLin.singularValues i) := by
  classical
  have hle : min (Fintype.card m) (Fintype.card n) ≤ Fintype.card n := min_le_right _ _
  have h1 : ∑ i : Fin (min (Fintype.card m) (Fintype.card n)), f (A.singularValuesFin i) =
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb hle), f (A.toEuclideanLin.singularValues i) := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by rw [singularValuesFin_apply]; rfl
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hj_ge : min (Fintype.card m) (Fintype.card n) ≤ (j : ℕ) := by
    by_contra hlt
    exact hj (Finset.mem_map.mpr ⟨⟨j, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  have hzero : A.toEuclideanLin.singularValues j = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (rank_le_min_card A).trans hj_ge
  rw [hzero, hf0]

/-- The sum of squares of `Matrix.singularValuesFin` equals `RCLike.re (Aᴴ * A).trace`. -/
theorem sum_sq_singularValuesFin_eq_re_trace_conjTranspose_mul (A : Matrix m n 𝕜) :
    ∑ i, A.singularValuesFin i ^ 2 = RCLike.re (Aᴴ * A).trace := by
  classical
  rw [sum_singularValuesFin_comp_eq_sum_card A (fun s ↦ s ^ 2) (by simp)]
  have hG : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have htr : RCLike.re (Aᴴ * A).trace = ∑ i : Fin (Fintype.card n), hG.eigenvalues₀ i := by
    rw [hG.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
      fun i ↦ (hG.eigenvalues_apply_equivOfCardEq i).symm).symm
  rw [htr]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm :
      (Aᴴ * A).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) Aᴴ A
  rw [A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace i]
  exact (congrFun (LinearMap.IsSymmetric.eigenvalues_congr hsymm
    (isSymmetric_toEuclideanLin_iff.mpr hG) A.toEuclideanLin.isSymmetric_adjoint_comp_self
    finrank_euclideanSpace) i).symm

/-- The sum of squares of `Matrix.singularValuesFin` equals `∑ a, ∑ b, ‖A a b‖ ^ 2`. -/
theorem sum_sq_singularValuesFin_eq_sum_norm_sq (A : Matrix m n 𝕜) :
    ∑ i, A.singularValuesFin i ^ 2 = ∑ a : m, ∑ b : n, ‖A a b‖ ^ 2 := by
  rw [sum_sq_singularValuesFin_eq_re_trace_conjTranspose_mul]
  have htr : (Aᴴ * A).trace = ∑ b : n, ∑ a : m, ((‖A a b‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [htr, map_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp only [map_sum, RCLike.ofReal_re]

/-- The sum of squares of `Matrix.singularValuesFin` equals `RCLike.re (A * Aᴴ).trace`. -/
theorem sum_sq_singularValuesFin_eq_re_trace_mul_conjTranspose (A : Matrix m n 𝕜) :
    ∑ i, A.singularValuesFin i ^ 2 = RCLike.re (A * Aᴴ).trace := by
  rw [Matrix.trace_mul_comm A Aᴴ, sum_sq_singularValuesFin_eq_re_trace_conjTranspose_mul]

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `∑ i, A.singularValuesFin i ^ 2 = ‖A‖ ^ 2`. -/
theorem sum_sq_singularValuesFin_eq_frobenius_norm_sq (A : Matrix m n 𝕜) :
    ∑ i, A.singularValuesFin i ^ 2 = ‖A‖ ^ 2 := by
  rw [sum_sq_singularValuesFin_eq_re_trace_conjTranspose_mul,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- All entries of `Matrix.singularValuesFin A` vanish if and only if `A = 0`. -/
@[simp]
theorem singularValuesFin_eq_zero_iff (A : Matrix m n 𝕜) : A.singularValuesFin = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ singularValuesFin_zero⟩
  have hsum : ∑ a : m, ∑ b : n, ‖A a b‖ ^ 2 = 0 := by
    rw [← sum_sq_singularValuesFin_eq_sum_norm_sq, h]; simp
  ext a b
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ sq_nonneg ‖A x y‖).mp hsum a (Finset.mem_univ a)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg ‖A a y‖).mp ha b
    (Finset.mem_univ b)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb)

omit [Fintype m] [Fintype n] in
private lemma rank_pos_of_ne_zero [Finite n] {A : Matrix m n 𝕜} (hA : A ≠ 0) : 0 < A.rank :=
  Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hA)

private lemma min_card_pos_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    0 < min (Fintype.card m) (Fintype.card n) := by
  by_contra hle; have h0 : Fintype.card m = 0 ∨ Fintype.card n = 0 := by omega
  apply hA; ext a b; rcases h0 with hm | hn
  · exact (Fintype.card_eq_zero_iff.mp hm).elim a
  · exact (Fintype.card_eq_zero_iff.mp hn).elim b

open scoped Matrix.Norms.L2Operator in
/-- When `0 < min (Fintype.card m) (Fintype.card n)`, `A.singularValuesFin ⟨0, hmn⟩ = ‖A‖`. -/
theorem singularValuesFin_zero_eq_l2_opNorm [DecidableEq n]
    (hmn : 0 < min (Fintype.card m) (Fintype.card n)) (A : Matrix m n 𝕜) :
    A.singularValuesFin ⟨0, hmn⟩ = ‖A‖ := by
  rw [singularValuesFin_apply, Matrix.l2_opNorm_def]
  exact A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero.symm

open scoped Matrix.Norms.L2Operator in
/-- `‖A‖ ^ 2 ≤ ∑ i, A.singularValuesFin i ^ 2` under `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_sq_le_sum_sq_singularValuesFin [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 ≤ ∑ i, A.singularValuesFin i ^ 2 := by
  by_cases hmn : 0 < min (Fintype.card m) (Fintype.card n)
  · rw [← singularValuesFin_zero_eq_l2_opNorm hmn A]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ (⟨0, hmn⟩ : Fin (min (Fintype.card m) (Fintype.card n))))
  · simp [not_ne_iff.mp fun h ↦ hmn (min_card_pos_of_ne_zero h)]

/-- Entrywise conjugate-transpose invariance of `Matrix.singularValuesFin`. -/
theorem singularValuesFin_conjTranspose_apply (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card n) (Fintype.card m))) :
    Aᴴ.singularValuesFin i = A.singularValuesFin (finCongr (min_comm _ _) i) := by
  classical
  rw [singularValuesFin_apply, singularValuesFin_apply, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]; rfl

/-- Functional conjugate-transpose invariance of `Matrix.singularValuesFin`. -/
theorem singularValuesFin_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.singularValuesFin = A.singularValuesFin ∘ finCongr (min_comm _ _) := by
  ext i; exact singularValuesFin_conjTranspose_apply A i

/-- Left multiplication by a unitary matrix preserves `Matrix.singularValuesFin`. -/
theorem singularValuesFin_unitary_mul [DecidableEq m]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * A).singularValuesFin = A.singularValuesFin := by
  classical
  ext i; simp only [singularValuesFin_apply, singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.singularValuesFin`. -/
theorem singularValuesFin_mul_unitary [DecidableEq n]
    (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    (A * (V : Matrix n n 𝕜)).singularValuesFin = A.singularValuesFin := by
  ext i; simp only [singularValuesFin_apply, singularValues_toEuclideanLin_mul_unitary]

/-- Singular values of a diagonal matrix with permuted antitone moduli. -/
theorem singularValuesFin_diagonal_perm {k : ℕ} (d : Fin k → 𝕜)
    (π : Fin k ≃ Fin k) (hanti : Antitone fun i ↦ ‖d (π i)‖) :
    (diagonal d).singularValuesFin = (fun i ↦ ‖d (π i)‖) ∘
      finCongr (by simp : min (Fintype.card (Fin k)) (Fintype.card (Fin k)) = k) := by
  ext i; rw [singularValuesFin_apply, toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin k) 𝕜) d π hanti
    (finCongr _ i)

/-- Singular values of a real nonnegative antitone diagonal matrix. -/
theorem singularValuesFin_diagonal_of_antitone {k : ℕ} (d : Fin k → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hanti : Antitone d) :
    (diagonal fun i ↦ (d i : 𝕜)).singularValuesFin =
      d ∘ finCongr (by simp : min (Fintype.card (Fin k)) (Fintype.card (Fin k)) = k) := by
  have hnorm (i : Fin k) : ‖(d i : 𝕜)‖ = d i := by rw [RCLike.norm_ofReal, abs_of_nonneg (hd i)]
  simpa only [Function.comp_def, Equiv.refl_apply, hnorm] using
    singularValuesFin_diagonal_perm (𝕜 := 𝕜) (fun i ↦ (d i : 𝕜)) (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, hnorm] using hanti)

/-! #### Positive-semidefinite square matrix specialization -/

/-- For PSD `H`, `H.singularValuesFin i = hH.isHermitian.eigenvalues₀ (finCongr (min_self _) i)`. -/
theorem PosSemidef.singularValuesFin_apply_eq_eigenvalues₀ [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (i : Fin (min (Fintype.card n) (Fintype.card n))) :
    H.singularValuesFin i =
      hH.isHermitian.eigenvalues₀ (finCongr (min_self (Fintype.card n)) i) := by
  rw [singularValuesFin_apply]
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hb (j : Fin (Fintype.card n)) :
      (LinearMap.adjoint H.toEuclideanLin ∘ₗ H.toEuclideanLin) (b j) =
        ((hH.isHermitian.eigenvalues₀ j ^ 2 : ℝ) : 𝕜) • b j := by
    have h1 : H.toEuclideanLin (b j) = (hH.isHermitian.eigenvalues₀ j : 𝕜) • b j :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace j
    rw [LinearMap.comp_apply, h1, map_smul, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hH.isHermitian.eq, h1, smul_smul, ← RCLike.ofReal_mul, sq]
  have hanti : Antitone fun j : Fin (Fintype.card n) ↦ hH.isHermitian.eigenvalues₀ j ^ 2 :=
    fun _ _ hij ↦ pow_le_pow_left₀ (hH.eigenvalues₀_nonneg _)
      (hH.isHermitian.eigenvalues₀_antitone hij) 2
  have hsq := H.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hb
    (finCongr (min_self (Fintype.card n)) i)
  exact (sq_eq_sq₀ (H.toEuclideanLin.singularValues_nonneg _)
    (hH.eigenvalues₀_nonneg _)).mp (by simpa using hsq)

/-- For PSD `H`, `H.singularValuesFin = hH.isHermitian.eigenvalues₀ ∘ finCongr (min_self _)`. -/
theorem PosSemidef.singularValuesFin_eq_eigenvalues₀ [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.PosSemidef) :
    H.singularValuesFin = hH.isHermitian.eigenvalues₀ ∘ finCongr (min_self (Fintype.card n)) := by
  ext i; exact hH.singularValuesFin_apply_eq_eigenvalues₀ i

/-- For PSD `H`, `∑ i, H.singularValuesFin i = RCLike.re H.trace`. -/
theorem PosSemidef.sum_singularValuesFin_eq_re_trace {H : Matrix n n 𝕜} (hH : H.PosSemidef) :
    ∑ i, H.singularValuesFin i = RCLike.re H.trace := by
  classical
  rw [hH.singularValuesFin_eq_eigenvalues₀]
  have hsum : ∑ i : Fin (min (Fintype.card n) (Fintype.card n)),
      (hH.isHermitian.eigenvalues₀ ∘ finCongr (min_self (Fintype.card n))) i =
      ∑ i : Fin (Fintype.card n), hH.isHermitian.eigenvalues₀ i :=
    Fintype.sum_equiv (finCongr (min_self (Fintype.card n))) _ _ fun _ ↦ rfl
  rw [hsum, hH.isHermitian.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦
    (hH.isHermitian.eigenvalues_apply_equivOfCardEq i).symm

/-- For PSD `H`, `∑ i, H.singularValuesFin i ^ 2 = RCLike.re (H * H).trace`. -/
theorem PosSemidef.sum_sq_singularValuesFin_eq_re_trace_mul_self {H : Matrix n n 𝕜}
    (hH : H.PosSemidef) : ∑ i, H.singularValuesFin i ^ 2 = RCLike.re (H * H).trace := by
  rw [sum_sq_singularValuesFin_eq_re_trace_conjTranspose_mul, hH.isHermitian.eq]

open scoped Matrix.Norms.L2Operator in
/-- On a nonempty index type, `H.singularValuesFin ⟨0, _⟩ = ‖H‖` for PSD `H`. -/
theorem PosSemidef.singularValuesFin_zero_eq_l2_opNorm [DecidableEq n] [Nonempty n]
    {H : Matrix n n 𝕜} (_hH : H.PosSemidef) :
    H.singularValuesFin ⟨0, by simp [Fintype.card_pos]⟩ = ‖H‖ :=
  Matrix.singularValuesFin_zero_eq_l2_opNorm (by simp [Fintype.card_pos]) H

end SingularValuesFin

/-! ### 2. Normalized Spectral Weights -/

section SpectralWeights

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Normalized squared-singular-value weights `pᵢ(A) = σᵢ(A)^2 / ∑_j σ_j(A)^2` (`0` if `A = 0`). -/
def spectralWeights (A : Matrix m n 𝕜) :
    Fin (min (Fintype.card m) (Fintype.card n)) → ℝ :=
  fun i ↦ A.singularValuesFin i ^ 2 / ∑ j, A.singularValuesFin j ^ 2

/-- Definitional formula for `Matrix.spectralWeights`. -/
theorem spectralWeights_def (A : Matrix m n 𝕜) :
    A.spectralWeights = fun i ↦ A.singularValuesFin i ^ 2 / ∑ j, A.singularValuesFin j ^ 2 :=
  rfl

/-- Pointwise evaluation of `Matrix.spectralWeights`. -/
@[simp, grind =]
theorem spectralWeights_apply (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    A.spectralWeights i = A.singularValuesFin i ^ 2 / ∑ j, A.singularValuesFin j ^ 2 :=
  rfl

/-- Every normalized spectral weight is nonnegative. -/
theorem spectralWeights_nonneg (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) : 0 ≤ A.spectralWeights i :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every normalized spectral weight is at most `1`. -/
theorem spectralWeights_le_one (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) : A.spectralWeights i ≤ 1 := by
  have hsum_nn : 0 ≤ ∑ j, A.singularValuesFin j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hsum_nn.eq_or_lt with h0 | hpos
  · rw [spectralWeights_apply, ← h0, div_zero]; exact zero_le_one
  · rw [spectralWeights_apply, div_le_one hpos]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- The normalized spectral weights are listed in nonincreasing (antitone) order. -/
theorem spectralWeights_antitone (A : Matrix m n 𝕜) : Antitone A.spectralWeights := fun _ _ hij ↦
  div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (A.singularValuesFin_nonneg _) (A.singularValuesFin_antitone hij) 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- All normalized spectral weights of the zero matrix vanish. -/
@[simp, grind =]
theorem spectralWeights_zero : (0 : Matrix m n 𝕜).spectralWeights = 0 := by ext i; simp

private lemma sum_sq_singularValuesFin_pos_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    0 < ∑ i, A.singularValuesFin i ^ 2 := by
  refine (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦ hA ?_
  rw [← singularValuesFin_eq_zero_iff]; ext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    sq_nonneg _).mp h0 i (Finset.mem_univ i))

/-- For any nonzero matrix `A`, the normalized spectral weights sum to `1`. -/
theorem sum_spectralWeights_eq_one {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ∑ i, A.spectralWeights i = 1 := by
  have hpos := sum_sq_singularValuesFin_pos_of_ne_zero hA
  simp_rw [spectralWeights_apply, ← Finset.sum_div]; exact div_self hpos.ne'

/-- `A.spectralWeights` vanishes identically iff `A = 0`. -/
@[simp]
theorem spectralWeights_eq_zero_iff (A : Matrix m n 𝕜) : A.spectralWeights = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ spectralWeights_zero⟩
  by_contra hA; have hsum := sum_spectralWeights_eq_one hA; rw [h] at hsum; simp at hsum

/-- For nonzero `A`, `0 < A.spectralWeights i ↔ (i : ℕ) < A.rank`. -/
theorem spectralWeights_pos_iff {A : Matrix m n 𝕜} (hA : A ≠ 0)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    0 < A.spectralWeights i ↔ (i : ℕ) < A.rank := by
  have hpos := sum_sq_singularValuesFin_pos_of_ne_zero hA
  rw [spectralWeights_apply, div_pos_iff_of_pos_right hpos, sq_pos_iff,
    ← singularValuesFin_pos_iff_lt_rank]
  exact ⟨fun h ↦ (A.singularValuesFin_nonneg i).lt_of_ne' h, ne_of_gt⟩

/-- Nonzero scalar multiplication leaves `Matrix.spectralWeights` invariant. -/
theorem spectralWeights_smul {c : 𝕜} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).spectralWeights = A.spectralWeights := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  ext i; simp only [spectralWeights_apply, singularValuesFin_smul, mul_pow, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc2

/-- Nonzero real scalar multiplication leaves `Matrix.spectralWeights` invariant. -/
theorem spectralWeights_real_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).spectralWeights = A.spectralWeights := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c A]
  exact spectralWeights_smul (RCLike.ofReal_ne_zero.mpr hc) A

/-- Entrywise conjugate-transpose invariance of `Matrix.spectralWeights`. -/
theorem spectralWeights_conjTranspose_apply (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card n) (Fintype.card m))) :
    Aᴴ.spectralWeights i = A.spectralWeights (finCongr (min_comm _ _) i) := by
  rw [spectralWeights_apply, spectralWeights_apply, singularValuesFin_conjTranspose_apply,
    sum_sq_singularValuesFin_eq_re_trace_mul_conjTranspose,
    sum_sq_singularValuesFin_eq_re_trace_conjTranspose_mul, conjTranspose_conjTranspose]

/-- Functional conjugate-transpose invariance of `Matrix.spectralWeights`. -/
theorem spectralWeights_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.spectralWeights = A.spectralWeights ∘ finCongr (min_comm _ _) := by
  ext i; exact spectralWeights_conjTranspose_apply A i

/-- Left multiplication by a unitary matrix preserves `Matrix.spectralWeights`. -/
theorem spectralWeights_unitary_mul [DecidableEq m]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * A).spectralWeights = A.spectralWeights := by
  ext i; simp only [spectralWeights_apply, singularValuesFin_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.spectralWeights`. -/
theorem spectralWeights_mul_unitary [DecidableEq n]
    (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    (A * (V : Matrix n n 𝕜)).spectralWeights = A.spectralWeights := by
  ext i; simp only [spectralWeights_apply, singularValuesFin_mul_unitary]

/-- A matrix has spectral weight `Pi.single 0 1` iff its rank is `1`. -/
theorem spectralWeights_eq_single_zero_iff {A : Matrix m n 𝕜}
    (hmn : 0 < min (Fintype.card m) (Fintype.card n)) :
    A.spectralWeights = Pi.single ⟨0, hmn⟩ 1 ↔ A.rank = 1 := by
  classical
  constructor
  · intro h
    have hne : A ≠ 0 := fun h0 ↦ by have h1 := congrFun h ⟨0, hmn⟩; simp [h0] at h1
    have hpos := sum_sq_singularValuesFin_pos_of_ne_zero hne
    rw [A.rank_eq_card_pos_singularValuesFin]
    refine Finset.card_eq_one.mpr ⟨⟨0, hmn⟩, ?_⟩
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi; by_contra hne0
      have hiw := congrFun h i
      rw [Pi.single_eq_of_ne hne0, spectralWeights_apply, div_eq_zero_iff] at hiw
      exact hiw.elim (fun hsq ↦ hi.ne' (sq_eq_zero_iff.mp hsq)) hpos.ne'
    · rintro rfl
      have h1 := congrFun h ⟨0, hmn⟩
      rw [Pi.single_eq_same, spectralWeights_apply, div_eq_one_iff_eq hpos.ne'] at h1
      exact (A.singularValuesFin_nonneg _).lt_of_ne' fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at h1; exact hpos.ne' h1.symm
  · intro hr
    have hne : A ≠ 0 := fun h0 ↦ by simp [h0] at hr
    have hall : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)), i ≠ ⟨0, hmn⟩ →
        A.spectralWeights i = 0 := fun i hi ↦ by
      have hle : A.rank ≤ (i : ℕ) := by
        rw [hr]; exact Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hi (Fin.ext h0))
      rw [spectralWeights_apply, (A.singularValuesFin_eq_zero_iff_rank_le i).mpr hle,
        zero_pow two_ne_zero, zero_div]
    have hsum := sum_spectralWeights_eq_one hne
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hmn⟩),
      Finset.sum_eq_zero (fun i hi ↦ hall i (Finset.mem_erase.mp hi).1), add_zero] at hsum
    ext i; rcases eq_or_ne i ⟨0, hmn⟩ with rfl | hi
    · simpa using hsum
    · rw [Pi.single_eq_of_ne hi, hall i hi]

omit [Fintype m] [Fintype n] in
/-- Any rank-one outer product `Matrix.vecMulVec u v` with `u ≠ 0` and `v ≠ 0` has rank `1`. -/
theorem rank_vecMulVec_eq_one [Finite n] {u : m → 𝕜} {v : n → 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) :
    (vecMulVec u v).rank = 1 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu; obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
  have hne : vecMulVec u v ≠ 0 := fun h0 ↦ by
    have hab : (vecMulVec u v) a b = 0 := by rw [h0]; rfl
    rw [vecMulVec_apply] at hab; exact (mul_eq_zero.mp hab).elim ha hb
  exact le_antisymm (Matrix.rank_vecMulVec_le u v) (rank_pos_of_ne_zero hne)

/-- Any rank-one outer product `Matrix.vecMulVec u v` (`u ≠ 0`, `v ≠ 0`) has spectral weight `1`
at index `0` and `0` elsewhere. -/
theorem spectralWeights_vecMulVec {u : m → 𝕜} {v : n → 𝕜} (hu : u ≠ 0) (hv : v ≠ 0)
    (hmn : 0 < min (Fintype.card m) (Fintype.card n)) :
    (vecMulVec u v).spectralWeights = Pi.single ⟨0, hmn⟩ 1 :=
  (spectralWeights_eq_single_zero_iff hmn).mpr (rank_vecMulVec_eq_one hu hv)

/-- Pointwise evaluation of `(vecMulVec u v).spectralWeights` for `u ≠ 0` and `v ≠ 0`. -/
theorem spectralWeights_vecMulVec_apply {u : m → 𝕜} {v : n → 𝕜} (hu : u ≠ 0) (hv : v ≠ 0)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    (vecMulVec u v).spectralWeights i = if (i : ℕ) = 0 then 1 else 0 := by
  have hmn : 0 < min (Fintype.card m) (Fintype.card n) := Fin.pos i
  rw [spectralWeights_vecMulVec hu hv hmn]
  by_cases hi : i = ⟨0, hmn⟩
  · subst hi; simp
  · have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0); simp [Pi.single_eq_of_ne hi, hi0]

end SpectralWeights

/-! ### 3. Spectral Entropy and Schur-Concavity -/

section SpectralEntropy

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Spectral entropy $H(A) = \sum_i -p_i(A) \log p_i(A)$ of the normalized squared-singular-value
weights of `A : Matrix m n 𝕜`. -/
def spectralEntropy (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, Real.negMulLog (A.spectralWeights i)

/-- Definitional expansion of `Matrix.spectralEntropy`. -/
theorem spectralEntropy_def (A : Matrix m n 𝕜) :
    A.spectralEntropy = ∑ i, Real.negMulLog (A.spectralWeights i) := rfl

/-- The spectral entropy of the zero matrix vanishes. -/
@[simp, grind =]
theorem spectralEntropy_zero : (0 : Matrix m n 𝕜).spectralEntropy = 0 := by
  simp [spectralEntropy_def]

/-- Spectral entropy is nonnegative for every matrix `A`. -/
theorem spectralEntropy_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.spectralEntropy :=
  Finset.sum_nonneg fun i _ ↦
    Real.negMulLog_nonneg (A.spectralWeights_nonneg i) (A.spectralWeights_le_one i)

private noncomputable def rankSupport (A : Matrix m n 𝕜) :
    Finset (Fin (min (Fintype.card m) (Fintype.card n))) :=
  Finset.univ.filter fun i ↦ (i : ℕ) < A.rank

private lemma card_rankSupport (A : Matrix m n 𝕜) : (rankSupport A).card = A.rank := by
  rw [A.rank_eq_card_pos_singularValuesFin]; congr 1; ext i
  simp [rankSupport, singularValuesFin_pos_iff_lt_rank]

private lemma spectralWeights_eq_zero_of_notMem_rankSupport {A : Matrix m n 𝕜}
    {i : Fin (min (Fintype.card m) (Fintype.card n))} (hi : i ∉ rankSupport A) :
    A.spectralWeights i = 0 := by
  have hnot : A.rank ≤ (i : ℕ) := by simpa [rankSupport] using hi
  rw [spectralWeights_apply, (A.singularValuesFin_eq_zero_iff_rank_le i).mpr hnot,
    zero_pow two_ne_zero, zero_div]

private lemma sum_rankSupport_spectralWeights {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ∑ i ∈ rankSupport A, A.spectralWeights i = 1 := by
  rw [← sum_spectralWeights_eq_one hA]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun _ _ hi ↦
    spectralWeights_eq_zero_of_notMem_rankSupport (A := A) hi

private lemma sum_rankSupport_negMulLog (A : Matrix m n 𝕜) :
    ∑ i ∈ rankSupport A, Real.negMulLog (A.spectralWeights i) = A.spectralEntropy := by
  rw [spectralEntropy_def]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun _ _ hi ↦ by
    rw [spectralWeights_eq_zero_of_notMem_rankSupport (A := A) hi, Real.negMulLog_zero]

private lemma sum_rankSupport_sq_singularValuesFin (A : Matrix m n 𝕜) :
    ∑ i ∈ rankSupport A, A.singularValuesFin i ^ 2 = ∑ i, A.singularValuesFin i ^ 2 := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hnot : A.rank ≤ (j : ℕ) := by simpa [rankSupport] using hj
  rw [(A.singularValuesFin_eq_zero_iff_rank_le j).mpr hnot, zero_pow two_ne_zero]

private lemma sum_sq_singularValuesFin_of_const {A : Matrix m n 𝕜} {c : ℝ}
    (hconst : ∀ i, A.singularValuesFin i ≠ 0 → A.singularValuesFin i = c) :
    ∑ j, A.singularValuesFin j ^ 2 = (A.rank : ℝ) * c ^ 2 := by
  calc ∑ j, A.singularValuesFin j ^ 2
      = ∑ j ∈ rankSupport A, A.singularValuesFin j ^ 2 :=
        (sum_rankSupport_sq_singularValuesFin A).symm
    _ = ∑ _j ∈ rankSupport A, c ^ 2 := Finset.sum_congr rfl fun j hj ↦ by
        rw [hconst j ((A.singularValuesFin_pos_iff_lt_rank j).mpr (Finset.mem_filter.mp hj).2).ne']
    _ = (A.rank : ℝ) * c ^ 2 := by rw [Finset.sum_const, card_rankSupport, nsmul_eq_mul]

private lemma uniform_negMulLog_jensen {ι : Type*} (S : Finset ι) (hS : 0 < S.card)
    {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i) (hsum : ∑ i ∈ S, p i = 1) :
    ∑ i ∈ S, Real.negMulLog (p i) ≤ Real.log (S.card : ℝ) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹)
    (p := p) (fun _ _ ↦ inv_nonneg.mpr hS_pos.le) (by simp [hS_pos.ne']) hp
  have havg : ∑ i ∈ S, (S.card : ℝ)⁻¹ • p i = (S.card : ℝ)⁻¹ := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
  have hLHS : ∑ i ∈ S, (S.card : ℝ)⁻¹ • Real.negMulLog (p i) =
      (S.card : ℝ)⁻¹ * ∑ i ∈ S, Real.negMulLog (p i) := by simp_rw [smul_eq_mul, ← Finset.mul_sum]
  rw [havg, hLHS, Real.negMulLog, Real.log_inv] at hj
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hS_pos)).mp (by linarith)

private lemma uniform_negMulLog_jensen_eq_iff {ι : Type*} (S : Finset ι) (hS : 0 < S.card)
    {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i) (hsum : ∑ i ∈ S, p i = 1) :
    ∑ i ∈ S, Real.negMulLog (p i) = Real.log (S.card : ℝ) ↔ ∀ i ∈ S, p i = (S.card : ℝ)⁻¹ := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hj := Real.strictConcaveOn_negMulLog.map_sum_eq_iff (t := S)
    (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := p) (fun _ _ ↦ inv_pos.mpr hS_pos) (by simp [hS_pos.ne']) hp
  have havg : ∑ i ∈ S, (S.card : ℝ)⁻¹ • p i = (S.card : ℝ)⁻¹ := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
  have hLHS : ∑ i ∈ S, (S.card : ℝ)⁻¹ • Real.negMulLog (p i) =
      (S.card : ℝ)⁻¹ * ∑ i ∈ S, Real.negMulLog (p i) := by simp_rw [smul_eq_mul, ← Finset.mul_sum]
  rw [havg, hLHS, Real.negMulLog, Real.log_inv,
    show -(S.card : ℝ)⁻¹ * -Real.log (S.card : ℝ) = (S.card : ℝ)⁻¹ * Real.log (S.card : ℝ) by ring,
    eq_comm] at hj
  rwa [← mul_right_inj' (inv_ne_zero hS_pos.ne')]

private lemma negMulLog_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.negMulLog x := by
  rw [Real.negMulLog, neg_mul, ← mul_neg]; exact mul_pos hx0 (neg_pos.mpr (Real.log_neg hx0 hx1))

/-- Spectral entropy vanishes if and only if `A.rank ≤ 1`. -/
theorem spectralEntropy_eq_zero_iff (A : Matrix m n 𝕜) : A.spectralEntropy = 0 ↔ A.rank ≤ 1 := by
  classical
  constructor
  · intro h; by_contra hgt
    have h1lt : 1 < A.rank := Nat.lt_of_not_ge hgt
    have hne : A ≠ 0 := fun h0 ↦ by simp [h0] at h1lt
    have hlt2 : 2 ≤ min (Fintype.card m) (Fintype.card n) := h1lt.trans_le (rank_le_min_card A)
    let i0 : Fin (min (Fintype.card m) (Fintype.card n)) := ⟨0, by omega⟩
    let i1 : Fin (min (Fintype.card m) (Fintype.card n)) := ⟨1, by omega⟩
    have hi0_pos : 0 < A.spectralWeights i0 :=
      (spectralWeights_pos_iff hne i0).mpr (by simp [i0]; omega)
    have hi1_pos : 0 < A.spectralWeights i1 := (spectralWeights_pos_iff hne i1).mpr h1lt
    have hne_idx : i0 ≠ i1 := fun heq ↦ by have hv := congrArg Fin.val heq; simp [i0, i1] at hv
    have hsum_le : A.spectralWeights i0 + A.spectralWeights i1 ≤ 1 := by
      rw [← sum_spectralWeights_eq_one hne, ← Finset.sum_pair hne_idx]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ A.spectralWeights_nonneg j
    have hle_sum : Real.negMulLog (A.spectralWeights i0) ≤ A.spectralEntropy :=
      Finset.single_le_sum (fun j _ ↦
        Real.negMulLog_nonneg (A.spectralWeights_nonneg j) (A.spectralWeights_le_one j))
        (Finset.mem_univ i0)
    linarith [negMulLog_pos_of_mem_Ioo hi0_pos (by linarith)]
  · intro hle; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hr0 | hr1
    · rw [Matrix.rank_eq_zero_iff.mp hr0, spectralEntropy_zero]
    · have hne : A ≠ 0 := fun h0 ↦ by simp [h0] at hr1
      have hmn := min_card_pos_of_ne_zero hne
      rw [spectralEntropy_def, (spectralWeights_eq_single_zero_iff hmn).mpr hr1]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = ⟨0, hmn⟩ <;> [subst hi; skip] <;> simp [Pi.single_eq_of_ne, *]

/-- Spectral entropy vanishes if and only if `A = 0` or `A.rank = 1`. -/
theorem spectralEntropy_eq_zero_iff_zero_or_rank_one (A : Matrix m n 𝕜) :
    A.spectralEntropy = 0 ↔ A = 0 ∨ A.rank = 1 := by
  rw [spectralEntropy_eq_zero_iff, Nat.le_one_iff_eq_zero_or_eq_one, Matrix.rank_eq_zero_iff]

/-- Spectral entropy is bounded above by `Real.log (A.rank : ℝ)` for every nonzero matrix `A`. -/
theorem spectralEntropy_le_log_rank {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.spectralEntropy ≤ Real.log (A.rank : ℝ) := by
  rw [← sum_rankSupport_negMulLog A, ← card_rankSupport A]
  exact uniform_negMulLog_jensen (rankSupport A) (card_rankSupport A ▸ rank_pos_of_ne_zero hA)
    (fun i _ ↦ A.spectralWeights_nonneg i) (sum_rankSupport_spectralWeights hA)

/-- Spectral entropy is bounded above by
`Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)`. -/
theorem spectralEntropy_le_log_min_card (A : Matrix m n 𝕜) :
    A.spectralEntropy ≤ Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) := by
  by_cases hA : A = 0
  · subst hA; rw [spectralEntropy_zero]
    rcases Nat.eq_zero_or_pos (min (Fintype.card m) (Fintype.card n)) with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)
  · exact (spectralEntropy_le_log_rank hA).trans (Real.log_le_log
      (Nat.cast_pos.mpr (rank_pos_of_ne_zero hA)) (Nat.cast_le.mpr (rank_le_min_card A)))

/-- For nonzero `A`, `A.spectralEntropy = Real.log (A.rank : ℝ)` if and only if all nonzero
singular values of `A` are equal. -/
theorem spectralEntropy_eq_log_rank_iff {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.spectralEntropy = Real.log (A.rank : ℝ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i, A.singularValuesFin i ≠ 0 → A.singularValuesFin i = c := by
  have heq_iff : A.spectralEntropy = Real.log (A.rank : ℝ) ↔
      ∀ i ∈ rankSupport A, A.spectralWeights i = ((rankSupport A).card : ℝ)⁻¹ := by
    rw [← sum_rankSupport_negMulLog A, ← card_rankSupport A]
    exact uniform_negMulLog_jensen_eq_iff (rankSupport A)
      (card_rankSupport A ▸ rank_pos_of_ne_zero hA)
      (fun i _ ↦ A.spectralWeights_nonneg i) (sum_rankSupport_spectralWeights hA)
  rw [heq_iff]
  constructor
  · intro hall; have hmn := min_card_pos_of_ne_zero hA
    have hi0S : (⟨0, hmn⟩ : Fin _) ∈ rankSupport A := by simp [rankSupport, rank_pos_of_ne_zero hA]
    refine ⟨A.singularValuesFin ⟨0, hmn⟩,
      (A.singularValuesFin_pos_iff_lt_rank _).mpr (by simpa [rankSupport] using hi0S),
      fun i hi ↦ ?_⟩
    have hiS : i ∈ rankSupport A := by
      simp only [rankSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        ← singularValuesFin_pos_iff_lt_rank]
      exact (A.singularValuesFin_nonneg i).lt_of_ne' hi
    have hwi := (hall i hiS).trans (hall ⟨0, hmn⟩ hi0S).symm
    rw [spectralWeights_apply, spectralWeights_apply] at hwi
    exact (sq_eq_sq₀ (A.singularValuesFin_nonneg i) (A.singularValuesFin_nonneg _)).mp
      ((div_left_inj₀ (sum_sq_singularValuesFin_pos_of_ne_zero hA).ne').mp hwi)
  · rintro ⟨c, hc, hconst⟩
    have hsum_sq := sum_sq_singularValuesFin_of_const hconst
    intro i hi
    have hipos := ((A.singularValuesFin_pos_iff_lt_rank i).mpr (Finset.mem_filter.mp hi).2).ne'
    rw [spectralWeights_apply, hconst i hipos, hsum_sq, card_rankSupport]
    have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'; field_simp

open scoped Matrix.Norms.L2Operator in
/-- Gram-matrix characterization of maximal spectral entropy for a nonzero matrix `A`:
`A.spectralEntropy = Real.log (A.rank : ℝ)` iff
`(Aᴴ * A) * (Aᴴ * A) = ((‖A‖ ^ 2 : ℝ) : 𝕜) • (Aᴴ * A)`. -/
theorem spectralEntropy_eq_log_rank_iff_gram [DecidableEq n] {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.spectralEntropy = Real.log (A.rank : ℝ) ↔
      (Aᴴ * A) * (Aᴴ * A) = ((‖A‖ ^ 2 : ℝ) : 𝕜) • (Aᴴ * A) := by
  classical
  have hmn := min_card_pos_of_ne_zero hA
  have hG : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have h0_norm : A.singularValuesFin ⟨0, hmn⟩ = ‖A‖ := singularValuesFin_zero_eq_l2_opNorm hmn A
  have hsig_iff :
      (∃ c : ℝ, 0 < c ∧ ∀ i, A.singularValuesFin i ≠ 0 → A.singularValuesFin i = c) ↔
        ∀ i, A.singularValuesFin i ≠ 0 → A.singularValuesFin i = ‖A‖ := by
    refine ⟨fun ⟨c, _, hc⟩ i hi ↦ ?_, fun h ↦ ⟨‖A‖, hnorm_pos, h⟩⟩
    have h0 := hc ⟨0, hmn⟩ (h0_norm ▸ hnorm_pos.ne'); rw [hc i hi, ← h0, h0_norm]
  rw [spectralEntropy_eq_log_rank_iff hA, hsig_iff]
  have hdiag :
      (Aᴴ * A) * (Aᴴ * A) = ((‖A‖ ^ 2 : ℝ) : 𝕜) • (Aᴴ * A) ↔
        ∀ j : Fin (Fintype.card n), hG.eigenvalues₀ j ^ 2 = ‖A‖ ^ 2 * hG.eigenvalues₀ j := by
    let U := hG.eigenvectorUnitary
    let D : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ hG.eigenvalues)
    have hspec : Aᴴ * A = Unitary.conjStarAlgAut 𝕜 _ U D := hG.spectral_theorem
    have hinj : Function.Injective (Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U) :=
      (Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U).injective
    have hmul : (Aᴴ * A) * (Aᴴ * A) = Unitary.conjStarAlgAut 𝕜 _ U (D * D) := by rw [hspec, map_mul]
    have hsmul : ((‖A‖ ^ 2 : ℝ) : 𝕜) • (Aᴴ * A) =
        Unitary.conjStarAlgAut 𝕜 _ U (((‖A‖ ^ 2 : ℝ) : 𝕜) • D) := by rw [hspec, map_smul]
    rw [hmul, hsmul, hinj.eq_iff, diagonal_mul_diagonal, ← diagonal_smul]
    simp only [Function.comp_def]
    rw [diagonal_eq_diagonal_iff,
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).forall_congr_left]
    refine forall_congr' fun j ↦ ?_
    rw [← hG.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
      ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, RCLike.ofReal_inj, ← pow_two]
  rw [hdiag]
  have heig_sq (j : Fin (Fintype.card n)) :
      hG.eigenvalues₀ j = A.toEuclideanLin.singularValues j ^ 2 := by
    have hsymm :
        (Aᴴ * A).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) Aᴴ A
    rw [A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace j]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hsymm
      (isSymmetric_toEuclideanLin_iff.mpr hG) A.toEuclideanLin.isSymmetric_adjoint_comp_self
      finrank_euclideanSpace) j
  constructor
  · intro h j; rw [heig_sq j]
    by_cases hj : (j : ℕ) < min (Fintype.card m) (Fintype.card n)
    · let j' : Fin (min (Fintype.card m) (Fintype.card n)) := ⟨j, hj⟩
      rw [show A.toEuclideanLin.singularValues j = A.singularValuesFin j' from
        (A.singularValuesFin_apply j').symm]
      by_cases h0 : A.singularValuesFin j' = 0
      · simp [h0]
      · rw [h j' h0]; ring
    · have hzero : A.toEuclideanLin.singularValues j = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin]
        exact (rank_le_min_card A).trans (not_lt.mp hj)
      simp [hzero]
  · intro h i hi
    have hlt : (i : ℕ) < Fintype.card n := lt_of_lt_of_le i.isLt (min_le_right _ _)
    let i' : Fin (Fintype.card n) := ⟨i, hlt⟩
    have hj := h i'
    rw [heig_sq i', show A.toEuclideanLin.singularValues i' = A.singularValuesFin i from
      (A.singularValuesFin_apply i).symm] at hj
    have hsq : A.singularValuesFin i ^ 2 = ‖A‖ ^ 2 := by
      have hi2 : A.singularValuesFin i ^ 2 ≠ 0 := pow_ne_zero 2 hi
      have hj' : A.singularValuesFin i ^ 2 * (A.singularValuesFin i ^ 2 - ‖A‖ ^ 2) = 0 := by
        linarith
      exact (mul_eq_zero.mp hj').elim (fun h0 ↦ absurd h0 hi2) (fun hd ↦ by linarith)
    exact (sq_eq_sq₀ (A.singularValuesFin_nonneg i) (norm_nonneg A)).mp hsq

/-- For nonzero `A`,
`A.spectralEntropy = Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)` if and only if
all `min (Fintype.card m) (Fintype.card n)` singular values are equal and nonzero. -/
theorem spectralEntropy_eq_log_min_card_iff {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.spectralEntropy = Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i, A.singularValuesFin i = c := by
  have hmn := min_card_pos_of_ne_zero hA; have hr_pos := rank_pos_of_ne_zero hA
  constructor
  · intro heq
    have hle_rank := spectralEntropy_le_log_rank hA; rw [heq] at hle_rank
    have hmin_le : min (Fintype.card m) (Fintype.card n) ≤ A.rank := by
      exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr hmn)
        (Nat.cast_pos.mpr hr_pos)).mp hle_rank
    have hrank_eq : A.rank = min (Fintype.card m) (Fintype.card n) :=
      le_antisymm (rank_le_min_card A) hmin_le
    have heq' : A.spectralEntropy = Real.log (A.rank : ℝ) := by rw [hrank_eq, heq]
    obtain ⟨c, hc, hconst⟩ := (spectralEntropy_eq_log_rank_iff hA).mp heq'
    exact ⟨c, hc, fun i ↦ hconst i ((A.singularValuesFin_pos_iff_lt_rank i).mpr
      (by rw [hrank_eq]; exact i.isLt)).ne'⟩
  · rintro ⟨c, hc, hconst⟩
    have hrank_eq : A.rank = min (Fintype.card m) (Fintype.card n) := by
      rw [A.rank_eq_card_pos_singularValuesFin]; simp [hconst, hc]
    have heq' := (spectralEntropy_eq_log_rank_iff hA).mpr ⟨c, hc, fun i _ ↦ hconst i⟩
    rwa [hrank_eq] at heq'

/-- Nonzero scalar multiplication leaves `Matrix.spectralEntropy` invariant. -/
theorem spectralEntropy_smul {c : 𝕜} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).spectralEntropy = A.spectralEntropy := by
  simp only [spectralEntropy_def, spectralWeights_smul hc]

/-- Nonzero real scalar multiplication leaves `Matrix.spectralEntropy` invariant. -/
theorem spectralEntropy_real_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).spectralEntropy = A.spectralEntropy := by
  simp only [spectralEntropy_def, spectralWeights_real_smul hc]

/-- Conjugate-transpose invariance of `Matrix.spectralEntropy`. -/
@[simp]
theorem spectralEntropy_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.spectralEntropy = A.spectralEntropy := by
  simp only [spectralEntropy_def, spectralWeights_conjTranspose]
  exact Fintype.sum_equiv (finCongr (min_comm _ _)) _ _ fun _ ↦ rfl

/-- Left multiplication by a unitary matrix preserves `Matrix.spectralEntropy`. -/
@[simp]
theorem spectralEntropy_unitary_mul [DecidableEq m]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * A).spectralEntropy = A.spectralEntropy := by
  simp only [spectralEntropy_def, spectralWeights_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `Matrix.spectralEntropy`. -/
@[simp]
theorem spectralEntropy_mul_unitary [DecidableEq n]
    (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    (A * (V : Matrix n n 𝕜)).spectralEntropy = A.spectralEntropy := by
  simp only [spectralEntropy_def, spectralWeights_mul_unitary]

/-- **Schur-concavity of spectral entropy** across matrix shapes with matching
`min (card m) (card n)`: if `A.spectralWeights` is majorized by `B.spectralWeights ∘ finCongr hdim`,
then `B.spectralEntropy ≤ A.spectralEntropy`. -/
theorem spectralEntropy_ge_of_majorizedBy_finCongr {𝕜' m' n' : Type*} [RCLike 𝕜']
    [Fintype m'] [Fintype n'] {A : Matrix m n 𝕜} {B : Matrix m' n' 𝕜'}
    (hdim : min (Fintype.card m) (Fintype.card n) = min (Fintype.card m') (Fintype.card n'))
    (hmaj : TauCeti.Majorizes A.spectralWeights (B.spectralWeights ∘ finCongr hdim)) :
    B.spectralEntropy ≤ A.spectralEntropy := by
  have hBanti : Antitone (B.spectralWeights ∘ finCongr hdim) :=
    fun _ _ hij ↦ B.spectralWeights_antitone hij
  obtain ⟨hpref, hsum⟩ :=
    (TauCeti.majorizes_iff_prefixSum_of_antitone A.spectralWeights_antitone hBanti).mp hmaj
  have hkar := TauCeti.sum_comp_le_of_prefixSum_le_of_sum_eq A.spectralWeights_antitone hpref hsum
    Real.concaveOn_negMulLog.neg fun i ↦ B.spectralWeights_nonneg (finCongr hdim i)
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff] at hkar
  have hB : ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
      Real.negMulLog ((B.spectralWeights ∘ finCongr hdim) i) = B.spectralEntropy :=
    Fintype.sum_equiv (finCongr hdim) _ _ fun _ ↦ rfl
  rwa [hB] at hkar

/-- **Schur-concavity of spectral entropy**: if `A.spectralWeights` is majorized by
`B.spectralWeights`, then `B.spectralEntropy ≤ A.spectralEntropy`. -/
theorem spectralEntropy_ge_of_majorizedBy {A B : Matrix m n 𝕜}
    (hmaj : TauCeti.Majorizes A.spectralWeights B.spectralWeights) :
    B.spectralEntropy ≤ A.spectralEntropy :=
  spectralEntropy_ge_of_majorizedBy_finCongr rfl hmaj

end SpectralEntropy

/-! ### 4. Spectral Concentration, Min-Entropy, and Entropy Bounds -/

section SpectralConcentration

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Spectral concentration $C(A) = p_0(A) = \sigma_0(A)^2 / \sum_i \sigma_i(A)^2
= \|A\|_{\mathrm{op}}^2 / \|A\|_{\mathrm{F}}^2$, defined as `0` when `A = 0` or
`min (card m) (card n) = 0`. -/
def spectralConcentration (A : Matrix m n 𝕜) : ℝ :=
  if h : 0 < min (Fintype.card m) (Fintype.card n) then A.spectralWeights ⟨0, h⟩ else 0

/-- Definitional formula for `Matrix.spectralConcentration`. -/
theorem spectralConcentration_def (A : Matrix m n 𝕜) :
    A.spectralConcentration =
      if h : 0 < min (Fintype.card m) (Fintype.card n) then
        A.singularValuesFin ⟨0, h⟩ ^ 2 / ∑ i, A.singularValuesFin i ^ 2
      else 0 := rfl

/-- When `0 < min (Fintype.card m) (Fintype.card n)`, `A.spectralConcentration` is the leading
normalized spectral weight `A.spectralWeights ⟨0, h⟩`. -/
theorem spectralConcentration_eq_spectralWeights_zero
    (h : 0 < min (Fintype.card m) (Fintype.card n)) (A : Matrix m n 𝕜) :
    A.spectralConcentration = A.spectralWeights ⟨0, h⟩ := by
  rw [spectralConcentration]; split_ifs; rfl

open scoped Matrix.Norms.L2Operator in
/-- Spectral concentration as `‖A‖ ^ 2 / ∑ a, ∑ b, ‖A a b‖ ^ 2` under `L2Operator`. -/
theorem spectralConcentration_eq_l2_opNorm_sq_div_sum_norm_sq [DecidableEq n]
    (A : Matrix m n 𝕜) :
    A.spectralConcentration = ‖A‖ ^ 2 / ∑ a : m, ∑ b : n, ‖A a b‖ ^ 2 := by
  by_cases hmn : 0 < min (Fintype.card m) (Fintype.card n)
  · rw [spectralConcentration_eq_spectralWeights_zero hmn, spectralWeights_apply,
      singularValuesFin_zero_eq_l2_opNorm hmn, sum_sq_singularValuesFin_eq_sum_norm_sq]
  · simp [spectralConcentration_def, hmn, not_ne_iff.mp fun h ↦ hmn (min_card_pos_of_ne_zero h)]

open scoped Matrix.Norms.L2Operator in
/-- Spectral concentration as `‖A‖ ^ 2 / RCLike.re (Aᴴ * A).trace` under `L2Operator`. -/
theorem spectralConcentration_eq_l2_opNorm_sq_div_re_trace_conjTranspose_mul [DecidableEq n]
    (A : Matrix m n 𝕜) : A.spectralConcentration = ‖A‖ ^ 2 / RCLike.re (Aᴴ * A).trace := by
  rw [spectralConcentration_eq_l2_opNorm_sq_div_sum_norm_sq,
    ← sum_sq_singularValuesFin_eq_sum_norm_sq,
    sum_sq_singularValuesFin_eq_re_trace_conjTranspose_mul]

/-- Spectral concentration as the ratio `‖A‖_op ^ 2 / ‖A‖_F ^ 2`. -/
theorem spectralConcentration_eq_l2_opNorm_sq_div_frobenius_norm_sq [DecidableEq n]
    (A : Matrix m n 𝕜) : A.spectralConcentration =
      (open scoped Matrix.Norms.L2Operator in ‖A‖ ^ 2) /
        (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) := by
  rw [spectralConcentration_eq_l2_opNorm_sq_div_sum_norm_sq,
    ← sum_sq_singularValuesFin_eq_sum_norm_sq, sum_sq_singularValuesFin_eq_frobenius_norm_sq A]

/-- Spectral concentration of the zero matrix is `0`. -/
@[simp, grind =]
theorem spectralConcentration_zero : (0 : Matrix m n 𝕜).spectralConcentration = 0 := by
  simp [spectralConcentration]

/-- Spectral concentration is always nonnegative. -/
theorem spectralConcentration_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.spectralConcentration := by
  by_cases h : 0 < min (Fintype.card m) (Fintype.card n)
  · rw [spectralConcentration_eq_spectralWeights_zero h]; exact A.spectralWeights_nonneg _
  · simp [spectralConcentration, h]

/-- Spectral concentration is always at most `1`. -/
theorem spectralConcentration_le_one (A : Matrix m n 𝕜) : A.spectralConcentration ≤ 1 := by
  by_cases h : 0 < min (Fintype.card m) (Fintype.card n)
  · rw [spectralConcentration_eq_spectralWeights_zero h]; exact A.spectralWeights_le_one _
  · simp [spectralConcentration, h]

/-- Spectral concentration vanishes if and only if `A = 0`. -/
@[simp]
theorem spectralConcentration_eq_zero_iff (A : Matrix m n 𝕜) :
    A.spectralConcentration = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ spectralConcentration_zero⟩
  by_contra hA; have hmn := min_card_pos_of_ne_zero hA
  rw [spectralConcentration_eq_spectralWeights_zero hmn] at h
  exact ((spectralWeights_pos_iff hA ⟨0, hmn⟩).mpr (rank_pos_of_ne_zero hA)).ne' h

/-- Spectral concentration is strictly positive if and only if `A ≠ 0`. -/
theorem spectralConcentration_pos_iff (A : Matrix m n 𝕜) : 0 < A.spectralConcentration ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right A.spectralConcentration_nonneg, ne_comm,
    ne_eq, spectralConcentration_eq_zero_iff]

/-- Spectral concentration equals `1` if and only if `A.rank = 1`. -/
theorem spectralConcentration_eq_one_iff (A : Matrix m n 𝕜) :
    A.spectralConcentration = 1 ↔ A.rank = 1 := by
  constructor
  · intro h; have hA : A ≠ 0 := fun h0 ↦ by simp [h0] at h
    have hmn := min_card_pos_of_ne_zero hA
    rw [spectralConcentration_eq_spectralWeights_zero hmn] at h
    have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hmn⟩, A.spectralWeights i = 0 := by
      have hsum := sum_spectralWeights_eq_one hA
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hmn⟩), h] at hsum; linarith
    refine (spectralWeights_eq_single_zero_iff hmn).mp (funext fun i ↦ ?_)
    rcases eq_or_ne i ⟨0, hmn⟩ with rfl | hi
    · simpa using h
    · rw [Pi.single_eq_of_ne hi]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ A.spectralWeights_nonneg j).mp hrest i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  · intro hr; have hA : A ≠ 0 := fun h0 ↦ by simp [h0] at hr
    have hmn := min_card_pos_of_ne_zero hA
    rw [spectralConcentration_eq_spectralWeights_zero hmn,
      (spectralWeights_eq_single_zero_iff hmn).mpr hr, Pi.single_eq_same]

/-- For every nonzero matrix `A`, `1 / (A.rank : ℝ) ≤ A.spectralConcentration`. -/
theorem inv_rank_le_spectralConcentration {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    1 / (A.rank : ℝ) ≤ A.spectralConcentration := by
  have hmn := min_card_pos_of_ne_zero hA
  have hr_pos : (0 : ℝ) < (A.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_ne_zero hA)
  rw [spectralConcentration_eq_spectralWeights_zero hmn, div_le_iff₀ hr_pos]
  calc (1 : ℝ) = ∑ i ∈ rankSupport A, A.spectralWeights i :=
        (sum_rankSupport_spectralWeights hA).symm
    _ ≤ ∑ _i ∈ rankSupport A, A.spectralWeights ⟨0, hmn⟩ :=
        Finset.sum_le_sum fun _ _ ↦ A.spectralWeights_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    _ = A.spectralWeights ⟨0, hmn⟩ * (A.rank : ℝ) := by
        rw [Finset.sum_const, card_rankSupport, nsmul_eq_mul, mul_comm]

/-- For nonzero `A`,
`1 / ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) ≤ A.spectralConcentration`. -/
theorem inv_min_card_le_spectralConcentration {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    1 / ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) ≤ A.spectralConcentration := by
  have hr_pos : (0 : ℝ) < (A.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_ne_zero hA)
  exact le_trans (one_div_le_one_div_of_le hr_pos (Nat.cast_le.mpr (rank_le_min_card A)))
    (inv_rank_le_spectralConcentration hA)

private lemma spectralConcentration_eq_of_weights_eq {A B : Matrix m n 𝕜}
    (hw : A.spectralWeights = B.spectralWeights) :
    A.spectralConcentration = B.spectralConcentration := by
  by_cases h : 0 < min (Fintype.card m) (Fintype.card n)
  · rw [spectralConcentration_eq_spectralWeights_zero h,
      spectralConcentration_eq_spectralWeights_zero h, hw]
  · simp [spectralConcentration, h]

/-- Nonzero scalar multiplication leaves `Matrix.spectralConcentration` invariant. -/
theorem spectralConcentration_smul {c : 𝕜} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).spectralConcentration = A.spectralConcentration :=
  spectralConcentration_eq_of_weights_eq (spectralWeights_smul hc A)

/-- Nonzero real scalar multiplication leaves `Matrix.spectralConcentration` invariant. -/
theorem spectralConcentration_real_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).spectralConcentration = A.spectralConcentration :=
  spectralConcentration_eq_of_weights_eq (spectralWeights_real_smul hc A)

/-- Conjugate-transpose invariance of `Matrix.spectralConcentration`. -/
@[simp]
theorem spectralConcentration_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.spectralConcentration = A.spectralConcentration := by
  by_cases h : 0 < min (Fintype.card n) (Fintype.card m)
  · have h' : 0 < min (Fintype.card m) (Fintype.card n) := by omega
    rw [spectralConcentration_eq_spectralWeights_zero h,
      spectralConcentration_eq_spectralWeights_zero h', spectralWeights_conjTranspose_apply]; rfl
  · have h' : ¬ 0 < min (Fintype.card m) (Fintype.card n) := by omega
    simp [spectralConcentration, h, h']

/-- Left multiplication by a unitary matrix preserves `Matrix.spectralConcentration`. -/
@[simp]
theorem spectralConcentration_unitary_mul [DecidableEq m]
    (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * A).spectralConcentration = A.spectralConcentration :=
  spectralConcentration_eq_of_weights_eq (spectralWeights_unitary_mul U A)

/-- Right multiplication by a unitary matrix preserves `Matrix.spectralConcentration`. -/
@[simp]
theorem spectralConcentration_mul_unitary [DecidableEq n]
    (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    (A * (V : Matrix n n 𝕜)).spectralConcentration = A.spectralConcentration :=
  spectralConcentration_eq_of_weights_eq (spectralWeights_mul_unitary A V)

open scoped Matrix.Norms.L2Operator in
/-- For PSD `H`, `H.spectralConcentration = ‖H‖ ^ 2 / RCLike.re (H * H).trace`. -/
theorem PosSemidef.spectralConcentration_eq_l2_opNorm_sq_div_re_trace_mul_self [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.PosSemidef) :
    H.spectralConcentration = ‖H‖ ^ 2 / RCLike.re (H * H).trace := by
  rw [spectralConcentration_eq_l2_opNorm_sq_div_re_trace_conjTranspose_mul, hH.isHermitian.eq]

/-- For nonzero PSD `H`, `1 / (H.rank : ℝ) ≤ H.spectralConcentration`. -/
theorem PosSemidef.inv_rank_le_spectralConcentration {H : Matrix n n 𝕜} (_hH : H.PosSemidef)
    (hH_ne : H ≠ 0) : 1 / (H.rank : ℝ) ≤ H.spectralConcentration :=
  Matrix.inv_rank_le_spectralConcentration hH_ne

/-- Spectral Rényi min-entropy $H_\infty(A) = -\log C(A) = -\log p_0(A)$. -/
def spectralMinEntropy (A : Matrix m n 𝕜) : ℝ := -Real.log A.spectralConcentration

/-- Definitional formula for `Matrix.spectralMinEntropy`. -/
theorem spectralMinEntropy_def (A : Matrix m n 𝕜) :
    A.spectralMinEntropy = -Real.log A.spectralConcentration := rfl

/-- Spectral min-entropy is always nonnegative. -/
theorem spectralMinEntropy_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.spectralMinEntropy := by
  rw [spectralMinEntropy_def, neg_nonneg]
  exact Real.log_nonpos A.spectralConcentration_nonneg A.spectralConcentration_le_one

/-- Exact equivalence `A.spectralMinEntropy ≤ -Real.log c ↔ c ≤ A.spectralConcentration`
for `A ≠ 0` and `c > 0`. -/
theorem spectralMinEntropy_le_iff {A : Matrix m n 𝕜} (hA : A ≠ 0) {c : ℝ} (hc : 0 < c) :
    A.spectralMinEntropy ≤ -Real.log c ↔ c ≤ A.spectralConcentration := by
  have hC : 0 < A.spectralConcentration := (spectralConcentration_pos_iff A).mpr hA
  rw [spectralMinEntropy_def, neg_le_neg_iff, Real.log_le_log_iff hc hC]

/-- For `A ≠ 0`, `Real.exp (-A.spectralMinEntropy) = A.spectralConcentration`. -/
theorem exp_neg_spectralMinEntropy {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    Real.exp (-A.spectralMinEntropy) = A.spectralConcentration := by
  have hC : 0 < A.spectralConcentration := (spectralConcentration_pos_iff A).mpr hA
  rw [spectralMinEntropy_def, neg_neg, Real.exp_log hC]

private lemma spectralWeights_mul_neg_log_spectralConcentration_le
    {A : Matrix m n 𝕜} (hA : A ≠ 0) (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    A.spectralWeights i * (-Real.log A.spectralConcentration) ≤
      Real.negMulLog (A.spectralWeights i) := by
  have hmn := min_card_pos_of_ne_zero hA
  rcases (A.spectralWeights_nonneg i).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, Real.negMulLog_zero]
  · rw [Real.negMulLog, neg_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left (neg_le_neg ?_) hpos.le
    rw [spectralConcentration_eq_spectralWeights_zero hmn]
    exact Real.log_le_log hpos (A.spectralWeights_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _)))

/-- For every nonzero matrix `A`, `A.spectralEntropy ≥ -Real.log A.spectralConcentration`. -/
theorem spectralEntropy_ge_neg_log_spectralConcentration {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    -Real.log A.spectralConcentration ≤ A.spectralEntropy := by
  calc -Real.log A.spectralConcentration
      = (∑ i, A.spectralWeights i) * (-Real.log A.spectralConcentration) := by
          rw [sum_spectralWeights_eq_one hA, one_mul]
    _ = ∑ i, A.spectralWeights i * (-Real.log A.spectralConcentration) := Finset.sum_mul ..
    _ ≤ ∑ i, Real.negMulLog (A.spectralWeights i) :=
        Finset.sum_le_sum fun i _ ↦ spectralWeights_mul_neg_log_spectralConcentration_le hA i
    _ = A.spectralEntropy := rfl

/-- Spectral min-entropy is bounded above by spectral Shannon entropy for every nonzero `A`. -/
theorem spectralMinEntropy_le_spectralEntropy {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.spectralMinEntropy ≤ A.spectralEntropy := spectralEntropy_ge_neg_log_spectralConcentration hA

/-- `Real.exp (-A.spectralEntropy) ≤ A.spectralConcentration` for every nonzero `A`. -/
theorem exp_neg_spectralEntropy_le_spectralConcentration {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    Real.exp (-A.spectralEntropy) ≤ A.spectralConcentration :=
  (Real.exp_le_exp.mpr (by linarith [spectralEntropy_ge_neg_log_spectralConcentration hA])).trans_eq
    (Real.exp_log ((spectralConcentration_pos_iff A).mpr hA))

/-- `A.spectralEntropy ≤ -Real.log c` (`c > 0`) implies `c ≤ A.spectralConcentration`. -/
theorem spectralConcentration_ge_of_spectralEntropy_le {A : Matrix m n 𝕜} (hA : A ≠ 0)
    {c : ℝ} (hc : 0 < c) (hH : A.spectralEntropy ≤ -Real.log c) : c ≤ A.spectralConcentration :=
  (spectralMinEntropy_le_iff hA hc).mp ((spectralMinEntropy_le_spectralEntropy hA).trans hH)

/-- **Fano-type upper bound on spectral entropy in terms of spectral concentration**: for nonzero
`A`, `A.spectralEntropy ≤ negMulLog C(A) + negMulLog (1 - C(A)) + (1 - C(A)) * log (rank A - 1)`. -/
theorem spectralEntropy_le_fano_spectralConcentration {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.spectralEntropy ≤ Real.negMulLog A.spectralConcentration +
      Real.negMulLog (1 - A.spectralConcentration) +
      (1 - A.spectralConcentration) * Real.log ((A.rank : ℝ) - 1) := by
  classical
  have hmn := min_card_pos_of_ne_zero hA
  rcases A.spectralConcentration_le_one.eq_or_lt with hC1 | hC_lt1
  · have hr1 : A.rank = 1 := (spectralConcentration_eq_one_iff A).mp hC1
    simp [hC1, hr1, (spectralEntropy_eq_zero_iff A).mpr (by omega)]
  · have hq_pos : 0 < 1 - A.spectralConcentration := sub_pos.mpr hC_lt1
    have hrank_gt1 : 1 < A.rank := by
      by_contra hle; have := rank_pos_of_ne_zero hA
      exact hC_lt1.ne ((spectralConcentration_eq_one_iff A).mpr (by omega))
    let S' := (rankSupport A).erase ⟨0, hmn⟩
    have h0mem : ⟨0, hmn⟩ ∈ rankSupport A := by simp [rankSupport, Nat.zero_lt_of_lt hrank_gt1]
    have hS'card : S'.card = A.rank - 1 := by rw [Finset.card_erase_of_mem h0mem, card_rankSupport]
    have hS'_pos : 0 < S'.card := by rw [hS'card]; exact Nat.sub_pos_of_lt hrank_gt1
    let q : ℝ := 1 - A.spectralConcentration
    have hsum_S' : ∑ i ∈ S', A.spectralWeights i = q := by
      have hsum_S := sum_rankSupport_spectralWeights hA
      rw [← Finset.add_sum_erase (rankSupport A) _ h0mem,
        ← spectralConcentration_eq_spectralWeights_zero hmn] at hsum_S
      change A.spectralConcentration + ∑ i ∈ S', A.spectralWeights i = 1 at hsum_S; linarith
    have hH_split : A.spectralEntropy = Real.negMulLog A.spectralConcentration +
        ∑ i ∈ S', Real.negMulLog (A.spectralWeights i) := by
      rw [← sum_rankSupport_negMulLog A, ← Finset.add_sum_erase (rankSupport A) _ h0mem,
        ← spectralConcentration_eq_spectralWeights_zero hmn]
    let r : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ := fun i ↦ A.spectralWeights i / q
    have hsum_r : ∑ i ∈ S', r i = 1 := by
      simp only [r, ← Finset.sum_div, hsum_S']; exact div_self hq_pos.ne'
    have hterm_eq (i : Fin (min (Fintype.card m) (Fintype.card n))) :
        Real.negMulLog (A.spectralWeights i) =
          q * Real.negMulLog (r i) + r i * Real.negMulLog q := by
      rw [show A.spectralWeights i = q * r i from (mul_div_cancel₀ _ hq_pos.ne').symm,
        Real.negMulLog_mul]; ring
    have hsum_tail : ∑ i ∈ S', Real.negMulLog (A.spectralWeights i) =
        q * ∑ i ∈ S', Real.negMulLog (r i) + Real.negMulLog q := by
      simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_r,
        one_mul]
    have htail_le : ∑ i ∈ S', Real.negMulLog (r i) ≤ Real.log ((A.rank : ℝ) - 1) := by
      have hj := uniform_negMulLog_jensen S' hS'_pos
        (fun i _ ↦ div_nonneg (A.spectralWeights_nonneg i) hq_pos.le) hsum_r
      rwa [hS'card, Nat.cast_sub (Nat.one_le_of_lt hrank_gt1), Nat.cast_one] at hj
    rw [hH_split, hsum_tail]; linarith [mul_le_mul_of_nonneg_left htail_le hq_pos.le]

/-- For nonzero `A`, `A.spectralEntropy = -Real.log A.spectralConcentration` if and only if all
nonzero singular values of `A` are equal. -/
theorem spectralEntropy_eq_neg_log_spectralConcentration_iff {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.spectralEntropy = -Real.log A.spectralConcentration ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i, A.singularValuesFin i ≠ 0 → A.singularValuesFin i = c := by
  have hmn := min_card_pos_of_ne_zero hA
  have hC : 0 < A.spectralConcentration := (spectralConcentration_pos_iff A).mpr hA
  constructor
  · intro heq
    have hdiff : ∑ i, (Real.negMulLog (A.spectralWeights i) -
        A.spectralWeights i * (-Real.log A.spectralConcentration)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_spectralWeights_eq_one hA, one_mul,
        ← spectralEntropy_def, heq, sub_self]
    have hterm0 : ∀ i, Real.negMulLog (A.spectralWeights i) =
        A.spectralWeights i * (-Real.log A.spectralConcentration) := fun i ↦
      sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sub_nonneg.mpr (spectralWeights_mul_neg_log_spectralConcentration_le hA j)).mp hdiff i
        (Finset.mem_univ i))
    refine ⟨A.singularValuesFin ⟨0, hmn⟩,
      (A.singularValuesFin_pos_iff_lt_rank _).mpr (rank_pos_of_ne_zero hA), fun i hi ↦ ?_⟩
    have hipos : 0 < A.spectralWeights i :=
      (spectralWeights_pos_iff hA i).mpr ((A.singularValuesFin_pos_iff_lt_rank i).mp
        ((A.singularValuesFin_nonneg i).lt_of_ne' hi))
    have hi_eq := hterm0 i; rw [Real.negMulLog, neg_mul, ← mul_neg] at hi_eq
    have hlog : Real.log (A.spectralWeights i) = Real.log A.spectralConcentration := by
      have := mul_left_cancel₀ hipos.ne' hi_eq; linarith
    have hwi : A.spectralWeights i = A.spectralWeights ⟨0, hmn⟩ := by
      rw [← spectralConcentration_eq_spectralWeights_zero hmn]
      exact Real.log_injOn_pos (Set.mem_Ioi.mpr hipos) (Set.mem_Ioi.mpr hC) hlog
    rw [spectralWeights_apply, spectralWeights_apply] at hwi
    exact (sq_eq_sq₀ (A.singularValuesFin_nonneg i) (A.singularValuesFin_nonneg _)).mp
      ((div_left_inj₀ (sum_sq_singularValuesFin_pos_of_ne_zero hA).ne').mp hwi)
  · rintro ⟨c, hc, hconst⟩
    have hsum_sq := sum_sq_singularValuesFin_of_const hconst
    have h0pos : A.singularValuesFin ⟨0, hmn⟩ ≠ 0 :=
      ((A.singularValuesFin_pos_iff_lt_rank _).mpr (rank_pos_of_ne_zero hA)).ne'
    have hC_eq : A.spectralConcentration = (A.rank : ℝ)⁻¹ := by
      rw [spectralConcentration_eq_spectralWeights_zero hmn, spectralWeights_apply,
        hconst ⟨0, hmn⟩ h0pos, hsum_sq]
      have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'; field_simp
    rw [(spectralEntropy_eq_log_rank_iff hA).mpr ⟨c, hc, hconst⟩, hC_eq, Real.log_inv, neg_neg]

end SpectralConcentration

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma fin_two_min_eq : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp

private lemma singularValuesFin_diagonal_fin2 {d₀ d₁ : ℝ} (h0 : 0 ≤ d₀) (h1 : 0 ≤ d₁)
    (hle : d₁ ≤ d₀) :
    (diagonal ![d₀, d₁]).singularValuesFin ⟨0, by decide⟩ = d₀ ∧
      (diagonal ![d₀, d₁]).singularValuesFin ⟨1, by decide⟩ = d₁ := by
  have h := singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![d₀, d₁]
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  change (diagonal ![d₀, d₁]).singularValuesFin = _ at h
  exact ⟨by simpa using congrFun h ⟨0, by decide⟩, by simpa using congrFun h ⟨1, by decide⟩⟩

private lemma spectralWeights_fin2_of_sv {A : Matrix (Fin 2) (Fin 2) ℝ} {s₀ s₁ : ℝ}
    (hs0 : A.singularValuesFin ⟨0, by decide⟩ = s₀)
    (hs1 : A.singularValuesFin ⟨1, by decide⟩ = s₁) :
    A.spectralWeights ⟨0, by decide⟩ = s₀ ^ 2 / (s₀ ^ 2 + s₁ ^ 2) ∧
      A.spectralWeights ⟨1, by decide⟩ = s₁ ^ 2 / (s₀ ^ 2 + s₁ ^ 2) := by
  have hsum_eq : ∑ j, A.singularValuesFin j ^ 2 = s₀ ^ 2 + s₁ ^ 2 := by
    rw [← Equiv.sum_comp (finCongr fin_two_min_eq.symm), Fin.sum_univ_two]
    have e0 : finCongr fin_two_min_eq.symm 0 = ⟨0, by decide⟩ := rfl
    have e1 : finCongr fin_two_min_eq.symm 1 = ⟨1, by decide⟩ := rfl
    rw [e0, e1, hs0, hs1]
  exact ⟨by rw [spectralWeights_apply, hs0, hsum_eq], by rw [spectralWeights_apply, hs1, hsum_eq]⟩

private lemma spectralEntropy_fin2_of_weights {A : Matrix (Fin 2) (Fin 2) ℝ} {p₀ p₁ : ℝ}
    (hp0 : A.spectralWeights ⟨0, by decide⟩ = p₀)
    (hp1 : A.spectralWeights ⟨1, by decide⟩ = p₁) :
    A.spectralEntropy = Real.negMulLog p₀ + Real.negMulLog p₁ := by
  rw [spectralEntropy_def, ← Equiv.sum_comp (finCongr fin_two_min_eq.symm), Fin.sum_univ_two]
  have e0 : finCongr fin_two_min_eq.symm 0 = ⟨0, by decide⟩ := rfl
  have e1 : finCongr fin_two_min_eq.symm 1 = ⟨1, by decide⟩ := rfl
  rw [e0, e1, hp0, hp1]

private lemma rank_two_of_pos_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} {s₀ s₁ : ℝ}
    (hs0 : A.singularValuesFin ⟨0, by decide⟩ = s₀)
    (hs1 : A.singularValuesFin ⟨1, by decide⟩ = s₁) (h0 : 0 < s₀) (h1 : 0 < s₁) :
    A.rank = 2 := by
  rw [A.rank_eq_card_pos_singularValuesFin]
  have hfilt :
      (Finset.univ.filter fun i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦
          0 < A.singularValuesFin i) = Finset.univ := by
    ext ⟨k, hk⟩
    have hk2 : k < 2 := by rw [← fin_two_min_eq]; exact hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa [hs0] using h0
    · simpa [hs1] using h1
  rw [hfilt, Finset.card_fin, fin_two_min_eq]

private lemma uniform_fin2_stats {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : c ≠ 0)
    (hs0 : A.singularValuesFin ⟨0, by decide⟩ = c)
    (hs1 : A.singularValuesFin ⟨1, by decide⟩ = c) :
    A.spectralWeights ⟨0, by decide⟩ = 1 / 2 ∧
      A.spectralWeights ⟨1, by decide⟩ = 1 / 2 ∧
      A.spectralEntropy = Real.log 2 ∧ A.spectralConcentration = 1 / 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have ⟨hw0, hw1⟩ := spectralWeights_fin2_of_sv hs0 hs1
  have h0 : A.spectralWeights ⟨0, by decide⟩ = 1 / 2 := by rw [hw0]; field_simp; ring
  have h1 : A.spectralWeights ⟨1, by decide⟩ = 1 / 2 := by rw [hw1]; field_simp; ring
  have hH : A.spectralEntropy = Real.log 2 := by
    rw [spectralEntropy_fin2_of_weights h0 h1]; simp [Real.negMulLog, Real.log_inv]; ring
  exact ⟨h0, h1, hH, by rw [spectralConcentration_eq_spectralWeights_zero (by decide), h0]⟩

private lemma spectralEntropy_strict_between_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ≠ 0)
    (hr : A.rank = 2) {s₀ s₁ : ℝ}
    (hs0 : A.singularValuesFin ⟨0, by decide⟩ = s₀)
    (hs1 : A.singularValuesFin ⟨1, by decide⟩ = s₁) (h0 : s₀ ≠ 0) (h1 : s₁ ≠ 0) (hne : s₀ ≠ s₁) :
    0 < A.spectralEntropy ∧ A.spectralEntropy < Real.log 2 := by
  refine ⟨A.spectralEntropy_nonneg.lt_of_ne' fun heq ↦ by
    have := (spectralEntropy_eq_zero_iff A).mp heq; omega, ?_⟩
  have hle := spectralEntropy_le_log_rank hA; rw [hr] at hle
  refine hle.lt_of_ne fun heq ↦ ?_
  obtain ⟨c, -, hc⟩ := (spectralEntropy_eq_log_rank_iff hA).mp (by rwa [hr])
  have e0 := hc ⟨0, by decide⟩ (by rwa [hs0])
  have e1 := hc ⟨1, by decide⟩ (by rwa [hs1])
  rw [hs0] at e0; rw [hs1] at e1; exact hne (e0.trans e1.symm)

/-- Rank-1 non-diagonal outer-product witness on `Fin 2`: `A₁ = vecMulVec ![1, 1] ![1, -1]`. -/
theorem spectralConcentration_vecMulVec_witness_fin_two :
    let u : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![1, -1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec u v
    A₁ ≠ 0 ∧ A₁.rank = 1 ∧ A₁.spectralWeights = Pi.single ⟨0, by decide⟩ 1 ∧
      A₁.spectralEntropy = 0 ∧ A₁.spectralConcentration = 1 ∧ A₁.spectralMinEntropy = 0 := by
  intro u v A₁
  have hu : u ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [u] at this
  have hv : v ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [v] at this
  have hne : A₁ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; norm_num [A₁, u, v, vecMulVec_apply] at this
  have hr : A₁.rank = 1 := rank_vecMulVec_eq_one hu hv
  have hC : A₁.spectralConcentration = 1 := (spectralConcentration_eq_one_iff A₁).mpr hr
  refine ⟨hne, hr, spectralWeights_vecMulVec hu hv _,
    (spectralEntropy_eq_zero_iff A₁).mpr (by omega), hC,
    by rw [spectralMinEntropy_def, hC, Real.log_one, neg_zero]⟩

/-- Uniform scaled identity witness on `Fin 2`: `A₂ = (2 : ℝ) • 1`. -/
theorem spectralConcentration_scaled_one_witness_fin_two :
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    A₂.singularValuesFin ⟨0, by decide⟩ = 2 ∧ A₂.singularValuesFin ⟨1, by decide⟩ = 2 ∧
      A₂.spectralWeights ⟨0, by decide⟩ = 1 / 2 ∧
      A₂.spectralWeights ⟨1, by decide⟩ = 1 / 2 ∧
      A₂.spectralEntropy = Real.log 2 ∧ A₂.spectralConcentration = 1 / 2 ∧
      -Real.log A₂.spectralConcentration = A₂.spectralEntropy := by
  intro A₂
  have hA₂_diag : A₂ = Matrix.diagonal ![2, (2 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have ⟨hs0, hs1⟩ : A₂.singularValuesFin ⟨0, by decide⟩ = 2 ∧
      A₂.singularValuesFin ⟨1, by decide⟩ = 2 := by
    rw [hA₂_diag]; exact singularValuesFin_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hw0, hw1, hH, hC⟩ := uniform_fin2_stats (by norm_num) hs0 hs1
  exact ⟨hs0, hs1, hw0, hw1, hH, hC, by rw [hC, one_div, Real.log_inv, neg_neg, hH]⟩

/-- Non-diagonal orthogonal witness on `Fin 2`: `Q = !![0, (1 : ℝ); -1, 0]`. -/
theorem spectralConcentration_orthogonal_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    Q ∈ unitaryGroup (Fin 2) ℝ ∧
      Q.singularValuesFin ⟨0, by decide⟩ = 1 ∧ Q.singularValuesFin ⟨1, by decide⟩ = 1 ∧
      Q.spectralWeights ⟨0, by decide⟩ = 1 / 2 ∧ Q.spectralWeights ⟨1, by decide⟩ = 1 / 2 ∧
      Q.spectralEntropy = Real.log 2 ∧ Q.spectralConcentration = 1 / 2 := by
  intro Q
  have hQ : Q ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply]
  have h1_diag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, (1 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have ⟨hs0, hs1⟩ : Q.singularValuesFin ⟨0, by decide⟩ = 1 ∧
      Q.singularValuesFin ⟨1, by decide⟩ = 1 := by
    rw [← Matrix.mul_one Q, singularValuesFin_unitary_mul ⟨Q, hQ⟩ 1, h1_diag]
    exact singularValuesFin_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hw0, hw1, hH, hC⟩ := uniform_fin2_stats (by norm_num) hs0 hs1
  exact ⟨hQ, hs0, hs1, hw0, hw1, hH, hC⟩

/-- Unequal-spectrum witness on `Fin 2`: `A₃ = Matrix.diagonal ![2, (1 : ℝ)]`. -/
theorem spectralConcentration_unequal_diagonal_witness_fin_two :
    let A₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (1 : ℝ)]
    A₃.singularValuesFin ⟨0, by decide⟩ = 2 ∧ A₃.singularValuesFin ⟨1, by decide⟩ = 1 ∧
      A₃.spectralWeights ⟨0, by decide⟩ = 4 / 5 ∧
      A₃.spectralWeights ⟨1, by decide⟩ = 1 / 5 ∧
      A₃.spectralConcentration = 4 / 5 ∧
      (1 / 2 < A₃.spectralConcentration ∧ A₃.spectralConcentration < 1) ∧
      (0 < A₃.spectralEntropy ∧ A₃.spectralEntropy < Real.log 2) ∧
      -Real.log A₃.spectralConcentration < A₃.spectralEntropy ∧
      Real.exp (-A₃.spectralEntropy) < A₃.spectralConcentration := by
  intro A₃
  have hA₃_ne : A₃ ≠ 0 := fun h ↦ by have := congrFun (congrFun h 0) 0; norm_num [A₃] at this
  obtain ⟨hs0, hs1⟩ := singularValuesFin_diagonal_fin2 (d₀ := 2) (d₁ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hw0 : A₃.spectralWeights ⟨0, by decide⟩ = 4 / 5 := by
    rw [(spectralWeights_fin2_of_sv hs0 hs1).1]; norm_num
  have hw1 : A₃.spectralWeights ⟨1, by decide⟩ = 1 / 5 := by
    rw [(spectralWeights_fin2_of_sv hs0 hs1).2]; norm_num
  have hC : A₃.spectralConcentration = 4 / 5 := by
    rw [spectralConcentration_eq_spectralWeights_zero (by decide), hw0]
  have hr : A₃.rank = 2 := rank_two_of_pos_fin2 hs0 hs1 (by norm_num) (by norm_num)
  have hH_bounds := spectralEntropy_strict_between_fin2 hA₃_ne hr hs0 hs1
    (by norm_num) (by norm_num) (by norm_num)
  have hlog_lt : -Real.log A₃.spectralConcentration < A₃.spectralEntropy := by
    refine (spectralEntropy_ge_neg_log_spectralConcentration hA₃_ne).lt_of_ne fun heq ↦ ?_
    obtain ⟨c, -, hc⟩ := (spectralEntropy_eq_neg_log_spectralConcentration_iff hA₃_ne).mp heq.symm
    have e0 := hc ⟨0, by decide⟩ (by rw [hs0]; norm_num)
    have e1 := hc ⟨1, by decide⟩ (by rw [hs1]; norm_num)
    rw [hs0] at e0; rw [hs1] at e1; linarith
  have hexp_lt : Real.exp (-A₃.spectralEntropy) < A₃.spectralConcentration :=
    (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))
  exact ⟨hs0, hs1, hw0, hw1, hC, ⟨by linarith, by linarith⟩, hH_bounds, hlog_lt, hexp_lt⟩

/-- Non-diagonal PSD witness on `Fin 2`: `H = !![5, (3 : ℝ); 3, 5]`. -/
theorem spectralConcentration_non_diag_psd_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![5, 3; 3, 5]
    H.PosSemidef ∧ H.rank = 2 ∧ ‖H‖ = 8 ∧ H.spectralConcentration = 16 / 17 ∧
      (1 / 2 < H.spectralConcentration ∧ H.spectralConcentration < 1) ∧
      (0 < H.spectralEntropy ∧ H.spectralEntropy < Real.log 2) := by
  intro H
  let r2 := Real.sqrt 2
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_ne : r2 ≠ 0 := by positivity
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -r2⁻¹ else r2⁻¹
  have hU_mem : U ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply] <;> field_simp <;> linarith [hr2_sq]
  have hH_eq : H = U * Matrix.diagonal ![8, (2 : ℝ)] * U := by
    ext i j; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [H, U, Fin.sum_univ_two] <;>
      field_simp <;> linarith [hr2_sq]
  let Uu : unitaryGroup (Fin 2) ℝ := ⟨U, hU_mem⟩
  have hH_psd : H.PosSemidef := by
    have hD : (Matrix.diagonal ![8, (2 : ℝ)]).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    have hUt : Uᵀ = U := by ext i j; fin_cases i <;> fin_cases j <;> simp [U]
    rw [hH_eq]
    simpa only [conjTranspose_eq_transpose_of_trivial, hUt] using hD.mul_mul_conjTranspose_same U
  have ⟨hs0, hs1⟩ : H.singularValuesFin ⟨0, by decide⟩ = 8 ∧
      H.singularValuesFin ⟨1, by decide⟩ = 2 := by
    rw [hH_eq, singularValuesFin_mul_unitary _ Uu, singularValuesFin_unitary_mul Uu _]
    exact singularValuesFin_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hnorm : ‖H‖ = 8 := by rw [← singularValuesFin_zero_eq_l2_opNorm (by decide) H, hs0]
  have hr : H.rank = 2 := rank_two_of_pos_fin2 hs0 hs1 (by norm_num) (by norm_num)
  have hw0 : H.spectralWeights ⟨0, by decide⟩ = 16 / 17 := by
    rw [(spectralWeights_fin2_of_sv hs0 hs1).1]; norm_num
  have hC : H.spectralConcentration = 16 / 17 := by
    rw [spectralConcentration_eq_spectralWeights_zero (by decide), hw0]
  have hH_bounds := spectralEntropy_strict_between_fin2 (fun h0 ↦ by simp [h0] at hnorm)
    hr hs0 hs1 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hH_psd, hr, hnorm, hC, ⟨by linarith, by linarith⟩, hH_bounds⟩

/-- Strict Schur-concavity witness on `Fin 2`: `diag(2, 1)` vs `diag(3, 1)`. -/
theorem spectralEntropy_strict_schur_concavity_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (1 : ℝ)]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, (1 : ℝ)]
    TauCeti.Majorizes A.spectralWeights B.spectralWeights ∧
      B.spectralEntropy < A.spectralEntropy ∧
      A.spectralConcentration < B.spectralConcentration := by
  intro A B
  obtain ⟨hsA0, hsA1⟩ := singularValuesFin_diagonal_fin2 (d₀ := 2) (d₁ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hsB0, hsB1⟩ := singularValuesFin_diagonal_fin2 (d₀ := 3) (d₁ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hwA0 : A.spectralWeights ⟨0, by decide⟩ = 4 / 5 := by
    rw [(spectralWeights_fin2_of_sv hsA0 hsA1).1]; norm_num
  have hwA1 : A.spectralWeights ⟨1, by decide⟩ = 1 / 5 := by
    rw [(spectralWeights_fin2_of_sv hsA0 hsA1).2]; norm_num
  have hwB0 : B.spectralWeights ⟨0, by decide⟩ = 9 / 10 := by
    rw [(spectralWeights_fin2_of_sv hsB0 hsB1).1]; norm_num
  have hwB1 : B.spectralWeights ⟨1, by decide⟩ = 1 / 10 := by
    rw [(spectralWeights_fin2_of_sv hsB0 hsB1).2]; norm_num
  have hmaj : TauCeti.Majorizes A.spectralWeights B.spectralWeights := by
    have hfin2 : TauCeti.Majorizes (A.spectralWeights ∘ finCongr fin_two_min_eq.symm)
        (B.spectralWeights ∘ finCongr fin_two_min_eq.symm) := by
      have h1 : A.spectralWeights ∘ finCongr fin_two_min_eq.symm = ![4 / 5, 1 / 5] := by
        ext i; fin_cases i <;> [exact hwA0; exact hwA1]
      have h2 : B.spectralWeights ∘ finCongr fin_two_min_eq.symm = ![9 / 10, 1 / 10] := by
        ext i; fin_cases i <;> [exact hwB0; exact hwB1]
      rw [h1, h2, TauCeti.majorizes_iff_prefixSum_of_antitone
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num)
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num)]
      refine ⟨fun k ↦ ?_, by simp [Fin.sum_univ_two]; norm_num⟩
      rcases k with _ | _ | k
      · simp [TauCeti.prefixSum_zero]
      · simp [TauCeti.prefixSum_one]; norm_num
      · simp [TauCeti.prefixSum_of_le (by omega : 2 ≤ k + 2), Fin.sum_univ_two]; norm_num
    cases fin_two_min_eq; exact hfin2
  have hC : A.spectralConcentration < B.spectralConcentration := by
    rw [spectralConcentration_eq_spectralWeights_zero (by decide),
      spectralConcentration_eq_spectralWeights_zero (by decide), hwA0, hwB0]; norm_num
  have hstrict : B.spectralEntropy < A.spectralEntropy := by
    rw [spectralEntropy_fin2_of_weights hwA0 hwA1, spectralEntropy_fin2_of_weights hwB0 hwB1]
    have hsc := Real.strictConcaveOn_negMulLog.2
      (show (9 / 10 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1 / 10 : ℝ) ∈ Set.Ici 0 by norm_num)
      (by norm_num)
    have h1 := hsc (a := (7 / 8 : ℝ)) (b := (1 / 8 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have h2 := hsc (a := (1 / 8 : ℝ)) (b := (7 / 8 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hx1 : (7 / 8 : ℝ) • (9 / 10 : ℝ) + (1 / 8 : ℝ) • (1 / 10 : ℝ) = 4 / 5 := by norm_num
    have hx2 : (1 / 8 : ℝ) • (9 / 10 : ℝ) + (7 / 8 : ℝ) • (1 / 10 : ℝ) = 1 / 5 := by norm_num
    rw [hx1] at h1; rw [hx2] at h2; simp only [smul_eq_mul] at h1 h2; linarith
  exact ⟨hmaj, hstrict, hC⟩

end Witnesses

end Matrix
