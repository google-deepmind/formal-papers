/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Optimal $k$-Thresholding, Hypersimplex Convex Relaxation, and Pursuit Error Bounds

Deterministic Euclidean error-bound theory for hard thresholding, binary optimal $k$-thresholding,
hypersimplex-relaxed optimal $k$-thresholding, and support-restricted least-squares pursuit in
sparsity-constrained linear inverse problems over arbitrary finite index types, proved under
standard Lean axioms:

1. **Golden-ratio hard-thresholding inequality**: tight relative-error bound with factor
   $(\sqrt{5} + 1) / 2$ between an $s$-sparse vector and a top-$q$ magnitude restriction
   ($s \le q$).
2. **Binary $k$-selection set and hypersimplex extreme-point decomposition**: finiteness,
   compactness, support-padding existence, and constructive convex-hull decomposition of the
   hypersimplex $\Delta_k^n$ into binary $k$-selection vectors.
3. **Sparse least squares and binary optimal $k$-thresholding**: quadratic objective, Euclidean
   gradient, existence of global $k$-sparse least-squares minimizers and binary optimal
   $k$-thresholding weights, and RIP error bounds.
4. **Relaxed optimal $k$-thresholding**: existence of hypersimplex-relaxed optimal thresholding
   weights, $\ell_2$ optimality of top-magnitude supports, sharp active-union error bound, and
   general $k$-sparse binary-vector and $2$-factor corollaries.
5. **Subspace pursuit step**: existence, normal-equation orthogonality, and RIP error bound for
   support-restricted least-squares pursuit.

## Main definitions

- `PaperLib.Optimization.binarySelectionSet`, `PaperLib.Optimization.hypersimplex`: binary
  $k$-selection masks and their convex relaxation $\Delta_k^n$.
- `PaperLib.Optimization.matrixLeastSquaresObj`, `PaperLib.Optimization.IsSparseLeastSquaresMin`:
  quadratic least-squares objective and global $k$-sparse minimizers.
- `PaperLib.Optimization.IsOptimalThresholdWeight`, `PaperLib.Optimization.optimalThreshold`,
  `PaperLib.Optimization.IsRelaxedOptimalThresholdWeight`: binary and relaxed optimal
  $k$-thresholding weights and operator.
- `PaperLib.Optimization.IsSupportPursuitSol`: support-restricted least-squares pursuit solutions.

## Main results

- `PaperLib.Optimization.vecL2Norm_sub_vecRestrict_le_goldenRatio`,
  `PaperLib.Optimization.vecL2Norm_sub_bestSparseApprox_le_goldenRatio`: golden-ratio
  hard-thresholding inequalities.
- `PaperLib.Optimization.finite_binarySelectionSet`,
  `PaperLib.Optimization.binarySelectionSet_nonempty_iff`,
  `PaperLib.Optimization.isSparseVec_of_mem_binarySelectionSet`,
  `PaperLib.Optimization.exists_mem_binarySelectionSet_superset`,
  `PaperLib.Optimization.binarySelectionSet_subset_hypersimplex`,
  `PaperLib.Optimization.hypersimplex_nonempty_iff`,
  `PaperLib.Optimization.isCompact_hypersimplex`,
  `PaperLib.Optimization.exists_convex_comb_binarySelectionSet`: hypersimplex geometry and
  extreme-point decomposition.
- `PaperLib.Optimization.matrixLeastSquaresObj_add_eq`,
  `PaperLib.Optimization.hasGradientAt_matrixLeastSquaresObj`,
  `PaperLib.Optimization.exists_isSparseLeastSquaresMin`,
  `PaperLib.Optimization.exists_isOptimalThresholdWeight`,
  `PaperLib.Optimization.isSparseVec_of_isOptimalThresholdWeight`,
  `PaperLib.Optimization.vecL2Norm_mul_le_of_zero_one`,
  `PaperLib.Optimization.vecL2Norm_mul_sub_le_of_isOptimalThresholdWeight`,
  `PaperLib.Optimization.vecL2Norm_optimalThreshold_sub_le`: binary optimal $k$-thresholding
  existence and RIP error bounds.
- `PaperLib.Optimization.exists_isRelaxedOptimalThresholdWeight`,
  `PaperLib.Matrix.IsTopMagnitudeSupport.vecL2Norm_vecRestrict_le`,
  `PaperLib.Optimization.vecL2Norm_vecRestrict_le_bestSparseApprox`,
  `PaperLib.Optimization.vecL2Norm_bestSparseApprox_le`,
  `PaperLib.Optimization.vecL2Norm_vecRestrict_relaxed_sub_le_sharp`,
  `PaperLib.Optimization.vecL2Norm_vecRestrict_relaxed_sub_le`,
  `PaperLib.Optimization.vecL2Norm_vecRestrict_relaxed_sub_le_two_mul`: relaxed optimal
  $k$-thresholding existence and RIP error bounds.
- `PaperLib.Optimization.exists_isSupportPursuitSol`,
  `PaperLib.Optimization.IsSupportPursuitSol.vecRestrict_transpose_mulVec_sub_eq_zero`,
  `PaperLib.Optimization.IsSupportPursuitSol.vecL2Norm_sub_le`: subspace pursuit orthogonality and
  RIP error bound.

## References

- Y.-B. Zhao and Z.-Q. Luo, *Analysis of optimal thresholding algorithms for compressed sensing*,
  Signal Processing 187 (2021), 108148, doi:10.1016/j.sigpro.2021.108148.
- T. Blumensath and M. E. Davies, *Iterative hard thresholding for compressed sensing*, Applied and
  Computational Harmonic Analysis 27 (2009), no. 3, 265–274, doi:10.1016/j.acha.2009.04.002.
- E. J. Candès and T. Tao, *Decoding by linear programming*, IEEE Transactions on Information
  Theory 51 (2005), no. 12, 4203–4215, doi:10.1109/tit.2005.858979.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013,
  doi:10.1007/978-0-8176-4948-7.
- A. Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, SIAM, 2017,
  doi:10.1137/1.9781611974997.
* Nan Meng, Yun-Bin Zhao, Michal Kocvara, *Partial Gradient Optimal Thresholding Algorithms for
  a Class of Sparse Optimization Problems*, arXiv:2107.04319 (2021) (source licensed under CC BY
  4.0).
-/

public section
open scoped Matrix InnerProductSpace
open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def vecL2NormSq_eq_dotProduct
  vecL2NormSq_eq_zero_iff vecL2NormSq_nonneg vecL2NormSq_smul)
namespace PaperLib.Optimization

/-! ### 1. Golden-ratio hard-thresholding inequality -/
section GoldenRatio
variable {n : Type*} [Fintype n]

private lemma vecL2NormSq_sdiff_le_of_isTopMagnitudeSupport [DecidableEq n] {q s : ℕ}
    (hs : s ≤ q) {z u : n → ℝ} (hu : Matrix.IsSparseVec s u) {S : Finset n}
    (hS : Matrix.IsTopMagnitudeSupport q z S) :
    vecL2NormSq
        (Matrix.vecRestrict
          (Matrix.sparseSupport u \ Matrix.sparseSupport (Matrix.vecRestrict S z)) z) ≤
      vecL2NormSq
        (Matrix.vecRestrict
          (Matrix.sparseSupport (Matrix.vecRestrict S z) \ Matrix.sparseSupport u) z) := by
  set Λ : Finset n := Matrix.sparseSupport u
  set Ω : Finset n := Matrix.sparseSupport (Matrix.vecRestrict S z)
  obtain ⟨hScard, hSmax⟩ := Matrix.isTopMagnitudeSupport_iff.mp hS
  rw [Matrix.vecL2NormSq_vecRestrict, Matrix.vecL2NormSq_vecRestrict]
  by_cases hzero : ∃ i₀ ∈ S, z i₀ = 0
  · obtain ⟨i₀, hi₀, hzi₀⟩ := hzero
    have hvanish : ∀ j ∈ Λ \ Ω, z j ^ 2 = 0 := fun j hj ↦ by
      have hjΩ : j ∉ Ω := (Finset.mem_sdiff.mp hj).2
      by_cases hjS : j ∈ S
      · have h0 : z j = 0 := by
          by_contra hne; exact hjΩ (Matrix.mem_sparseSupport_iff.mpr (by simp [hjS, hne]))
        simp [h0]
      · have habs := hSmax i₀ hi₀ j hjS
        rw [hzi₀, abs_zero] at habs; simp [abs_nonpos_iff.mp habs]
    rw [Finset.sum_eq_zero hvanish]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · push Not at hzero
    have hΩ_eq : Ω = S := by
      ext i; simp only [Ω, Matrix.mem_sparseSupport_iff, Matrix.vecRestrict_apply]
      exact ⟨fun h ↦ by by_contra hiS; simp [hiS] at h, fun hiS ↦ by simp [hiS, hzero i hiS]⟩
    have hΛ_le : Λ.card ≤ Ω.card := by
      rw [hΩ_eq, hScard]
      exact le_min ((Matrix.isSparseVec_iff_card_sparseSupport_le.mp hu).trans hs)
        (Finset.card_le_univ Λ)
    have hcard_sdiff : (Λ \ Ω).card ≤ (Ω \ Λ).card := by
      have h1 := Finset.card_sdiff_add_card_inter Λ Ω
      have h2 := Finset.card_sdiff_add_card_inter Ω Λ
      rw [Finset.inter_comm Ω Λ] at h2; omega
    by_cases hemp : Λ \ Ω = ∅
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Λ \ Ω) (fun j ↦ z j ^ 2)
        (Finset.ne_empty_iff_nonempty.mp hemp)
      have hj₀S : j₀ ∉ S := hΩ_eq ▸ (Finset.mem_sdiff.mp hj₀).2
      refine ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
        (nsmul_le_nsmul_left (sq_nonneg (z j₀)) hcard_sdiff)).trans ?_
      refine Finset.card_nsmul_le_sum (Ω \ Λ) (fun i ↦ z i ^ 2) (z j₀ ^ 2) fun i hi ↦ ?_
      have hiS : i ∈ S := hΩ_eq ▸ (Finset.mem_sdiff.mp hi).1
      rw [← sq_abs (z j₀), ← sq_abs (z i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hSmax i hiS j₀ hj₀S) 2

omit [Fintype n] in
private lemma sum_union_three_parts [DecidableEq n] (Λ Ω : Finset n) (f : n → ℝ) :
    (∑ i ∈ Λ ∪ Ω, f i) =
      (∑ i ∈ Λ ∩ Ω, f i) + (∑ i ∈ Ω \ Λ, f i) + ∑ i ∈ Λ \ Ω, f i := by
  have h1 : (∑ i ∈ Λ ∪ Ω, f i) = (∑ i ∈ Λ \ Ω, f i) + ∑ i ∈ Ω, f i := by
    nth_rw 1 [← Finset.sdiff_union_self_eq_union]
    exact Finset.sum_union Finset.sdiff_disjoint
  have h2 : (∑ i ∈ Ω, f i) = (∑ i ∈ Ω \ Λ, f i) + ∑ i ∈ Λ ∩ Ω, f i := by
    nth_rw 1 [← Finset.sdiff_union_inter Ω Λ]
    rw [Finset.sum_union (Finset.disjoint_sdiff_inter Ω Λ), Finset.inter_comm Ω Λ]
  linarith

/-- **Golden-ratio hard-thresholding inequality** (Shen–Li 2018; Zhao–Luo 2020): for any integers
$s \le q$, any $s$-sparse vector $u \in \mathbb{R}^n$, any $z \in \mathbb{R}^n$, and any top-$q$
magnitude support $S$ of $z$, the restricted vector $z_S$ satisfies
$$\|u - z_S\|_2 \le \frac{\sqrt{5} + 1}{2}\,\|(u - z)_{\Lambda \cup \Omega}\|_2,$$
where $\Lambda = \mathrm{supp}(u)$ and $\Omega = \mathrm{supp}(z_S)$. -/
theorem vecL2Norm_sub_vecRestrict_le_goldenRatio [DecidableEq n] {q s : ℕ} (hs : s ≤ q)
    {z u : n → ℝ} (hu : Matrix.IsSparseVec s u) {S : Finset n}
    (hS : Matrix.IsTopMagnitudeSupport q z S) :
    Matrix.vecL2Norm (u - Matrix.vecRestrict S z) ≤
      ((Real.sqrt 5 + 1) / 2) *
        Matrix.vecL2Norm
          (Matrix.vecRestrict
            (Matrix.sparseSupport u ∪ Matrix.sparseSupport (Matrix.vecRestrict S z)) (u - z)) := by
  set h : n → ℝ := Matrix.vecRestrict S z
  set Λ : Finset n := Matrix.sparseSupport u
  set Ω : Finset n := Matrix.sparseSupport h
  set a : ℝ := Matrix.vecL2Norm (Matrix.vecRestrict (Λ ∩ Ω) (u - z))
  set b : ℝ := Matrix.vecL2Norm (Matrix.vecRestrict (Ω \ Λ) z)
  set c : ℝ := Matrix.vecL2Norm (Matrix.vecRestrict (Λ \ Ω) (u - z))
  have hb_ge : Matrix.vecL2Norm (Matrix.vecRestrict (Λ \ Ω) z) ≤ b := by
    dsimp only [b]; rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def]
    exact Real.sqrt_le_sqrt (vecL2NormSq_sdiff_le_of_isTopMagnitudeSupport hs hu hS)
  have hrhs_sq : vecL2NormSq (Matrix.vecRestrict (Λ ∪ Ω) (u - z)) =
      a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [Matrix.vecL2NormSq_vecRestrict, sum_union_three_parts,
      Matrix.sq_vecL2Norm, Matrix.sq_vecL2Norm, Matrix.sq_vecL2Norm,
      Matrix.vecL2NormSq_vecRestrict, Matrix.vecL2NormSq_vecRestrict,
      Matrix.vecL2NormSq_vecRestrict]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hui : u i = 0 := by
      by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (Matrix.mem_sparseSupport_iff.mpr hne)
    simp [hui]
  have hlhs_eq : vecL2NormSq (u - h) = ∑ i ∈ Λ ∪ Ω, (u - h) i ^ 2 := by
    rw [← Matrix.vecL2NormSq_vecRestrict]; congr 1
    refine (Matrix.vecRestrict_eq_self_of_support_subset fun i hi ↦ ?_).symm
    have hui : u i = 0 := by
      by_contra hne; exact hi (Finset.mem_union_left _ (Matrix.mem_sparseSupport_iff.mpr hne))
    have hhi : h i = 0 := by
      by_contra hne; exact hi (Finset.mem_union_right _ (Matrix.mem_sparseSupport_iff.mpr hne))
    simp [hui, hhi]
  have hu_sdiff : vecL2NormSq (Matrix.vecRestrict (Λ \ Ω) u) ≤ (b + c) ^ 2 := by
    have hsplit : Matrix.vecRestrict (Λ \ Ω) u =
        Matrix.vecRestrict (Λ \ Ω) (u - z) + Matrix.vecRestrict (Λ \ Ω) z := by
      rw [← Matrix.vecRestrict_add]; congr 1; ext i; simp
    have hle : Matrix.vecL2Norm (Matrix.vecRestrict (Λ \ Ω) u) ≤ b + c := by
      rw [hsplit]
      linarith [Matrix.vecL2Norm_add_le (Matrix.vecRestrict (Λ \ Ω) (u - z))
        (Matrix.vecRestrict (Λ \ Ω) z)]
    rw [← Matrix.sq_vecL2Norm]
    exact pow_le_pow_left₀ (Matrix.vecL2Norm_nonneg _) hle 2
  have hlhs_le : vecL2NormSq (u - h) ≤ a ^ 2 + b ^ 2 + (b + c) ^ 2 := by
    rw [hlhs_eq, sum_union_three_parts]
    have hp1 : (∑ i ∈ Λ ∩ Ω, (u - h) i ^ 2) = a ^ 2 := by
      rw [Matrix.sq_vecL2Norm, Matrix.vecL2NormSq_vecRestrict]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiΩ : h i ≠ 0 := Matrix.mem_sparseSupport_iff.mp (Finset.mem_inter.mp hi).2
      have hiS : i ∈ S := by by_contra hnS; simp [h, hnS] at hiΩ
      simp [h, hiS]
    have hp2 : (∑ i ∈ Ω \ Λ, (u - h) i ^ 2) = b ^ 2 := by
      rw [Matrix.sq_vecL2Norm, Matrix.vecL2NormSq_vecRestrict]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiΩ : h i ≠ 0 := Matrix.mem_sparseSupport_iff.mp (Finset.mem_sdiff.mp hi).1
      have hiS : i ∈ S := by by_contra hnS; simp [h, hnS] at hiΩ
      have hui : u i = 0 := by
        by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (Matrix.mem_sparseSupport_iff.mpr hne)
      simp [h, hiS, hui]
    have hp3 : (∑ i ∈ Λ \ Ω, (u - h) i ^ 2) =
        vecL2NormSq (Matrix.vecRestrict (Λ \ Ω) u) := by
      rw [Matrix.vecL2NormSq_vecRestrict]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hhi : h i = 0 := by
        by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (Matrix.mem_sparseSupport_iff.mpr hne)
      simp [hhi]
    linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_pos : 0 ≤ (Real.sqrt 5 + 1) / 2 := by positivity
  have hquad : a ^ 2 + b ^ 2 + (b + c) ^ 2 ≤
      ((Real.sqrt 5 + 1) / 2) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    have hid : ((Real.sqrt 5 + 1) / 2) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) -
        (a ^ 2 + b ^ 2 + (b + c) ^ 2) =
        ((Real.sqrt 5 + 1) / 2) * a ^ 2 +
          ((Real.sqrt 5 + 1) / 2) * (((Real.sqrt 5 - 1) / 2) * b - c) ^ 2 := by
      linear_combination (1 / 4 * a ^ 2 + (3 - Real.sqrt 5) / 8 * b ^ 2 + 1 / 4 * c ^ 2 +
        1 / 2 * b * c) * h5
    nlinarith [sq_nonneg a, sq_nonneg (((Real.sqrt 5 - 1) / 2) * b - c)]
  refine (sq_le_sq₀ (Matrix.vecL2Norm_nonneg _)
    (mul_nonneg hphi_pos (Matrix.vecL2Norm_nonneg _))).mp ?_
  rw [mul_pow, Matrix.sq_vecL2Norm, Matrix.sq_vecL2Norm, hrhs_sq]
  exact hlhs_le.trans hquad

/-- **Golden-ratio hard-thresholding inequality** specialized to `Matrix.bestSparseApprox q z`:
for $s \le q$ and any $s$-sparse vector $u \in \mathbb{R}^n$,
$$\|u - \mathcal{H}_q(z)\|_2 \le
  \frac{\sqrt{5} + 1}{2}\,\|(u - z)_{\mathrm{supp}(u) \cup \mathrm{supp}(\mathcal{H}_q(z))}\|_2.$$
-/
theorem vecL2Norm_sub_bestSparseApprox_le_goldenRatio [DecidableEq n] {q s : ℕ} (hs : s ≤ q)
    (z : n → ℝ) {u : n → ℝ} (hu : Matrix.IsSparseVec s u) :
    Matrix.vecL2Norm (u - Matrix.bestSparseApprox q z) ≤
      ((Real.sqrt 5 + 1) / 2) *
        Matrix.vecL2Norm
          (Matrix.vecRestrict
            (Matrix.sparseSupport u ∪ Matrix.sparseSupport (Matrix.bestSparseApprox q z))
            (u - z)) := by
  rw [Matrix.bestSparseApprox_def]
  exact vecL2Norm_sub_vecRestrict_le_goldenRatio hs hu
    (Classical.choose_spec (Matrix.exists_isTopMagnitudeSupport q z))

end GoldenRatio

/-- Benchmark witness on `Fin 2` (`z = ![1, 1]`, `u = ![0, 1]`, `q = 1`, `s = 1`) confirming
`PaperLib.Optimization.vecL2Norm_sub_bestSparseApprox_le_goldenRatio` while exhibiting a top-$1$
magnitude support $S = \{0\}$ for which hard thresholding strictly increases the distance to $u$. -/
private theorem goldenRatio_bestSparseApprox_witness_fin2 :
    let z : Fin 2 → ℝ := ![1, 1]
    let u : Fin 2 → ℝ := ![0, 1]
    Matrix.IsSparseVec 1 u ∧
      Matrix.vecL2Norm (u - Matrix.bestSparseApprox 1 z) ≤
        ((Real.sqrt 5 + 1) / 2) *
          Matrix.vecL2Norm
            (Matrix.vecRestrict
              (Matrix.sparseSupport u ∪ Matrix.sparseSupport (Matrix.bestSparseApprox 1 z))
              (u - z)) ∧
      Matrix.IsTopMagnitudeSupport 1 z {0} ∧
      Matrix.vecL2Norm (u - z) <
        Matrix.vecL2Norm (u - Matrix.vecRestrict ({0} : Finset (Fin 2)) z) := by
  dsimp only
  have hu : Matrix.IsSparseVec 1 (![0, 1] : Fin 2 → ℝ) :=
    ⟨{1}, by simp, fun j hj ↦ by fin_cases j <;> simp_all⟩
  have htop : Matrix.IsTopMagnitudeSupport 1 (![1, 1] : Fin 2 → ℝ) {0} := by
    rw [Matrix.isTopMagnitudeSupport_iff]
    exact ⟨by simp, fun i hi i' hi' ↦ by fin_cases i <;> fin_cases i' <;> simp_all⟩
  refine ⟨hu, vecL2Norm_sub_bestSparseApprox_le_goldenRatio le_rfl ![1, 1] hu, htop, ?_⟩
  have h1 : vecL2NormSq ((![0, 1] : Fin 2 → ℝ) - ![1, 1]) = 1 := by
    rw [vecL2NormSq_def, Fin.sum_univ_two]; norm_num
  have h2 : vecL2NormSq
      ((![0, 1] : Fin 2 → ℝ) - Matrix.vecRestrict ({0} : Finset (Fin 2)) ![1, 1]) = 2 := by
    rw [vecL2NormSq_def, Fin.sum_univ_two]; norm_num
  rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def, h1, h2]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### 2. Binary $k$-selection set and hypersimplex convex-hull decomposition -/
/-- The binary $k$-selection set
$\{w \in \{0, 1\}^n : \sum_{i \in n} w_i = k\}$ of indicator vectors selecting $k$ coordinates. -/
def binarySelectionSet (n : Type*) [Fintype n] (k : ℕ) : Set (n → ℝ) :=
  {w | (∀ i, w i = 0 ∨ w i = 1) ∧ ∑ i, w i = (k : ℝ)}

/-- Definitional unfolding of `PaperLib.Optimization.binarySelectionSet`. -/
lemma binarySelectionSet_def (n : Type*) [Fintype n] (k : ℕ) :
    binarySelectionSet n k = {w | (∀ i, w i = 0 ∨ w i = 1) ∧ ∑ i, w i = (k : ℝ)} := by rfl

/-- The hypersimplex $\Delta_k^n = \{w \in [0, 1]^n : \sum_{i \in n} w_i = k\}$, forming the
convex relaxation of `PaperLib.Optimization.binarySelectionSet`. -/
def hypersimplex (n : Type*) [Fintype n] (k : ℕ) : Set (n → ℝ) :=
  {w | (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∑ i, w i = (k : ℝ)}

/-- Definitional unfolding of `PaperLib.Optimization.hypersimplex`. -/
lemma hypersimplex_def (n : Type*) [Fintype n] (k : ℕ) :
    hypersimplex n k = {w | (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∑ i, w i = (k : ℝ)} := by rfl

/-- The binary $k$-selection set is finite on any finite index type. -/
theorem finite_binarySelectionSet (n : Type*) [Fintype n] (k : ℕ) :
    (binarySelectionSet n k).Finite :=
  (Set.Finite.pi fun _ : n ↦ ((Set.finite_singleton (1 : ℝ)).insert 0)).subset
    fun _ hw i _ ↦ by simpa using hw.1 i

/-- Every binary $k$-selection vector lies in the hypersimplex $\Delta_k^n$. -/
theorem binarySelectionSet_subset_hypersimplex (n : Type*) [Fintype n] (k : ℕ) :
    binarySelectionSet n k ⊆ hypersimplex n k := by
  rintro w ⟨hw01, hwsum⟩
  exact ⟨fun i ↦ by rcases hw01 i with h | h <;> simp [h], hwsum⟩

/-- The hypersimplex $\Delta_k^n$ is convex. -/
theorem convex_hypersimplex (n : Type*) [Fintype n] (k : ℕ) :
    Convex ℝ (hypersimplex n k) := by
  rintro w₁ ⟨hb₁, hs₁⟩ w₂ ⟨hb₂, hs₂⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hb₁ i, hb₂ i], by nlinarith [hb₁ i, hb₂ i]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hs₁, hs₂]
    linear_combination (k : ℝ) * hab

/-- The hypersimplex $\Delta_k^n$ is compact in $\mathbb{R}^n$. -/
theorem isCompact_hypersimplex (n : Type*) [Fintype n] (k : ℕ) :
    IsCompact (hypersimplex n k) := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {w : n → ℝ | ∑ i, w i = (k : ℝ)} :=
    isClosed_singleton.preimage (by fun_prop)
  have heq : hypersimplex n k =
      (Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) 1) ∩ {w : n → ℝ | ∑ i, w i = (k : ℝ)} := by
    ext w; simp only [hypersimplex, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc,
      Set.mem_ofPred_eq]
  rw [heq]; exact hcube.inter_right hclosed

section HypersimplexAPI
variable {n : Type*} [Fintype n]

@[grind =]
lemma mem_binarySelectionSet_iff {k : ℕ} {w : n → ℝ} :
    w ∈ binarySelectionSet n k ↔ (∀ i, w i = 0 ∨ w i = 1) ∧ ∑ i, w i = (k : ℝ) := Iff.rfl

@[grind =]
lemma mem_hypersimplex_iff {k : ℕ} {w : n → ℝ} :
    w ∈ hypersimplex n k ↔ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∑ i, w i = (k : ℝ) := Iff.rfl

/-- `PaperLib.Optimization.binarySelectionSet n k` is nonempty if and only if $k \le |n|$. -/
theorem binarySelectionSet_nonempty_iff {k : ℕ} :
    (binarySelectionSet n k).Nonempty ↔ k ≤ Fintype.card n := by
  classical
  refine ⟨fun ⟨w, hw01, hwsum⟩ ↦ ?_, fun hk ↦ ?_⟩
  · refine Nat.cast_le (α := ℝ).mp ?_; rw [← hwsum]
    calc ∑ i : n, w i ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rcases hw01 i with h | h <;> linarith
      _ = (Fintype.card n : ℝ) := by simp
  · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n))
      (n := k) (by simpa using hk)
    exact ⟨fun i ↦ if i ∈ S then 1 else 0,
      fun i ↦ by by_cases hi : i ∈ S <;> simp [hi], by simp [Finset.sum_ite_mem, hScard]⟩

/-- `PaperLib.Optimization.hypersimplex n k` is nonempty if and only if $k \le |n|$. -/
theorem hypersimplex_nonempty_iff {k : ℕ} :
    (hypersimplex n k).Nonempty ↔ k ≤ Fintype.card n := by
  refine ⟨fun ⟨w, hwb, hwsum⟩ ↦ ?_, fun hk ↦
    (binarySelectionSet_nonempty_iff.mpr hk).mono (binarySelectionSet_subset_hypersimplex n k)⟩
  refine Nat.cast_le (α := ℝ).mp ?_; rw [← hwsum]
  calc ∑ i : n, w i ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hwb i).2
    _ = (Fintype.card n : ℝ) := by simp

/-- Every vector in `PaperLib.Optimization.binarySelectionSet n k` has support of cardinality
$k$. -/
theorem card_sparseSupport_of_mem_binarySelectionSet {k : ℕ} {w : n → ℝ}
    (hw : w ∈ binarySelectionSet n k) :
    (Matrix.sparseSupport w).card = k := by
  classical
  obtain ⟨hw01, hwsum⟩ := hw
  have hsplit := (Finset.sum_add_sum_compl (Matrix.sparseSupport w) w).symm
  have h1 : (∑ i ∈ Matrix.sparseSupport w, w i) = ((Matrix.sparseSupport w).card : ℝ) := by
    calc ∑ i ∈ Matrix.sparseSupport w, w i
      _ = ∑ _i ∈ Matrix.sparseSupport w, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦
          (hw01 i).elim (fun h0 ↦ (Matrix.mem_sparseSupport_iff.mp hi h0).elim) id
      _ = ((Matrix.sparseSupport w).card : ℝ) := by simp
  have h0 : (∑ i ∈ (Matrix.sparseSupport w)ᶜ, w i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    by_contra hne; exact (Finset.mem_compl.mp hi) (Matrix.mem_sparseSupport_iff.mpr hne)
  exact Nat.cast_injective (by linarith : ((Matrix.sparseSupport w).card : ℝ) = (k : ℝ))

/-- Every vector in `PaperLib.Optimization.binarySelectionSet n k` is $k$-sparse. -/
theorem isSparseVec_of_mem_binarySelectionSet {k : ℕ} {w : n → ℝ}
    (hw : w ∈ binarySelectionSet n k) : Matrix.IsSparseVec k w :=
  Matrix.isSparseVec_iff_card_sparseSupport_le.mpr
    (card_sparseSupport_of_mem_binarySelectionSet hw).le

/-- Any finite support $S \subseteq n$ of cardinality at most $k \le |n|$ can be extended to the
support of a binary $k$-selection vector $w^* \in \mathrm{binarySelectionSet}(n, k)$. -/
theorem exists_mem_binarySelectionSet_superset {k : ℕ} {S : Finset n} (hS : S.card ≤ k)
    (hk : k ≤ Fintype.card n) :
    ∃ wStar ∈ binarySelectionSet n k, S ⊆ Matrix.sparseSupport wStar := by
  classical
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := Sᶜ) (n := k - S.card)
    (by rw [Finset.card_compl]; omega)
  have hdisj : Disjoint S E :=
    Finset.disjoint_left.mpr fun i hiS hiE ↦ (Finset.mem_compl.mp (hE_sub hiE)) hiS
  set T : Finset n := S ∪ E
  have hT_card : T.card = k := by rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega
  refine ⟨fun i ↦ if i ∈ T then 1 else 0,
    ⟨fun i ↦ by by_cases hi : i ∈ T <;> simp [hi], by simp [Finset.sum_ite_mem, hT_card]⟩,
    fun i hiS ↦ ?_⟩
  rw [Matrix.mem_sparseSupport_iff]
  have hiT : i ∈ T := Finset.mem_union_left E hiS; simp [hiT]

private noncomputable def fracSupport (w : n → ℝ) : Finset n :=
  Finset.univ.filter fun i ↦ 0 < w i ∧ w i < 1

private noncomputable def perturbHypersimplex [DecidableEq n] (w : n → ℝ) (i₁ i₂ : n) : n → ℝ :=
  let ε := min (1 - w i₁) (w i₂)
  fun i ↦ if i = i₁ then w i₁ + ε else if i = i₂ then w i₂ - ε else w i

private lemma perturbHypersimplex_mem_and_card_lt [DecidableEq n] {k : ℕ} {w : n → ℝ}
    (hw : w ∈ hypersimplex n k) {i₁ i₂ : n} (hi₁ : i₁ ∈ fracSupport w)
    (hi₂ : i₂ ∈ fracSupport w) (hne : i₁ ≠ i₂) :
    perturbHypersimplex w i₁ i₂ ∈ hypersimplex n k ∧
      (fracSupport (perturbHypersimplex w i₁ i₂)).card < (fracSupport w).card := by
  obtain ⟨hwb, hwsum⟩ := hw
  have h1 : 0 < w i₁ ∧ w i₁ < 1 := (Finset.mem_filter.mp hi₁).2
  have h2 : 0 < w i₂ ∧ w i₂ < 1 := (Finset.mem_filter.mp hi₂).2
  have hε_pos : 0 < min (1 - w i₁) (w i₂) := lt_min (by linarith) h2.1
  have hε_le1 : min (1 - w i₁) (w i₂) ≤ 1 - w i₁ := min_le_left _ _
  have hε_le2 : min (1 - w i₁) (w i₂) ≤ w i₂ := min_le_right _ _
  set w' : n → ℝ := perturbHypersimplex w i₁ i₂
  have hw'_mem : w' ∈ hypersimplex n k := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases he1 : i = i₁
      · subst he1; simp only [w', perturbHypersimplex, ↓reduceIte]
        exact ⟨by linarith, by linarith⟩
      · by_cases he2 : i = i₂
        · subst he2; simp only [w', perturbHypersimplex, he1, ↓reduceIte]
          exact ⟨by linarith, by linarith⟩
        · simp only [w', perturbHypersimplex, he1, he2, ↓reduceIte]; exact hwb i
    · have hi₂_er : i₂ ∈ (Finset.univ : Finset n).erase i₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have hs1 := (Finset.add_sum_erase Finset.univ w' (Finset.mem_univ i₁)).symm
      have hs2 := (Finset.add_sum_erase (Finset.univ.erase i₁) w' hi₂_er).symm
      have ht1 := (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₁)).symm
      have ht2 := (Finset.add_sum_erase (Finset.univ.erase i₁) w hi₂_er).symm
      have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, w' i =
          ∑ i ∈ (Finset.univ.erase i₁).erase i₂, w i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hni₂ : i ≠ i₂ := (Finset.mem_erase.mp hi).1
          have hni₁ : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [w', perturbHypersimplex, hni₁, hni₂]
      have hw'1 : w' i₁ = w i₁ + min (1 - w i₁) (w i₂) := by simp [w', perturbHypersimplex]
      have hw'2 : w' i₂ = w i₂ - min (1 - w i₁) (w i₂) := by
        simp [w', perturbHypersimplex, hne.symm]
      linarith
  refine ⟨hw'_mem, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, ?_⟩)⟩
  · by_contra hni
    have hni₁ : i ≠ i₁ := fun h ↦ hni (h ▸ hi₁)
    have hni₂ : i ≠ i₂ := fun h ↦ hni (h ▸ hi₂)
    have heq : w' i = w i := by simp [w', perturbHypersimplex, hni₁, hni₂]
    exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ (Finset.mem_filter.mp hi).2⟩)
  · intro heq
    rcases min_choice (1 - w i₁) (w i₂) with hmin1 | hmin2
    · have hw'1 : w' i₁ = 1 := by simp [w', perturbHypersimplex, hmin1]
      have hmem : i₁ ∈ fracSupport w' := heq ▸ hi₁
      linarith [(Finset.mem_filter.mp hmem).2.2]
    · have hw'2 : w' i₂ = 0 := by simp [w', perturbHypersimplex, hne.symm, hmin2]
      have hmem : i₂ ∈ fracSupport w' := heq ▸ hi₂
      linarith [(Finset.mem_filter.mp hmem).2.1]

/-- **Hypersimplex extreme-point decomposition**: every $w \in \Delta_k^n$ is a finite convex
combination of binary $k$-selection vectors in `PaperLib.Optimization.binarySelectionSet n k`. -/
theorem exists_convex_comb_binarySelectionSet {k : ℕ} {w : n → ℝ}
    (hw : w ∈ hypersimplex n k) :
    ∃ (L : ℕ) (θ : Fin L → ℝ) (v : Fin L → n → ℝ),
      (∀ l, 0 ≤ θ l) ∧ ∑ l, θ l = 1 ∧
        (∀ l, v l ∈ binarySelectionSet n k) ∧ w = ∑ l, θ l • v l := by
  classical
  have hmain : ∀ (m : ℕ) (w : n → ℝ), w ∈ hypersimplex n k → (fracSupport w).card = m →
      ∃ (L : ℕ) (θ : Fin L → ℝ) (v : Fin L → n → ℝ),
        (∀ l, 0 ≤ θ l) ∧ ∑ l, θ l = 1 ∧
          (∀ l, v l ∈ binarySelectionSet n k) ∧ w = ∑ l, θ l • v l := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hw hm
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · have hw_bin : w ∈ binarySelectionSet n k := by
          refine ⟨fun i ↦ ?_, hw.2⟩
          have hnot : ¬ (0 < w i ∧ w i < 1) := fun hmem ↦ by
            have hfi : i ∈ fracSupport w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [Finset.card_eq_zero.mp hm] at hfi; exact Finset.notMem_empty i hfi
          rcases eq_or_lt_of_le (hw.1 i).1 with heq0 | hgt0
          · exact Or.inl heq0.symm
          · exact Or.inr (le_antisymm (hw.1 i).2 (not_lt.mp fun hlt1 ↦ hnot ⟨hgt0, hlt1⟩))
        exact ⟨1, fun _ ↦ 1, fun _ ↦ w, fun _ ↦ zero_le_one, by simp, fun _ ↦ hw_bin, by simp⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
        · exfalso
          obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (hm.trans hm1.symm)
          have hi₀_mem : i₀ ∈ fracSupport w := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
          have hi₀ : 0 < w i₀ ∧ w i₀ < 1 := (Finset.mem_filter.mp hi₀_mem).2
          set B : Finset n := (Finset.univ.erase i₀).filter fun j ↦ w j = 1
          have herase_sum : ∑ j ∈ Finset.univ.erase i₀, w j = (B.card : ℝ) := by
            have h01 : ∀ j ∈ Finset.univ.erase i₀, w j = 0 ∨ w j = 1 := fun j hj ↦ by
              have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
              have hnot : ¬ (0 < w j ∧ w j < 1) := fun hmem ↦ hj_ne <| Finset.mem_singleton.mp <|
                hi₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
              rcases eq_or_lt_of_le (hw.1 j).1 with heq0 | hgt0
              · exact Or.inl heq0.symm
              · exact Or.inr (le_antisymm (hw.1 j).2 (not_lt.mp fun hlt1 ↦ hnot ⟨hgt0, hlt1⟩))
            have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i₀)
              (fun j ↦ w j = 1) w).symm
            have hs1 : ∑ j ∈ B, w j = (B.card : ℝ) := by
              calc ∑ j ∈ B, w j = ∑ _j ∈ B, (1 : ℝ) :=
                    Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
                _ = (B.card : ℝ) := by simp
            have hs0 : ∑ j ∈ (Finset.univ.erase i₀).filter (fun j ↦ ¬ w j = 1), w j = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                rcases Finset.mem_filter.mp hj with ⟨hj_er, hj_n1⟩
                exact (h01 j hj_er).elim id fun h1 ↦ (hj_n1 h1).elim
            linarith
          have htot := (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)).symm
          rw [hw.2, herase_sum] at htot
          have hBlt : B.card < k := Nat.cast_lt.mp (by linarith : (B.card : ℝ) < (k : ℝ))
          have hBle : (B.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hBlt
          linarith
        · obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (hm.symm ▸ hm2)
          have hp1 := perturbHypersimplex_mem_and_card_lt hw hi₁ hi₂ hne
          have hp2 := perturbHypersimplex_mem_and_card_lt hw hi₂ hi₁ hne.symm
          obtain ⟨L₁, θ₁, v₁, hθ₁_nn, hθ₁_sum, hv₁_bin, hw₁_eq⟩ :=
            ih _ (hm ▸ hp1.2) _ hp1.1 rfl
          obtain ⟨L₂, θ₂, v₂, hθ₂_nn, hθ₂_sum, hv₂_bin, hw₂_eq⟩ :=
            ih _ (hm ▸ hp2.2) _ hp2.1 rfl
          have h1 : 0 < w i₁ ∧ w i₁ < 1 := (Finset.mem_filter.mp hi₁).2
          have h2 : 0 < w i₂ ∧ w i₂ < 1 := (Finset.mem_filter.mp hi₂).2
          set ε₁ : ℝ := min (1 - w i₁) (w i₂)
          set ε₂ : ℝ := min (1 - w i₂) (w i₁)
          have hε₁_pos : 0 < ε₁ := lt_min (by linarith) h2.1
          have hε₂_pos : 0 < ε₂ := lt_min (by linarith) h1.1
          have hsum_pos : 0 < ε₁ + ε₂ := add_pos hε₁_pos hε₂_pos
          set α₁ : ℝ := ε₂ / (ε₁ + ε₂)
          set α₂ : ℝ := ε₁ / (ε₁ + ε₂)
          have hα₁_nn : 0 ≤ α₁ := div_nonneg hε₂_pos.le hsum_pos.le
          have hα₂_nn : 0 ≤ α₂ := div_nonneg hε₁_pos.le hsum_pos.le
          have hα_sum : α₁ + α₂ = 1 := by dsimp only [α₁, α₂]; field_simp [hsum_pos.ne']; ring
          have hw_comb : w = α₁ • perturbHypersimplex w i₁ i₂ +
              α₂ • perturbHypersimplex w i₂ i₁ := by
            ext i
            have hp1_i : perturbHypersimplex w i₁ i₂ i =
                if i = i₁ then w i₁ + ε₁ else if i = i₂ then w i₂ - ε₁ else w i := rfl
            have hp2_i : perturbHypersimplex w i₂ i₁ i =
                if i = i₂ then w i₂ + ε₂ else if i = i₁ then w i₁ - ε₂ else w i := rfl
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp1_i, hp2_i]
            by_cases he1 : i = i₁
            · simp only [he1, hne, ↓reduceIte, α₁, α₂]; field_simp [hsum_pos.ne']; ring
            · by_cases he2 : i = i₂
              · simp only [he2, hne.symm, ↓reduceIte, α₁, α₂]; field_simp [hsum_pos.ne']; ring
              · simp only [he1, he2, ↓reduceIte, α₁, α₂]; field_simp [hsum_pos.ne']; ring
          refine ⟨L₁ + L₂, Fin.addCases (fun l ↦ α₁ * θ₁ l) (fun l ↦ α₂ * θ₂ l),
            Fin.addCases v₁ v₂, ?_, ?_, ?_, ?_⟩
          · intro l; refine Fin.addCases (fun l₁ ↦ ?_) (fun l₂ ↦ ?_) l
            · simp only [Fin.addCases_left]; exact mul_nonneg hα₁_nn (hθ₁_nn l₁)
            · simp only [Fin.addCases_right]; exact mul_nonneg hα₂_nn (hθ₂_nn l₂)
          · rw [Fin.sum_univ_add]
            simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum,
              hθ₁_sum, hθ₂_sum, mul_one, hα_sum]
          · intro l; refine Fin.addCases (fun l₁ ↦ ?_) (fun l₂ ↦ ?_) l
            · simp only [Fin.addCases_left]; exact hv₁_bin l₁
            · simp only [Fin.addCases_right]; exact hv₂_bin l₂
          · rw [Fin.sum_univ_add]
            simp only [Fin.addCases_left, Fin.addCases_right, mul_smul, ← Finset.smul_sum,
              ← hw₁_eq, ← hw₂_eq, ← hw_comb]
  exact hmain (fracSupport w).card w hw rfl

end HypersimplexAPI

/-! ### 3. Sparse least squares and binary optimal $k$-thresholding -/

section SparseLeastSquares

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Quadratic least-squares objective $f(x) = \frac{1}{2}\|y - A x\|_2^2$ for
$A \in \mathbb{R}^{m \times n}$ and $y \in \mathbb{R}^m$. -/
noncomputable def matrixLeastSquaresObj (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecL2NormSq (y - A *ᵥ x)

/-- Definitional unfolding of `PaperLib.Optimization.matrixLeastSquaresObj`. -/
lemma matrixLeastSquaresObj_def (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) :
    matrixLeastSquaresObj A y x = (1 / 2 : ℝ) * vecL2NormSq (y - A *ᵥ x) := by rfl

@[simp, grind =]
lemma matrixLeastSquaresObj_zero_right (A : Matrix m n ℝ) (y : m → ℝ) :
    matrixLeastSquaresObj A y 0 = (1 / 2 : ℝ) * vecL2NormSq y := by
  simp [matrixLeastSquaresObj]

/-- `PaperLib.Optimization.matrixLeastSquaresObj` is everywhere nonnegative. -/
lemma matrixLeastSquaresObj_nonneg (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) :
    0 ≤ matrixLeastSquaresObj A y x :=
  mul_nonneg (by norm_num) (vecL2NormSq_nonneg _)

private lemma dotProduct_mulVec_right (A : Matrix m n ℝ) (r : m → ℝ) (d : n → ℝ) :
    dotProduct r (A *ᵥ d) = dotProduct (Aᵀ *ᵥ r) d := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Exact second-order Taylor expansion of `PaperLib.Optimization.matrixLeastSquaresObj`:
$$f(x + d) = f(x) + \langle -A^\top(y - Ax), d \rangle + \frac{1}{2}\|A d\|_2^2.$$ -/
theorem matrixLeastSquaresObj_add_eq (A : Matrix m n ℝ) (y : m → ℝ) (x d : n → ℝ) :
    matrixLeastSquaresObj A y (x + d) =
      matrixLeastSquaresObj A y x + dotProduct (-(Aᵀ *ᵥ (y - A *ᵥ x))) d +
        (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ d) := by
  have hsub : y - A *ᵥ (x + d) = (y - A *ᵥ x) - A *ᵥ d := by rw [Matrix.mulVec_add]; abel
  rw [matrixLeastSquaresObj_def, matrixLeastSquaresObj_def, hsub, Matrix.vecL2NormSq_sub,
    dotProduct_mulVec_right, neg_dotProduct]
  ring

private lemma vecL2NormSq_mulVec_le_sum_sq (A : Matrix m n ℝ) (d : n → ℝ) :
    vecL2NormSq (A *ᵥ d) ≤ (∑ i : m, ∑ j : n, A i j ^ 2) * vecL2NormSq d := by
  rw [vecL2NormSq_def, vecL2NormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) d

/-- The Euclidean gradient of $x \mapsto \frac{1}{2}\|y - A x\|_2^2$ on `EuclideanSpace ℝ n` at
$x_0$ is $-A^\top(y - A x_0)$. -/
theorem hasGradientAt_matrixLeastSquaresObj (A : Matrix m n ℝ) (y : m → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    HasGradientAt (fun x : EuclideanSpace ℝ n ↦ matrixLeastSquaresObj A y (WithLp.ofLp x))
      (WithLp.toLp 2 (-(Aᵀ *ᵥ (y - A *ᵥ WithLp.ofLp x₀)))) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  set M : ℝ := ∑ i : m, ∑ j : n, A i j ^ 2
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hden_pos : 0 < (1 / 2 : ℝ) * M + 1 := by linarith [hM_nn]
  refine Metric.eventually_nhds_iff.mpr
    ⟨c / ((1 / 2 : ℝ) * M + 1), div_pos hc hden_pos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hinner : @inner ℝ (EuclideanSpace ℝ n) _
      (WithLp.toLp 2 (-(Aᵀ *ᵥ (y - A *ᵥ WithLp.ofLp x₀)))) h =
      dotProduct (-(Aᵀ *ᵥ (y - A *ᵥ WithLp.ofLp x₀))) (WithLp.ofLp h) := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hrem : matrixLeastSquaresObj A y (WithLp.ofLp (x₀ + h)) -
      matrixLeastSquaresObj A y (WithLp.ofLp x₀) -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)
        (WithLp.toLp 2 (-(Aᵀ *ᵥ (y - A *ᵥ WithLp.ofLp x₀))))) h =
      (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ WithLp.ofLp h) := by
    change matrixLeastSquaresObj A y (WithLp.ofLp x₀ + WithLp.ofLp h) -
      matrixLeastSquaresObj A y (WithLp.ofLp x₀) -
      @inner ℝ (EuclideanSpace ℝ n) _
        (WithLp.toLp 2 (-(Aᵀ *ᵥ (y - A *ᵥ WithLp.ofLp x₀)))) h = _
    rw [matrixLeastSquaresObj_add_eq, hinner]; ring
  rw [hrem, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
    (vecL2NormSq_nonneg _))]
  have hnorm_sq : vecL2NormSq (WithLp.ofLp h) = ‖h‖ ^ 2 := by
    rw [← Matrix.sq_vecL2Norm, Matrix.vecL2Norm_eq_norm_toLp]
  have hquad : (1 / 2 : ℝ) * vecL2NormSq (A *ᵥ WithLp.ofLp h) ≤
      ((1 / 2 : ℝ) * M) * ‖h‖ ^ 2 := by
    have := vecL2NormSq_mulVec_le_sum_sq A (WithLp.ofLp h)
    rw [hnorm_sq] at this; linarith
  have hlin : ((1 / 2 : ℝ) * M + 1) * ‖h‖ ≤ c :=
    (le_div_iff₀' (by positivity : 0 < (1 / 2 : ℝ) * M + 1)).mp hh.le
  nlinarith [norm_nonneg h]

omit [Fintype n] in
private lemma exists_norm_sub_le_of_submodule (K : Submodule ℝ (EuclideanSpace ℝ m))
    (y₀ : EuclideanSpace ℝ m) :
    ∃ p ∈ K, ∀ q ∈ K, ‖y₀ - p‖ ≤ ‖y₀ - q‖ := by
  obtain ⟨p, hp⟩ := K.isProximinal_of_finiteDimensional y₀
  obtain ⟨hpK, hpmin⟩ :=
    (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, K.zero_mem⟩).mp hp
  exact ⟨p, hpK, hpmin⟩

private lemma exists_min_vecL2Norm_on_support (A : Matrix m n ℝ) (y : m → ℝ) (S : Finset n) :
    ∃ z : n → ℝ, (∀ i ∉ S, z i = 0) ∧
      ∀ z' : n → ℝ, (∀ i ∉ S, z' i = 0) →
        Matrix.vecL2Norm (y - A *ᵥ z) ≤ Matrix.vecL2Norm (y - A *ᵥ z') := by
  let L : (n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ m :=
    { toFun := fun z ↦ WithLp.toLp 2 (A *ᵥ z)
      map_add' := fun u v ↦ congrArg (WithLp.toLp 2) (Matrix.mulVec_add A u v)
      map_smul' := fun c v ↦ congrArg (WithLp.toLp 2) (Matrix.mulVec_smul A c v) }
  let VS : Submodule ℝ (n → ℝ) :=
    { carrier := {z | ∀ i ∉ S, z i = 0}
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ ha i hi ↦ by simp [ha i hi] }
  obtain ⟨p, hpK, hp_min⟩ := exists_norm_sub_le_of_submodule (VS.map L) (WithLp.toLp 2 y)
  obtain ⟨z, hzS, rfl⟩ := hpK
  refine ⟨z, hzS, fun z' hz'S ↦ ?_⟩
  have hnorm_eq : ∀ w : n → ℝ, Matrix.vecL2Norm (y - A *ᵥ w) = ‖WithLp.toLp 2 y - L w‖ :=
    fun w ↦ (Matrix.vecL2Norm_eq_norm_toLp (y - A *ᵥ w)).trans (congrArg norm rfl)
  rw [hnorm_eq z, hnorm_eq z']
  exact hp_min (L z') ⟨z', hz'S, rfl⟩

/-- Global $k$-sparse least-squares optimality predicate: $x^* \in \mathbb{R}^n$ is $k$-sparse and
minimizes $\frac{1}{2}\|y - A x\|_2^2$ over all $k$-sparse vectors $x \in \mathbb{R}^n$. -/
def IsSparseLeastSquaresMin (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ) (xStar : n → ℝ) : Prop :=
  Matrix.IsSparseVec k xStar ∧
    ∀ x : n → ℝ, Matrix.IsSparseVec k x →
      matrixLeastSquaresObj A y xStar ≤ matrixLeastSquaresObj A y x

/-- Definitional unfolding of `PaperLib.Optimization.IsSparseLeastSquaresMin`. -/
lemma isSparseLeastSquaresMin_def (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ) (xStar : n → ℝ) :
    IsSparseLeastSquaresMin A y k xStar =
      (Matrix.IsSparseVec k xStar ∧
        ∀ x : n → ℝ, Matrix.IsSparseVec k x →
          matrixLeastSquaresObj A y xStar ≤ matrixLeastSquaresObj A y x) := by rfl

@[grind =]
lemma isSparseLeastSquaresMin_iff {A : Matrix m n ℝ} {y : m → ℝ} {k : ℕ} {xStar : n → ℝ} :
    IsSparseLeastSquaresMin A y k xStar ↔
      Matrix.IsSparseVec k xStar ∧
        ∀ x : n → ℝ, Matrix.IsSparseVec k x →
          matrixLeastSquaresObj A y xStar ≤ matrixLeastSquaresObj A y x := Iff.rfl

/-- Every sparsity-constrained least-squares problem
$\min_{\|x\|_0 \le k} \frac{1}{2}\|y - A x\|_2^2$ admits a global minimizer. -/
theorem exists_isSparseLeastSquaresMin (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ) :
    ∃ xStar : n → ℝ, IsSparseLeastSquaresMin A y k xStar := by
  classical
  let ℱ : Finset (Finset n) := Finset.univ.filter fun S : Finset n ↦ S.card ≤ k
  let zSel : Finset n → (n → ℝ) := fun S ↦ (exists_min_vecL2Norm_on_support A y S).choose
  have hzSel : ∀ S : Finset n, (∀ i ∉ S, zSel S i = 0) ∧
      ∀ z' : n → ℝ, (∀ i ∉ S, z' i = 0) →
        Matrix.vecL2Norm (y - A *ᵥ zSel S) ≤ Matrix.vecL2Norm (y - A *ᵥ z') :=
    fun S ↦ (exists_min_vecL2Norm_on_support A y S).choose_spec
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := Finset.exists_min_image ℱ
    (fun S ↦ matrixLeastSquaresObj A y (zSel S)) ⟨∅, by simp [ℱ]⟩
  refine ⟨zSel S₀, ⟨S₀, (Finset.mem_filter.mp hS₀_mem).2, (hzSel S₀).1⟩,
    fun x ⟨S, hScard, hx0⟩ ↦ ?_⟩
  refine (hS₀_min S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard⟩)).trans ?_
  rw [matrixLeastSquaresObj_def, matrixLeastSquaresObj_def]
  have hsq : vecL2NormSq (y - A *ᵥ zSel S) ≤ vecL2NormSq (y - A *ᵥ x) := by
    rw [← Matrix.sq_vecL2Norm, ← Matrix.sq_vecL2Norm]
    exact pow_le_pow_left₀ (Matrix.vecL2Norm_nonneg _) ((hzSel S).2 x hx0) 2
  linarith

/-- Binary optimal $k$-thresholding weight predicate: $w \in \mathrm{binarySelectionSet}(n, k)$
minimizes $\|y - A(w \odot u)\|_2^2$ over all binary $k$-selection vectors. -/
def IsOptimalThresholdWeight (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ) (u w : n → ℝ) : Prop :=
  w ∈ binarySelectionSet n k ∧
    ∀ w' ∈ binarySelectionSet n k,
      vecL2NormSq (y - A *ᵥ (w * u)) ≤ vecL2NormSq (y - A *ᵥ (w' * u))

/-- Definitional unfolding of `PaperLib.Optimization.IsOptimalThresholdWeight`. -/
lemma isOptimalThresholdWeight_def (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ) (u w : n → ℝ) :
    IsOptimalThresholdWeight A y k u w =
      (w ∈ binarySelectionSet n k ∧
        ∀ w' ∈ binarySelectionSet n k,
          vecL2NormSq (y - A *ᵥ (w * u)) ≤ vecL2NormSq (y - A *ᵥ (w' * u))) := by rfl

@[grind =]
lemma isOptimalThresholdWeight_iff {A : Matrix m n ℝ} {y : m → ℝ} {k : ℕ} {u w : n → ℝ} :
    IsOptimalThresholdWeight A y k u w ↔
      w ∈ binarySelectionSet n k ∧
        ∀ w' ∈ binarySelectionSet n k,
          vecL2NormSq (y - A *ᵥ (w * u)) ≤ vecL2NormSq (y - A *ᵥ (w' * u)) := Iff.rfl

/-- Whenever $k \le |n|$, there exists an optimal binary $k$-thresholding weight for any $u$. -/
theorem exists_isOptimalThresholdWeight (A : Matrix m n ℝ) (y : m → ℝ) {k : ℕ} (u : n → ℝ)
    (hk : k ≤ Fintype.card n) :
    ∃ w : n → ℝ, IsOptimalThresholdWeight A y k u w := by
  have hne : (finite_binarySelectionSet n k).toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty _).mpr (binarySelectionSet_nonempty_iff.mpr hk)
  obtain ⟨w, hw_mem, hw_min⟩ := Finset.exists_min_image
    (finite_binarySelectionSet n k).toFinset
    (fun w' ↦ vecL2NormSq (y - A *ᵥ (w' * u))) hne
  exact ⟨w, (Set.Finite.mem_toFinset _).mp hw_mem,
    fun w' hw' ↦ hw_min w' ((Set.Finite.mem_toFinset _).mpr hw')⟩

/-- Hadamard-thresholded output $w \odot u$ of any optimal binary $k$-thresholding weight $w$ is
$k$-sparse. -/
theorem isSparseVec_of_isOptimalThresholdWeight {A : Matrix m n ℝ} {y : m → ℝ} {k : ℕ}
    {u w : n → ℝ} (hw : IsOptimalThresholdWeight A y k u w) :
    Matrix.IsSparseVec k (w * u) := by
  obtain ⟨S, hS, hw0⟩ := isSparseVec_of_mem_binarySelectionSet hw.1
  exact ⟨S, hS, fun j hj ↦ by simp [hw0 j hj]⟩

/-- Canonical optimal $k$-thresholding operator $\mathcal{Z}_k^\#(u) = w^* \odot u$ selecting an
optimal binary $k$-thresholding weight when $k \le |n|$ (and returning $0$ if $k > |n|$). -/
noncomputable def optimalThreshold (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ) (u : n → ℝ) : n → ℝ :=
  if hk : k ≤ Fintype.card n then
    (Classical.choose (exists_isOptimalThresholdWeight A y u hk)) * u
  else 0

/-- Definitional unfolding of `PaperLib.Optimization.optimalThreshold`. -/
lemma optimalThreshold_def (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ) (u : n → ℝ) :
    optimalThreshold A y k u =
      if hk : k ≤ Fintype.card n then
        (Classical.choose (exists_isOptimalThresholdWeight A y u hk)) * u
      else 0 := by rfl

/-- `PaperLib.Optimization.optimalThreshold A y k u` is always $k$-sparse. -/
theorem isSparseVec_optimalThreshold (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ) (u : n → ℝ) :
    Matrix.IsSparseVec k (optimalThreshold A y k u) := by
  rw [optimalThreshold_def]; split_ifs with hk
  · exact isSparseVec_of_isOptimalThresholdWeight
      (Classical.choose_spec (exists_isOptimalThresholdWeight A y u hk))
  · exact Matrix.isSparseVec_zero k

/-- When $k \le |n|$, `PaperLib.Optimization.optimalThreshold A y k u` is realized by an optimal
binary $k$-thresholding weight. -/
theorem exists_isOptimalThresholdWeight_optimalThreshold (A : Matrix m n ℝ) (y : m → ℝ) {k : ℕ}
    (u : n → ℝ) (hk : k ≤ Fintype.card n) :
    ∃ w : n → ℝ, IsOptimalThresholdWeight A y k u w ∧ optimalThreshold A y k u = w * u :=
  ⟨Classical.choose (exists_isOptimalThresholdWeight A y u hk),
    Classical.choose_spec (exists_isOptimalThresholdWeight A y u hk),
    by simp [optimalThreshold, hk]⟩

omit [Fintype m] in
/-- Coordinatewise contraction of `Matrix.vecL2Norm` under Hadamard multiplication by weights in
$[0, 1]$: $\|v \odot w\|_2 \le \|v\|_2$. -/
theorem vecL2Norm_mul_le_of_zero_one (v : n → ℝ) {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    Matrix.vecL2Norm (v * w) ≤ Matrix.vecL2Norm v := by
  rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def, vecL2NormSq_def, vecL2NormSq_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  dsimp only [Pi.mul_apply]
  have hw2 : w i ^ 2 ≤ 1 := by nlinarith [hw i]
  nlinarith [sq_nonneg (v i), sq_nonneg (w i)]

private lemma mul_eq_self_of_sparseSupport_subset_binary {k : ℕ} {xStar wStar : n → ℝ}
    (hwStar : wStar ∈ binarySelectionSet n k)
    (hsupp : Matrix.sparseSupport xStar ⊆ Matrix.sparseSupport wStar) :
    wStar * xStar = xStar := by
  ext i; dsimp only [Pi.mul_apply]
  by_cases hx0 : xStar i = 0
  · simp [hx0]
  · have hw_ne : wStar i ≠ 0 :=
      Matrix.mem_sparseSupport_iff.mp (hsupp (Matrix.mem_sparseSupport_iff.mpr hx0))
    rcases hwStar.1 i with h0 | h1
    · exact (hw_ne h0).elim
    · simp [h1]

private lemma vecL2Norm_mulVec_sub_le_of_residual_le {A : Matrix m n ℝ} {y : m → ℝ} {k : ℕ}
    {δ₁ : ℝ} (hAk : A.IsRestrictedIsometry k δ₁) {u w xStar wStar : n → ℝ}
    (hres : vecL2NormSq (y - A *ᵥ (w * u)) ≤ vecL2NormSq (y - A *ᵥ (wStar * u)))
    (hwStar : wStar ∈ binarySelectionSet n k)
    (hsupp : Matrix.sparseSupport xStar ⊆ Matrix.sparseSupport wStar) :
    Matrix.vecL2Norm (A *ᵥ (w * u - xStar)) ≤
      Real.sqrt (1 + δ₁) * Matrix.vecL2Norm ((xStar - u) * wStar) +
        2 * Matrix.vecL2Norm (y - A *ᵥ xStar) := by
  have hres_norm : Matrix.vecL2Norm (y - A *ᵥ (w * u)) ≤
      Matrix.vecL2Norm (y - A *ᵥ (wStar * u)) := by
    rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def]; exact Real.sqrt_le_sqrt hres
  have hwStar_x : wStar * xStar = xStar := mul_eq_self_of_sparseSupport_subset_binary hwStar hsupp
  have hdiff1 : A *ᵥ (w * u - xStar) = (y - A *ᵥ xStar) - (y - A *ᵥ (w * u)) := by
    rw [Matrix.mulVec_sub]; abel
  have hdiff2 : y - A *ᵥ (wStar * u) = (y - A *ᵥ xStar) + A *ᵥ ((xStar - u) * wStar) := by
    have hmul : (xStar - u) * wStar = xStar - wStar * u := by
      calc (xStar - u) * wStar = wStar * xStar - wStar * u := by ring
        _ = xStar - wStar * u := by rw [hwStar_x]
    rw [hmul, Matrix.mulVec_sub]; abel
  have hsp_err : Matrix.IsSparseVec k ((xStar - u) * wStar) := by
    obtain ⟨S, hS, hw0⟩ := isSparseVec_of_mem_binarySelectionSet hwStar
    exact ⟨S, hS, fun j hj ↦ by simp [hw0 j hj]⟩
  calc Matrix.vecL2Norm (A *ᵥ (w * u - xStar))
    _ ≤ Matrix.vecL2Norm (y - A *ᵥ xStar) + Matrix.vecL2Norm (y - A *ᵥ (w * u)) := by
        rw [hdiff1]; exact Matrix.vecL2Norm_sub_le _ _
    _ ≤ Matrix.vecL2Norm (y - A *ᵥ xStar) + Matrix.vecL2Norm (y - A *ᵥ (wStar * u)) :=
        add_le_add le_rfl hres_norm
    _ ≤ Matrix.vecL2Norm (y - A *ᵥ xStar) +
          (Matrix.vecL2Norm (y - A *ᵥ xStar) + Matrix.vecL2Norm (A *ᵥ ((xStar - u) * wStar))) := by
        rw [hdiff2]; exact add_le_add le_rfl (Matrix.vecL2Norm_add_le _ _)
    _ ≤ Matrix.vecL2Norm (y - A *ᵥ xStar) +
          (Matrix.vecL2Norm (y - A *ᵥ xStar) +
            Real.sqrt (1 + δ₁) * Matrix.vecL2Norm ((xStar - u) * wStar)) :=
        add_le_add le_rfl (add_le_add le_rfl (hAk.vecL2Norm_mulVec_le hsp_err))
    _ = Real.sqrt (1 + δ₁) * Matrix.vecL2Norm ((xStar - u) * wStar) +
          2 * Matrix.vecL2Norm (y - A *ᵥ xStar) := by ring

/-- **Zhao's optimal $k$-thresholding error bound** (Zhao 2020): if $A$ satisfies RIP of orders $k$
and $2k$ with constants $\delta_1$ and $\delta_2 < 1$, $w$ is an optimal binary $k$-thresholding
weight for $u$, and $w^* \in \mathrm{binarySelectionSet}(n, k)$ satisfies
$\mathrm{supp}(x^*) \subseteq \mathrm{supp}(w^*)$, then
$$\|w \odot u - x^*\|_2 \le \sqrt{\frac{1 + \delta_1}{1 - \delta_2}}\,\|(x^* - u) \odot w^*\|_2 +
  \frac{2}{\sqrt{1 - \delta_2}}\,\|y - A x^*\|_2.$$ -/
theorem vecL2Norm_mul_sub_le_of_isOptimalThresholdWeight {A : Matrix m n ℝ} {y : m → ℝ} {k : ℕ}
    {δ₁ δ₂ : ℝ} (hAk : A.IsRestrictedIsometry k δ₁) (hA2k : A.IsRestrictedIsometry (2 * k) δ₂)
    (hδ₂ : δ₂ < 1) {u w xStar wStar : n → ℝ} (hw : IsOptimalThresholdWeight A y k u w)
    (hwStar : wStar ∈ binarySelectionSet n k)
    (hsupp : Matrix.sparseSupport xStar ⊆ Matrix.sparseSupport wStar) :
    Matrix.vecL2Norm (w * u - xStar) ≤
      Real.sqrt ((1 + δ₁) / (1 - δ₂)) * Matrix.vecL2Norm ((xStar - u) * wStar) +
        (2 / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) := by
  classical
  have h1m : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  have hsq1m : 0 < Real.sqrt (1 - δ₂) := Real.sqrt_pos.mpr h1m
  have h2k_sp : Matrix.IsSparseVec (2 * k) (w * u - xStar) := by
    refine ⟨Matrix.sparseSupport w ∪ Matrix.sparseSupport wStar, ?_, fun j hj ↦ ?_⟩
    · have hc1 := card_sparseSupport_of_mem_binarySelectionSet hw.1
      have hc2 := card_sparseSupport_of_mem_binarySelectionSet hwStar
      exact (Finset.card_union_le _ _).trans (by omega)
    · have hjw : w j = 0 := by
        by_contra hne; exact hj (Finset.mem_union_left _ (Matrix.mem_sparseSupport_iff.mpr hne))
      have hjx : xStar j = 0 := by
        by_contra hne
        exact hj (Finset.mem_union_right _ (hsupp (Matrix.mem_sparseSupport_iff.mpr hne)))
      simp [hjw, hjx]
  have hlow : Real.sqrt (1 - δ₂) * Matrix.vecL2Norm (w * u - xStar) ≤
      Matrix.vecL2Norm (A *ᵥ (w * u - xStar)) := by
    rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def, ← Real.sqrt_mul h1m.le]
    exact Real.sqrt_le_sqrt (hA2k.lower_bound h2k_sp)
  have hup := vecL2Norm_mulVec_sub_le_of_residual_le hAk (hw.2 wStar hwStar) hwStar hsupp
  have hdiv : Matrix.vecL2Norm (w * u - xStar) ≤
      (Real.sqrt (1 + δ₁) * Matrix.vecL2Norm ((xStar - u) * wStar) +
        2 * Matrix.vecL2Norm (y - A *ᵥ xStar)) / Real.sqrt (1 - δ₂) :=
    (le_div_iff₀' hsq1m).mpr (hlow.trans hup)
  have h1p : 0 ≤ 1 + δ₁ := by linarith [hAk.delta_nonneg]
  calc Matrix.vecL2Norm (w * u - xStar)
    _ ≤ (Real.sqrt (1 + δ₁) * Matrix.vecL2Norm ((xStar - u) * wStar) +
          2 * Matrix.vecL2Norm (y - A *ᵥ xStar)) / Real.sqrt (1 - δ₂) := hdiv
    _ = (Real.sqrt (1 + δ₁) / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm ((xStar - u) * wStar) +
          (2 / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) := by ring
    _ = Real.sqrt ((1 + δ₁) / (1 - δ₂)) * Matrix.vecL2Norm ((xStar - u) * wStar) +
          (2 / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) := by rw [Real.sqrt_div h1p]

/-- **Zhao's optimal $k$-thresholding error bound** specialized directly to
`PaperLib.Optimization.optimalThreshold`: if $w^* \in \mathrm{binarySelectionSet}(n, k)$ satisfies
$\mathrm{supp}(x^*) \subseteq \mathrm{supp}(w^*)$, then
$$\|\mathcal{Z}_k^\#(u) - x^*\|_2 \le
  \sqrt{\frac{1 + \delta_1}{1 - \delta_2}}\,\|(x^* - u) \odot w^*\|_2 +
  \frac{2}{\sqrt{1 - \delta_2}}\,\|y - A x^*\|_2.$$ -/
theorem vecL2Norm_optimalThreshold_sub_le {A : Matrix m n ℝ} {y : m → ℝ} {k : ℕ} {δ₁ δ₂ : ℝ}
    (hAk : A.IsRestrictedIsometry k δ₁) (hA2k : A.IsRestrictedIsometry (2 * k) δ₂) (hδ₂ : δ₂ < 1)
    (u : n → ℝ) {xStar wStar : n → ℝ} (hwStar : wStar ∈ binarySelectionSet n k)
    (hsupp : Matrix.sparseSupport xStar ⊆ Matrix.sparseSupport wStar) :
    Matrix.vecL2Norm (optimalThreshold A y k u - xStar) ≤
      Real.sqrt ((1 + δ₁) / (1 - δ₂)) * Matrix.vecL2Norm ((xStar - u) * wStar) +
        (2 / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) := by
  have hk : k ≤ Fintype.card n := binarySelectionSet_nonempty_iff.mp ⟨wStar, hwStar⟩
  obtain ⟨w, hw, heq⟩ := exists_isOptimalThresholdWeight_optimalThreshold A y u hk
  rw [heq]
  exact vecL2Norm_mul_sub_le_of_isOptimalThresholdWeight hAk hA2k hδ₂ hw hwStar hsupp

end SparseLeastSquares
end PaperLib.Optimization

/-! ### 4. Relaxed optimal $k$-thresholding -/

namespace PaperLib.Matrix
open _root_.Matrix
section TopMagnitudeNorm
variable {n : Type*} [Fintype n]

/-- Top-magnitude support $\ell_2$ optimality: if $S$ is a top-$k$ magnitude support of $v$, then
$\|v_T\|_2 \le \|v_S\|_2$ for every subset $T \subseteq n$ with $|T| \le k$. -/
theorem IsTopMagnitudeSupport.vecL2Norm_vecRestrict_le [DecidableEq n] {k : ℕ}
    {v : n → ℝ} {S : Finset n} (hS : _root_.Matrix.IsTopMagnitudeSupport k v S) {T : Finset n}
    (hT : T.card ≤ k) :
    _root_.Matrix.vecL2Norm (_root_.Matrix.vecRestrict T v) ≤
      _root_.Matrix.vecL2Norm (_root_.Matrix.vecRestrict S v) := by
  obtain ⟨hScard, hSmax⟩ := _root_.Matrix.isTopMagnitudeSupport_iff.mp hS
  have hT_le_S : T.card ≤ S.card := hScard ▸ le_min hT (Finset.card_le_univ T)
  have hcard_sdiff : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm S T] at h2; omega
  have hsdiff_le : (∑ j ∈ T \ S, v j ^ 2) ≤ ∑ i ∈ S \ T, v i ^ 2 := by
    by_cases hemp : T \ S = ∅
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (T \ S) (fun j ↦ v j ^ 2)
        (Finset.ne_empty_iff_nonempty.mp hemp)
      refine ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
        (nsmul_le_nsmul_left (sq_nonneg (v j₀)) hcard_sdiff)).trans ?_
      refine Finset.card_nsmul_le_sum (S \ T) (fun i ↦ v i ^ 2) (v j₀ ^ 2) fun i hi ↦ ?_
      rw [← sq_abs (v j₀), ← sq_abs (v i)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (hSmax i (Finset.mem_sdiff.mp hi).1 j₀ (Finset.mem_sdiff.mp hj₀).2) 2
  have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T S) (f := fun i ↦ v i ^ 2)).symm
  have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter S T) (f := fun i ↦ v i ^ 2)).symm
  rw [Finset.sdiff_union_inter] at h1 h2; rw [Finset.inter_comm S T] at h2
  rw [_root_.Matrix.vecL2Norm_def, _root_.Matrix.vecL2Norm_def,
    _root_.Matrix.vecL2NormSq_vecRestrict, _root_.Matrix.vecL2NormSq_vecRestrict]
  exact Real.sqrt_le_sqrt (by linarith)

end TopMagnitudeNorm
end PaperLib.Matrix

namespace PaperLib.Optimization
section BestSparseApproxNorm
variable {n : Type*} [Fintype n]

/-- Every coordinate restriction $v_T$ with $|T| \le k$ has Euclidean norm at most that of
`Matrix.bestSparseApprox k v`. -/
theorem vecL2Norm_vecRestrict_le_bestSparseApprox [DecidableEq n] {k : ℕ} (v : n → ℝ)
    {T : Finset n} (hT : T.card ≤ k) :
    Matrix.vecL2Norm (Matrix.vecRestrict T v) ≤ Matrix.vecL2Norm (Matrix.bestSparseApprox k v) := by
  rw [Matrix.bestSparseApprox_def]
  exact PaperLib.Matrix.IsTopMagnitudeSupport.vecL2Norm_vecRestrict_le
    (Classical.choose_spec (Matrix.exists_isTopMagnitudeSupport k v)) hT

/-- `Matrix.bestSparseApprox k v` never exceeds $v$ in Euclidean norm. -/
theorem vecL2Norm_bestSparseApprox_le [DecidableEq n] (k : ℕ) (v : n → ℝ) :
    Matrix.vecL2Norm (Matrix.bestSparseApprox k v) ≤ Matrix.vecL2Norm v := by
  rw [Matrix.bestSparseApprox_def]; exact Matrix.vecL2Norm_vecRestrict_le _ v

private lemma vecL2Norm_mul_binary_le_bestSparseApprox [DecidableEq n] {k : ℕ} (v : n → ℝ)
    {w : n → ℝ} (hw01 : ∀ i, w i = 0 ∨ w i = 1) (hw_sp : Matrix.IsSparseVec k w) :
    Matrix.vecL2Norm (v * w) ≤ Matrix.vecL2Norm (Matrix.bestSparseApprox k v) := by
  have heq : v * w = Matrix.vecRestrict (Matrix.sparseSupport w) v := by
    ext i; simp only [Pi.mul_apply, Matrix.vecRestrict_apply, Matrix.mem_sparseSupport_iff]
    rcases hw01 i with h | h <;> simp [h]
  rw [heq]
  exact vecL2Norm_vecRestrict_le_bestSparseApprox v
    (Matrix.isSparseVec_iff_card_sparseSupport_le.mp hw_sp)

end BestSparseApproxNorm

section RelaxedOptimalThresholding

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Hypersimplex-relaxed optimal $k$-thresholding weight predicate:
$\overline{w} \in \Delta_k^n$ minimizes $\|y - A(\overline{w} \odot u)\|_2^2$ over all
$w' \in \Delta_k^n$. -/
def IsRelaxedOptimalThresholdWeight (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ)
    (u wBar : n → ℝ) : Prop :=
  wBar ∈ hypersimplex n k ∧
    ∀ w' ∈ hypersimplex n k,
      vecL2NormSq (y - A *ᵥ (wBar * u)) ≤ vecL2NormSq (y - A *ᵥ (w' * u))

/-- Definitional unfolding of `PaperLib.Optimization.IsRelaxedOptimalThresholdWeight`. -/
lemma isRelaxedOptimalThresholdWeight_def (A : Matrix m n ℝ) (y : m → ℝ) (k : ℕ)
    (u wBar : n → ℝ) :
    IsRelaxedOptimalThresholdWeight A y k u wBar =
      (wBar ∈ hypersimplex n k ∧
        ∀ w' ∈ hypersimplex n k,
          vecL2NormSq (y - A *ᵥ (wBar * u)) ≤ vecL2NormSq (y - A *ᵥ (w' * u))) := by rfl

@[grind =]
lemma isRelaxedOptimalThresholdWeight_iff {A : Matrix m n ℝ} {y : m → ℝ} {k : ℕ}
    {u wBar : n → ℝ} :
    IsRelaxedOptimalThresholdWeight A y k u wBar ↔
      wBar ∈ hypersimplex n k ∧
        ∀ w' ∈ hypersimplex n k,
          vecL2NormSq (y - A *ᵥ (wBar * u)) ≤ vecL2NormSq (y - A *ᵥ (w' * u)) :=
  Iff.rfl

/-- Whenever $k \le |n|$, the continuous convex-relaxed optimal $k$-thresholding subproblem over
`PaperLib.Optimization.hypersimplex n k` admits a global minimizer $\overline{w}$. -/
theorem exists_isRelaxedOptimalThresholdWeight (A : Matrix m n ℝ) (y : m → ℝ) {k : ℕ}
    (u : n → ℝ) (hk : k ≤ Fintype.card n) :
    ∃ wBar : n → ℝ, IsRelaxedOptimalThresholdWeight A y k u wBar := by
  have hcont : Continuous (fun w : n → ℝ ↦ vecL2NormSq (y - A *ᵥ (w * u))) := by
    have hfun : (fun w : n → ℝ ↦ vecL2NormSq (y - A *ᵥ (w * u))) =
        fun w ↦ ∑ i : m, (y i - ∑ j : n, A i j * (w j * u j)) ^ 2 := by
      ext w; rw [vecL2NormSq_def]; rfl
    rw [hfun]; fun_prop
  obtain ⟨wBar, hwBar_mem, hwBar_min⟩ := (isCompact_hypersimplex n k).exists_isMinOn
    (hypersimplex_nonempty_iff.mpr hk) hcont.continuousOn
  exact ⟨wBar, hwBar_mem, fun w' hw' ↦ hwBar_min hw'⟩

private lemma vecL2Norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → m → ℝ) :
    Matrix.vecL2Norm (∑ l ∈ s, f l) ≤ ∑ l ∈ s, Matrix.vecL2Norm (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.vecL2Norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Sharp relaxed optimal $k$-thresholding error bound** (Zhao 2020): if $A$ satisfies RIP of
orders $k$ and $2k$ with constants $\delta_1$ and $\delta_2 < 1$, $\overline{w}$ is a relaxed
optimal $k$-thresholding weight for $u$, $w^* \in \mathrm{binarySelectionSet}(n, k)$ satisfies
$\mathrm{supp}(x^*) \subseteq \mathrm{supp}(w^*)$, and $|\Omega| \le k$, then
$$\|(x^* - u \odot \overline{w})_{\mathrm{supp}(x^*) \cup \Omega}\|_2 \le
  \sqrt{\frac{1 + \delta_1}{1 - \delta_2}}\,\|(x^* - u) \odot w^*\|_2 +
  \frac{2}{\sqrt{1 - \delta_2}}\,\|y - A x^*\|_2 +
  \sqrt{\frac{1 + \delta_1}{1 - \delta_2}}\,\|\mathcal{H}_k(u - x^*)\|_2.$$ -/
theorem vecL2Norm_vecRestrict_relaxed_sub_le_sharp [DecidableEq n] {A : Matrix m n ℝ} {y : m → ℝ}
    {k : ℕ} {δ₁ δ₂ : ℝ} (hAk : A.IsRestrictedIsometry k δ₁)
    (hA2k : A.IsRestrictedIsometry (2 * k) δ₂) (hδ₂ : δ₂ < 1)
    {u wBar xStar wStar : n → ℝ} (hwBar : IsRelaxedOptimalThresholdWeight A y k u wBar)
    (hwStar : wStar ∈ binarySelectionSet n k)
    (hsupp : Matrix.sparseSupport xStar ⊆ Matrix.sparseSupport wStar)
    {Ω : Finset n} (hΩ : Ω.card ≤ k) :
    Matrix.vecL2Norm
        (Matrix.vecRestrict (Matrix.sparseSupport xStar ∪ Ω) (xStar - u * wBar)) ≤
      Real.sqrt ((1 + δ₁) / (1 - δ₂)) * Matrix.vecL2Norm ((xStar - u) * wStar) +
        (2 / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) +
        Real.sqrt ((1 + δ₁) / (1 - δ₂)) *
          Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) := by
  set S : Finset n := Matrix.sparseSupport xStar
  set J : Finset n := S ∪ Ω
  have hS_card : S.card ≤ k :=
    (Finset.card_le_card hsupp).trans (card_sparseSupport_of_mem_binarySelectionSet hwStar).le
  have hJ_card : J.card ≤ 2 * k := (Finset.card_union_le S Ω).trans (by omega)
  set z : n → ℝ := Matrix.vecRestrict J (wBar * u - xStar)
  set r : n → ℝ := Matrix.vecRestrict Jᶜ (wBar * u - xStar)
  have hAz_eq : A *ᵥ z = A *ᵥ (wBar * u - xStar) - A *ᵥ r := by
    have hzr := congrArg (A *ᵥ ·) (Matrix.vecRestrict_add_compl J (wBar * u - xStar))
    rw [Matrix.mulVec_add] at hzr; exact eq_sub_of_add_eq hzr
  have hA_main := vecL2Norm_mulVec_sub_le_of_residual_le hAk
    (hwBar.2 wStar (binarySelectionSet_subset_hypersimplex n k hwStar)) hwStar hsupp
  obtain ⟨L, θ, v, hθ_nn, hθ_sum, hv_bin, hwBar_eq⟩ :=
    exists_convex_comb_binarySelectionSet hwBar.1
  have hr_decomp : r = ∑ l : Fin L, θ l • Matrix.vecRestrict Jᶜ ((u - xStar) * v l) := by
    ext i
    simp only [r, Matrix.vecRestrict_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.mul_apply]
    by_cases hi : i ∈ Jᶜ
    · have hiS : i ∉ S := fun hs ↦ (Finset.mem_compl.mp hi) (Finset.mem_union_left Ω hs)
      have hx0 : xStar i = 0 := by by_contra hne; exact hiS (Matrix.mem_sparseSupport_iff.mpr hne)
      have hwBar_i : wBar i = ∑ l : Fin L, θ l * v l i := by
        simpa [Finset.sum_apply] using congrFun hwBar_eq i
      simp only [hi, ↓reduceIte, hx0, sub_zero, hwBar_i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [hi]
  have hAr_le : Matrix.vecL2Norm (A *ᵥ r) ≤
      Real.sqrt (1 + δ₁) * Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) := by
    have hmul_sum : A *ᵥ r =
        ∑ l : Fin L, θ l • (A *ᵥ Matrix.vecRestrict Jᶜ ((u - xStar) * v l)) := by
      rw [hr_decomp]; ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul_sum]
    refine (vecL2Norm_finset_sum_le Finset.univ _).trans ?_
    calc ∑ l : Fin L, Matrix.vecL2Norm (θ l • (A *ᵥ Matrix.vecRestrict Jᶜ ((u - xStar) * v l)))
      _ = ∑ l : Fin L, θ l *
            Matrix.vecL2Norm (A *ᵥ Matrix.vecRestrict Jᶜ ((u - xStar) * v l)) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.vecL2Norm_smul, abs_of_nonneg (hθ_nn l)]
      _ ≤ ∑ l : Fin L, θ l *
            (Real.sqrt (1 + δ₁) * Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar))) :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (by
            have hsp_l : Matrix.IsSparseVec k (Matrix.vecRestrict Jᶜ ((u - xStar) * v l)) := by
              obtain ⟨T, hT, hv0⟩ := isSparseVec_of_mem_binarySelectionSet (hv_bin l)
              exact ⟨T, hT, fun j hj ↦ by simp [hv0 j hj]⟩
            refine (hAk.vecL2Norm_mulVec_le hsp_l).trans
              (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
            exact (Matrix.vecL2Norm_vecRestrict_le Jᶜ _).trans
              (vecL2Norm_mul_binary_le_bestSparseApprox (u - xStar) (hv_bin l).1
                (isSparseVec_of_mem_binarySelectionSet (hv_bin l)))) (hθ_nn l)
      _ = Real.sqrt (1 + δ₁) * Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) := by
          rw [← Finset.sum_mul, hθ_sum, one_mul]
  have h1m : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  have hsq1m : 0 < Real.sqrt (1 - δ₂) := Real.sqrt_pos.mpr h1m
  have hlow : Real.sqrt (1 - δ₂) * Matrix.vecL2Norm z ≤ Matrix.vecL2Norm (A *ᵥ z) := by
    rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def, ← Real.sqrt_mul h1m.le]
    exact Real.sqrt_le_sqrt (hA2k.lower_bound ((Matrix.isSparseVec_vecRestrict J _).mono hJ_card))
  have hAz_le : Matrix.vecL2Norm (A *ᵥ z) ≤
      Real.sqrt (1 + δ₁) * Matrix.vecL2Norm ((xStar - u) * wStar) +
        2 * Matrix.vecL2Norm (y - A *ᵥ xStar) +
        Real.sqrt (1 + δ₁) * Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) := by
    rw [hAz_eq]; exact (Matrix.vecL2Norm_sub_le _ _).trans (add_le_add hA_main hAr_le)
  have hz_eq : Matrix.vecL2Norm (Matrix.vecRestrict J (xStar - u * wBar)) = Matrix.vecL2Norm z := by
    have hneg : Matrix.vecRestrict J (xStar - u * wBar) = -z := by
      dsimp only [z]; rw [← Matrix.vecRestrict_neg]; congr 1; ext i; simp [mul_comm]
    rw [hneg, Matrix.vecL2Norm_neg]
  rw [hz_eq]
  have hdiv : Matrix.vecL2Norm z ≤
      (Real.sqrt (1 + δ₁) * Matrix.vecL2Norm ((xStar - u) * wStar) +
        2 * Matrix.vecL2Norm (y - A *ᵥ xStar) +
        Real.sqrt (1 + δ₁) * Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar))) /
        Real.sqrt (1 - δ₂) :=
    (le_div_iff₀' hsq1m).mpr (hlow.trans hAz_le)
  have h1p : 0 ≤ 1 + δ₁ := by linarith [hAk.delta_nonneg]
  calc Matrix.vecL2Norm z
    _ ≤ (Real.sqrt (1 + δ₁) * Matrix.vecL2Norm ((xStar - u) * wStar) +
          2 * Matrix.vecL2Norm (y - A *ᵥ xStar) +
          Real.sqrt (1 + δ₁) * Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar))) /
          Real.sqrt (1 - δ₂) := hdiv
    _ = (Real.sqrt (1 + δ₁) / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm ((xStar - u) * wStar) +
          (2 / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) +
          (Real.sqrt (1 + δ₁) / Real.sqrt (1 - δ₂)) *
            Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) := by ring
    _ = Real.sqrt ((1 + δ₁) / (1 - δ₂)) * Matrix.vecL2Norm ((xStar - u) * wStar) +
          (2 / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) +
          Real.sqrt ((1 + δ₁) / (1 - δ₂)) *
            Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) := by rw [Real.sqrt_div h1p]

/-- **Relaxed optimal $k$-thresholding error bound for general $k$-sparse binary vectors**
(Zhao 2020): for any $k$-sparse binary vector $w^* \in \{0, 1\}^n$ with
$\mathrm{supp}(x^*) \subseteq \mathrm{supp}(w^*)$, $k \le |n|$, and $|\Omega| \le k$,
$$\|(x^* - u \odot \overline{w})_{\mathrm{supp}(x^*) \cup \Omega}\|_2 \le
  \sqrt{\frac{1 + \delta_1}{1 - \delta_2}}\,\|(x^* - u) \odot w^*\|_2 +
  \frac{2}{\sqrt{1 - \delta_2}}\,\|y - A x^*\|_2 +
  2\sqrt{\frac{1 + \delta_1}{1 - \delta_2}}\,\|\mathcal{H}_k(u - x^*)\|_2.$$ -/
theorem vecL2Norm_vecRestrict_relaxed_sub_le [DecidableEq n] {A : Matrix m n ℝ} {y : m → ℝ}
    {k : ℕ} {δ₁ δ₂ : ℝ} (hAk : A.IsRestrictedIsometry k δ₁)
    (hA2k : A.IsRestrictedIsometry (2 * k) δ₂) (hδ₂ : δ₂ < 1) (hk : k ≤ Fintype.card n)
    {u wBar xStar wStar : n → ℝ} (hwBar : IsRelaxedOptimalThresholdWeight A y k u wBar)
    (hwStar01 : ∀ i, wStar i = 0 ∨ wStar i = 1) (hwStar_sp : Matrix.IsSparseVec k wStar)
    (hsupp : Matrix.sparseSupport xStar ⊆ Matrix.sparseSupport wStar)
    {Ω : Finset n} (hΩ : Ω.card ≤ k) :
    Matrix.vecL2Norm
        (Matrix.vecRestrict (Matrix.sparseSupport xStar ∪ Ω) (xStar - u * wBar)) ≤
      Real.sqrt ((1 + δ₁) / (1 - δ₂)) * Matrix.vecL2Norm ((xStar - u) * wStar) +
        (2 / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) +
        2 * Real.sqrt ((1 + δ₁) / (1 - δ₂)) *
          Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) := by
  obtain ⟨wStar', hwStar'_bin, hsub'⟩ := exists_mem_binarySelectionSet_superset
    (Matrix.isSparseVec_iff_card_sparseSupport_le.mp hwStar_sp) hk
  have hsharp := vecL2Norm_vecRestrict_relaxed_sub_le_sharp hAk hA2k hδ₂ hwBar hwStar'_bin
    (hsupp.trans hsub') hΩ
  set d : n → ℝ := wStar' - wStar
  have hd01 : ∀ i, d i = 0 ∨ d i = 1 := fun i ↦ by
    dsimp only [d, Pi.sub_apply]
    rcases hwStar01 i with h0 | h1
    · rw [h0, sub_zero]; exact hwStar'_bin.1 i
    · have hi' : i ∈ Matrix.sparseSupport wStar' :=
        hsub' (Matrix.mem_sparseSupport_iff.mpr (by linarith))
      rcases hwStar'_bin.1 i with h0' | h1'
      · exact (Matrix.mem_sparseSupport_iff.mp hi' h0').elim
      · left; linarith
  have hd_sp : Matrix.IsSparseVec k d := by
    refine Matrix.isSparseVec_iff_card_sparseSupport_le.mpr
      ((Finset.card_le_card fun i hi ↦ ?_).trans
        (card_sparseSupport_of_mem_binarySelectionSet hwStar'_bin).le)
    have hdi : d i ≠ 0 := Matrix.mem_sparseSupport_iff.mp hi
    refine Matrix.mem_sparseSupport_iff.mpr fun hw'0 ↦ hdi ?_
    dsimp only [d, Pi.sub_apply]
    rcases hwStar01 i with h0 | h1
    · linarith
    · exact (Matrix.mem_sparseSupport_iff.mp
        (hsub' (Matrix.mem_sparseSupport_iff.mpr (by linarith))) hw'0).elim
  have hsplit : (xStar - u) * wStar' = (xStar - u) * wStar + (xStar - u) * d := by
    ext i; simp [d]; ring
  have hd_le : Matrix.vecL2Norm ((xStar - u) * d) ≤
      Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) := by
    have hneg : (xStar - u) * d = -((u - xStar) * d) := by ext i; simp; ring
    rw [hneg, Matrix.vecL2Norm_neg]
    exact vecL2Norm_mul_binary_le_bestSparseApprox (u - xStar) hd01 hd_sp
  have hmul_le : Matrix.vecL2Norm ((xStar - u) * wStar') ≤
      Matrix.vecL2Norm ((xStar - u) * wStar) +
        Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) := by
    rw [hsplit]; exact (Matrix.vecL2Norm_add_le _ _).trans (add_le_add le_rfl hd_le)
  nlinarith [mul_le_mul_of_nonneg_left hmul_le (Real.sqrt_nonneg ((1 + δ₁) / (1 - δ₂)))]

/-- **Direct $2$-factor relaxed optimal $k$-thresholding bound**: for any $k$-sparse vector
$x^* \in \mathbb{R}^n$, $k \le |n|$, and $|\Omega| \le k$,
$$\|(x^* - u \odot \overline{w})_{\mathrm{supp}(x^*) \cup \Omega}\|_2 \le
  2\sqrt{\frac{1 + \delta_1}{1 - \delta_2}}\,\|x^* - u\|_2 +
  \frac{2}{\sqrt{1 - \delta_2}}\,\|y - A x^*\|_2.$$ -/
theorem vecL2Norm_vecRestrict_relaxed_sub_le_two_mul [DecidableEq n] {A : Matrix m n ℝ}
    {y : m → ℝ} {k : ℕ} {δ₁ δ₂ : ℝ} (hAk : A.IsRestrictedIsometry k δ₁)
    (hA2k : A.IsRestrictedIsometry (2 * k) δ₂) (hδ₂ : δ₂ < 1) (hk : k ≤ Fintype.card n)
    {u wBar xStar : n → ℝ} (hwBar : IsRelaxedOptimalThresholdWeight A y k u wBar)
    (hxStar : Matrix.IsSparseVec k xStar) {Ω : Finset n} (hΩ : Ω.card ≤ k) :
    Matrix.vecL2Norm
        (Matrix.vecRestrict (Matrix.sparseSupport xStar ∪ Ω) (xStar - u * wBar)) ≤
      2 * Real.sqrt ((1 + δ₁) / (1 - δ₂)) * Matrix.vecL2Norm (xStar - u) +
        (2 / Real.sqrt (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) := by
  obtain ⟨wStar, hwStar_bin, hsupp⟩ := exists_mem_binarySelectionSet_superset
    (Matrix.isSparseVec_iff_card_sparseSupport_le.mp hxStar) hk
  have hsharp := vecL2Norm_vecRestrict_relaxed_sub_le_sharp hAk hA2k hδ₂ hwBar hwStar_bin hsupp hΩ
  have hb1 : Matrix.vecL2Norm ((xStar - u) * wStar) ≤ Matrix.vecL2Norm (xStar - u) :=
    vecL2Norm_mul_le_of_zero_one (xStar - u)
      (binarySelectionSet_subset_hypersimplex n k hwStar_bin).1
  have hb2 : Matrix.vecL2Norm (Matrix.bestSparseApprox k (u - xStar)) ≤
      Matrix.vecL2Norm (xStar - u) := by
    rw [Matrix.vecL2Norm_sub_comm xStar u]; exact vecL2Norm_bestSparseApprox_le k (u - xStar)
  have hfac_nn : 0 ≤ Real.sqrt ((1 + δ₁) / (1 - δ₂)) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hb1 hfac_nn, mul_le_mul_of_nonneg_left hb2 hfac_nn]

end RelaxedOptimalThresholding

/-! ### 5. Subspace pursuit step -/

section SubspacePursuit

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Support-restricted least-squares pursuit solution predicate: $z \in \mathbb{R}^n$ vanishes
outside $S$ and minimizes $\|y - A z\|_2$ among all vectors supported on $S$. -/
def IsSupportPursuitSol (A : Matrix m n ℝ) (y : m → ℝ) (S : Finset n) (z : n → ℝ) : Prop :=
  (∀ i ∉ S, z i = 0) ∧
    ∀ z' : n → ℝ, (∀ i ∉ S, z' i = 0) →
      Matrix.vecL2Norm (y - A *ᵥ z) ≤ Matrix.vecL2Norm (y - A *ᵥ z')

/-- Definitional unfolding of `PaperLib.Optimization.IsSupportPursuitSol`. -/
lemma isSupportPursuitSol_def (A : Matrix m n ℝ) (y : m → ℝ) (S : Finset n) (z : n → ℝ) :
    IsSupportPursuitSol A y S z =
      ((∀ i ∉ S, z i = 0) ∧
        ∀ z' : n → ℝ, (∀ i ∉ S, z' i = 0) →
          Matrix.vecL2Norm (y - A *ᵥ z) ≤ Matrix.vecL2Norm (y - A *ᵥ z')) := by rfl

@[grind =]
lemma isSupportPursuitSol_iff {A : Matrix m n ℝ} {y : m → ℝ} {S : Finset n} {z : n → ℝ} :
    IsSupportPursuitSol A y S z ↔
      (∀ i ∉ S, z i = 0) ∧
        ∀ z' : n → ℝ, (∀ i ∉ S, z' i = 0) →
          Matrix.vecL2Norm (y - A *ᵥ z) ≤ Matrix.vecL2Norm (y - A *ᵥ z') := Iff.rfl

/-- Equivalence of `PaperLib.Optimization.IsSupportPursuitSol` with squared-norm residual
minimization. -/
theorem isSupportPursuitSol_iff_vecL2NormSq {A : Matrix m n ℝ} {y : m → ℝ} {S : Finset n}
    {z : n → ℝ} :
    IsSupportPursuitSol A y S z ↔
      (∀ i ∉ S, z i = 0) ∧
        ∀ z' : n → ℝ, (∀ i ∉ S, z' i = 0) →
          vecL2NormSq (y - A *ᵥ z) ≤ vecL2NormSq (y - A *ᵥ z') := by
  refine ⟨fun ⟨hz0, hmin⟩ ↦ ⟨hz0, fun z' hz'0 ↦ ?_⟩, fun ⟨hz0, hmin⟩ ↦ ⟨hz0, fun z' hz'0 ↦ ?_⟩⟩
  · rw [← Matrix.sq_vecL2Norm, ← Matrix.sq_vecL2Norm]
    exact pow_le_pow_left₀ (Matrix.vecL2Norm_nonneg _) (hmin z' hz'0) 2
  · rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def]; exact Real.sqrt_le_sqrt (hmin z' hz'0)

/-- Every pursuit solution on a support $S$ with $|S| \le k$ is $k$-sparse. -/
lemma IsSupportPursuitSol.isSparseVec {A : Matrix m n ℝ} {y : m → ℝ} {S : Finset n} {k : ℕ}
    {z : n → ℝ} (hz : IsSupportPursuitSol A y S z) (hS : S.card ≤ k) :
    Matrix.IsSparseVec k z :=
  ⟨S, hS, hz.1⟩

/-- For every matrix $A$, right-hand side $y$, and support $S \subseteq n$, there exists a
support-restricted pursuit solution $z$ minimizing $\|y - A z\|_2$ over
$\{z : \mathrm{supp}(z) \subseteq S\}$. -/
theorem exists_isSupportPursuitSol (A : Matrix m n ℝ) (y : m → ℝ) (S : Finset n) :
    ∃ z : n → ℝ, IsSupportPursuitSol A y S z :=
  exists_min_vecL2Norm_on_support A y S

/-- Normal-equation orthogonality of a support-restricted least-squares pursuit solution:
$(A^\top(y - A z))_S = 0$. -/
theorem IsSupportPursuitSol.vecRestrict_transpose_mulVec_sub_eq_zero [DecidableEq n]
    {A : Matrix m n ℝ} {y : m → ℝ} {S : Finset n} {z : n → ℝ}
    (hz : IsSupportPursuitSol A y S z) :
    Matrix.vecRestrict S (Aᵀ *ᵥ (y - A *ᵥ z)) = 0 := by
  set g : n → ℝ := Matrix.vecRestrict S (Aᵀ *ᵥ (y - A *ᵥ z))
  have hz_sq := (isSupportPursuitSol_iff_vecL2NormSq.mp hz).2
  have hg_supp : ∀ i ∉ S, g i = 0 := fun i hi ↦ by simp [g, hi]
  have hdot : dotProduct (y - A *ᵥ z) (A *ᵥ g) = vecL2NormSq g := by
    rw [dotProduct_mulVec_right, vecL2NormSq_eq_dotProduct, dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [g, hi]
  have hquad : ∀ t : ℝ, 2 * t * vecL2NormSq g ≤
      t ^ 2 * vecL2NormSq (A *ᵥ g) := fun t ↦ by
    have hz' : ∀ i ∉ S, (z + t • g) i = 0 := fun i hi ↦ by simp [hz.1 i hi, hg_supp i hi]
    have hmin := hz_sq (z + t • g) hz'
    have hsub : y - A *ᵥ (z + t • g) = (y - A *ᵥ z) - t • (A *ᵥ g) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]; abel
    have hexp := Matrix.vecL2NormSq_sub (y - A *ᵥ z) (t • (A *ᵥ g))
    rw [hsub, hexp, dotProduct_smul, smul_eq_mul, hdot, vecL2NormSq_smul] at hmin
    linarith
  by_contra hg_ne
  have hg_pos : 0 < vecL2NormSq g :=
    lt_of_le_of_ne (vecL2NormSq_nonneg g) fun h ↦
      hg_ne (vecL2NormSq_eq_zero_iff.mp h.symm)
  set C : ℝ := vecL2NormSq (A *ᵥ g)
  have hC_nn : 0 ≤ C := vecL2NormSq_nonneg _
  set t₀ : ℝ := vecL2NormSq g / (C + 1)
  have ht₀_pos : 0 < t₀ := div_pos hg_pos (by linarith)
  have hle : 2 * vecL2NormSq g ≤ t₀ * C := by nlinarith [hquad t₀]
  have ht₀C : t₀ * C < vecL2NormSq g := by
    dsimp only [t₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-- **Foucart–Zhao subspace pursuit error bound** (Foucart 2011; Zhao 2020): if $A$ satisfies RIP
of orders $k$ and $2k$ with constants $\delta_1$ and $\delta_2 < 1$, $x^*$ and $u$ are $k$-sparse,
and $z$ is a pursuit solution on $\mathrm{supp}(u)$, then
$$\|z - x^*\|_2 \le \frac{1}{\sqrt{1 - \delta_2^2}}\,\|x^* - u\|_2 +
  \frac{\sqrt{1 + \delta_1}}{1 - \delta_2}\,\|y - A x^*\|_2.$$ -/
theorem IsSupportPursuitSol.vecL2Norm_sub_le {A : Matrix m n ℝ} {y : m → ℝ}
    {k : ℕ} {δ₁ δ₂ : ℝ} (hAk : A.IsRestrictedIsometry k δ₁)
    (hA2k : A.IsRestrictedIsometry (2 * k) δ₂) (hδ₂ : δ₂ < 1) {xStar u z : n → ℝ}
    (hxStar : Matrix.IsSparseVec k xStar) (hu : Matrix.IsSparseVec k u)
    (hz : IsSupportPursuitSol A y (Matrix.sparseSupport u) z) :
    Matrix.vecL2Norm (z - xStar) ≤
      (1 / Real.sqrt (1 - δ₂ ^ 2)) * Matrix.vecL2Norm (xStar - u) +
        (Real.sqrt (1 + δ₁) / (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) := by
  classical
  set S : Finset n := Matrix.sparseSupport u
  set T : Finset n := S ∪ Matrix.sparseSupport xStar
  have hS_card : S.card ≤ k := Matrix.isSparseVec_iff_card_sparseSupport_le.mp hu
  have hT_card : T.card ≤ 2 * k := (Finset.card_union_le _ _).trans
    (by have := Matrix.isSparseVec_iff_card_sparseSupport_le.mp hxStar; omega)
  have hzx_supp : ∀ i ∉ T, (z - xStar) i = 0 := fun i hi ↦ by
    have hzi : z i = 0 := hz.1 i fun hs ↦ hi (Finset.mem_union_left _ hs)
    have hxi : xStar i = 0 := by
      by_contra hne; exact hi (Finset.mem_union_right _ (Matrix.mem_sparseSupport_iff.mpr hne))
    simp [hzi, hxi]
  set R : ℝ := Matrix.vecL2Norm (z - xStar)
  set AS : ℝ := Matrix.vecL2Norm (Matrix.vecRestrict S (z - xStar))
  set B : ℝ := Matrix.vecL2Norm (Matrix.vecRestrict (T \ S) (z - xStar))
  set E : ℝ := Real.sqrt (1 + δ₁) * Matrix.vecL2Norm (y - A *ᵥ xStar)
  have hpyth : R ^ 2 = AS ^ 2 + B ^ 2 := by
    rw [Matrix.sq_vecL2Norm, Matrix.sq_vecL2Norm, Matrix.sq_vecL2Norm,
      ← Matrix.vecL2NormSq_vecRestrict_add_compl S (z - xStar)]
    congr 1; rw [Matrix.vecL2NormSq_vecRestrict, Matrix.vecL2NormSq_vecRestrict]
    have hsub : T \ S ⊆ Sᶜ := fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    refine (Finset.sum_subset hsub fun i hiSc hiTS ↦ ?_).symm
    simp [hzx_supp i fun hiT ↦ hiTS (Finset.mem_sdiff.mpr ⟨hiT, Finset.mem_compl.mp hiSc⟩)]
  have hB_le : B ≤ Matrix.vecL2Norm (xStar - u) := by
    have heq : Matrix.vecRestrict (T \ S) (z - xStar) =
        -(Matrix.vecRestrict (T \ S) (xStar - u)) := by
      ext i; simp only [Matrix.vecRestrict_apply, Pi.neg_apply, Pi.sub_apply]
      by_cases hi : i ∈ T \ S
      · have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hui : u i = 0 := by by_contra hne; exact hiS (Matrix.mem_sparseSupport_iff.mpr hne)
        simp [hi, hz.1 i hiS, hui]
      · simp [hi]
    dsimp only [B]; rw [heq, Matrix.vecL2Norm_neg]
    exact Matrix.vecL2Norm_vecRestrict_le (T \ S) (xStar - u)
  have hAS_le : AS ≤ δ₂ * R + E := by
    have hnorm_eq := hz.vecRestrict_transpose_mulVec_sub_eq_zero
    have hyz : y - A *ᵥ z = (y - A *ᵥ xStar) - A *ᵥ (z - xStar) := by rw [Matrix.mulVec_sub]; abel
    rw [hyz, Matrix.mulVec_sub, Matrix.vecRestrict_sub, sub_eq_zero] at hnorm_eq
    have hS_decomp : Matrix.vecRestrict S (z - xStar) =
        Matrix.vecRestrict S (Aᵀ *ᵥ (y - A *ᵥ xStar)) -
          Matrix.vecRestrict S
            (Matrix.vecRestrict T (Aᵀ *ᵥ (A *ᵥ (z - xStar))) - (z - xStar)) := by
      ext i
      by_cases hiS : i ∈ S
      · have hiT : i ∈ T := Finset.mem_union_left _ hiS
        have heqi := congrFun hnorm_eq i
        simp only [Matrix.vecRestrict_apply, hiS, ↓reduceIte] at heqi
        simp only [Matrix.vecRestrict_apply, Pi.sub_apply, hiS, hiT, ↓reduceIte, heqi]
        ring
      · simp [hiS]
    have hgram : Matrix.vecL2Norm
        (Matrix.vecRestrict S (Matrix.vecRestrict T (Aᵀ *ᵥ (A *ᵥ (z - xStar))) - (z - xStar))) ≤
        δ₂ * R :=
      (Matrix.vecL2Norm_vecRestrict_le S _).trans
        (hA2k.vecL2Norm_vecRestrict_gram_sub_le hT_card hzx_supp)
    have hnoise := hAk.vecL2Norm_vecRestrict_transpose_mulVec_le hS_card (y - A *ᵥ xStar)
    dsimp only [AS, E]; rw [hS_decomp]
    linarith [Matrix.vecL2Norm_sub_le (Matrix.vecRestrict S (Aᵀ *ᵥ (y - A *ᵥ xStar)))
      (Matrix.vecRestrict S (Matrix.vecRestrict T (Aᵀ *ᵥ (A *ᵥ (z - xStar))) - (z - xStar)))]
  have hδ₂_nn : 0 ≤ δ₂ := hA2k.delta_nonneg
  have h1m : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  have h1p : 0 < 1 + δ₂ := by linarith
  have h1m2 : 0 < 1 - δ₂ ^ 2 := by nlinarith [mul_pos h1m h1p]
  have hsq1m2 : 0 < Real.sqrt (1 - δ₂ ^ 2) := Real.sqrt_pos.mpr h1m2
  have hAS_sq : AS ^ 2 ≤ (δ₂ * R + E) ^ 2 :=
    pow_le_pow_left₀ (Matrix.vecL2Norm_nonneg _) hAS_le 2
  have hB_nn : 0 ≤ B := Matrix.vecL2Norm_nonneg _
  have hE_nn : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) (Matrix.vecL2Norm_nonneg _)
  have hcomp_sq : ((1 - δ₂ ^ 2) * R - δ₂ * E) ^ 2 ≤
      (E + Real.sqrt (1 - δ₂ ^ 2) * B) ^ 2 := by
    have hsq_id : Real.sqrt (1 - δ₂ ^ 2) ^ 2 = 1 - δ₂ ^ 2 := Real.sq_sqrt h1m2.le
    have hquad_R : (1 - δ₂ ^ 2) * R ^ 2 - 2 * δ₂ * E * R ≤ E ^ 2 + B ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hquad_R h1m2.le
    have hcross : 0 ≤ 2 * E * (Real.sqrt (1 - δ₂ ^ 2) * B) := by positivity
    nlinarith
  have hlin : (1 - δ₂ ^ 2) * R - δ₂ * E ≤ E + Real.sqrt (1 - δ₂ ^ 2) * B :=
    (abs_le_of_sq_le_sq' hcomp_sq (by positivity)).2
  have hR_bound : R ≤ ((1 + δ₂) * E + Real.sqrt (1 - δ₂ ^ 2) * B) / (1 - δ₂ ^ 2) :=
    (le_div_iff₀' h1m2).mpr (by linarith)
  have halg : ((1 + δ₂) * E + Real.sqrt (1 - δ₂ ^ 2) * B) / (1 - δ₂ ^ 2) =
      (1 / Real.sqrt (1 - δ₂ ^ 2)) * B + (1 / (1 - δ₂)) * E := by
    have hsq_id : Real.sqrt (1 - δ₂ ^ 2) * Real.sqrt (1 - δ₂ ^ 2) = 1 - δ₂ ^ 2 :=
      Real.mul_self_sqrt h1m2.le
    field_simp [h1m2.ne', hsq1m2.ne', h1m.ne']
    linear_combination B * (1 - δ₂) * hsq_id
  rw [halg] at hR_bound
  have hB_term : (1 / Real.sqrt (1 - δ₂ ^ 2)) * B ≤
      (1 / Real.sqrt (1 - δ₂ ^ 2)) * Matrix.vecL2Norm (xStar - u) :=
    mul_le_mul_of_nonneg_left hB_le (by positivity)
  have hE_eq : (1 / (1 - δ₂)) * E =
      (Real.sqrt (1 + δ₁) / (1 - δ₂)) * Matrix.vecL2Norm (y - A *ᵥ xStar) := by
    dsimp only [E]; ring
  linarith

end SubspacePursuit

end PaperLib.Optimization
