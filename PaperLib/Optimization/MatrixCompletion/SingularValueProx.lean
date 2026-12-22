module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.NuclearNorm
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Generalized Singular Value Thresholding and Spectral Proximal Operators

This module develops generalized spectral sums (`Matrix.spectralSum`), generalized singular value
thresholding (`Matrix.spectralThreshold`), Parseval–Frobenius error identities, and global
optimality theorems for spectrally regularized matrix proximal problems under standard Lean axioms.

Given a real `m × n` matrix `A` with ordered thin singular value decomposition `D` and a scalar
spectral penalty `φ : ℝ → ℝ`, applying `spectralThreshold D p` with a nonnegative, nonincreasing
profile `p : Fin (min m n) → ℝ` yields a matrix whose ordered singular values are `p` and whose
squared Frobenius distance to `A` is `∑ i, (D.s i - p i) ^ 2`. Combining this Parseval–Frobenius
identity with the singular-value Hoffman–Wielandt inequality proves the Generalized Singular Value
Thresholding (GSVT) optimality theorem of Lu, Zhu, Xu, Yan, Lin, and Zhou (2014, 2016), together
with its monotone scalar proximal map corollary and the nuclear-norm soft-thresholding (SVT)
specialization of Cai, Candès, and Shen (2010).

## Main declarations

* `Matrix.spectralSum`, `Matrix.spectralSum_def`, `Matrix.spectralSum_apply`,
  `Matrix.spectralSum_zero`, `Matrix.spectralSum_id_eq_nuclearNorm`,
  `Matrix.spectralSum_nonneg`, `Matrix.spectralSum_mono`, `Matrix.spectralSum_transpose`:
  spectral sum `∑ i : Fin (min n m), φ (σᵢ(M))`, its nuclear-norm specialization at `φ = id`,
  nonnegativity, monotonicity, and transposition invariance.
* `Matrix.spectralThreshold`, `Matrix.spectralThreshold_def`, `Matrix.spectralThreshold_eq_mul`,
  `Matrix.spectralThreshold_apply`, `Matrix.spectralThreshold_eq_sum_vecMulVec`: generalized
  singular value thresholding operator `D.U * Matrix.diagonal p * D.Vᵀ` and rank-one expansion.
* `Matrix.frobenius_norm_sq_orthonormal_mul_diagonal_mul_transpose`,
  `Matrix.frobenius_norm_sq_sub_spectralThreshold`: Parseval–Frobenius identity for orthonormal
  factors and exact squared Frobenius error
  `‖A - spectralThreshold D p‖_F ^ 2 = ∑ i, (D.s i - p i) ^ 2`.
* `Matrix.isOrderedThinSVD_spectralThreshold`, `Matrix.spectralSum_spectralThreshold`: preservation
  of `CompactSVD.IsOrderedThinSVD` and exact spectral sum evaluation under nonnegative
  nonincreasing thresholding profiles.
* `Matrix.isMinOn_spectralSum_add_half_frobenius_sq`,
  `Matrix.isMinOn_spectralSum_add_half_frobenius_sq_of_monotone`,
  `Matrix.isMinOn_nuclearNorm_add_half_frobenius_sq`: global proximal optimality for GSVT, monotone
  scalar proximal maps, and nuclear-norm soft-thresholding.
* `Matrix.gsvt_diagonal_witness_fin_two`,
  `Matrix.not_isOrderedThinSVD_spectralThreshold_of_not_antitone`: explicit `Fin 2` non-vacuity,
  strict objective improvement, and `Antitone`-sharpness witnesses.

## References

* Zhi-Yong Wang, Hing Cheung So, *A framework to generate sparsity-inducing regularizers for
  enhanced low-rank matrix completion*, arXiv:2310.04954 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Generalized Spectral Sums (`Matrix.spectralSum`) -/

section SpectralSum

/-- Spectral sum `∑ i : Fin (min n m), φ (σᵢ(M))` of a real `m × n` matrix `M` with respect to
a scalar spectral function `φ : ℝ → ℝ`. -/
noncomputable def spectralSum {m n : ℕ} (φ : ℝ → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin (min n m), φ ((Matrix.toEuclideanLin M).singularValues i)

/-- Definitional expansion of `Matrix.spectralSum`. -/
theorem spectralSum_def {m n : ℕ} (φ : ℝ → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    spectralSum φ M = ∑ i : Fin (min n m), φ ((Matrix.toEuclideanLin M).singularValues i) :=
  rfl

@[simp, grind =]
theorem spectralSum_apply {m n : ℕ} (φ : ℝ → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    spectralSum φ M = ∑ i : Fin (min n m), φ ((Matrix.toEuclideanLin M).singularValues i) :=
  rfl

/-- The spectral sum of the zero matrix equals `(min n m : ℝ) * φ 0`. -/
theorem spectralSum_zero {m n : ℕ} (φ : ℝ → ℝ) :
    spectralSum φ (0 : Matrix (Fin m) (Fin n) ℝ) = (min n m : ℝ) * φ 0 := by
  simp

/-- For `φ = id`, the spectral sum coincides with `Matrix.nuclearNorm`. -/
theorem spectralSum_id_eq_nuclearNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    spectralSum id M = Matrix.nuclearNorm M := by
  rw [spectralSum_def, Matrix.nuclearNorm_eq_sum_singularValues, Fintype.card_fin]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE (min_le_left n m))))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective (min_le_left n m) h]
    rfl
  · intro k _ hk
    have hle : min n m ≤ k.val := by
      by_contra hlt
      exact hk (Finset.mem_image.mpr
        ⟨⟨k.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hrank : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin M)) ≤ k.val := by
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
      have hm : M.rank ≤ m := by simpa only [Fintype.card_fin] using M.rank_le_card_height
      omega
    exact (LinearMap.singularValues_eq_zero_iff_le_finrank_range
      (Matrix.toEuclideanLin M)).mpr hrank

/-- Nonnegativity of `Matrix.spectralSum` when `φ` is nonnegative on `[0, ∞)`. -/
theorem spectralSum_nonneg {m n : ℕ} {φ : ℝ → ℝ} (hφ : ∀ x ≥ 0, 0 ≤ φ x)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ spectralSum φ M := by
  rw [spectralSum_def]
  exact Finset.sum_nonneg fun i _ ↦ hφ _ ((Matrix.toEuclideanLin M).singularValues_nonneg i)

/-- Pointwise monotonicity of `Matrix.spectralSum` with respect to `φ` on `[0, ∞)`. -/
theorem spectralSum_mono {m n : ℕ} {φ₁ φ₂ : ℝ → ℝ} (hφ : ∀ x ≥ 0, φ₁ x ≤ φ₂ x)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    spectralSum φ₁ M ≤ spectralSum φ₂ M := by
  rw [spectralSum_def, spectralSum_def]
  exact Finset.sum_le_sum fun i _ ↦ hφ _ ((Matrix.toEuclideanLin M).singularValues_nonneg i)

/-- Transposition invariance of `Matrix.spectralSum`: `spectralSum φ Mᵀ = spectralSum φ M`. -/
theorem spectralSum_transpose {m n : ℕ} (φ : ℝ → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    spectralSum φ Mᵀ = spectralSum φ M := by
  rw [spectralSum_def, spectralSum_def]
  have hadj : (Matrix.toEuclideanLin Mᵀ).singularValues =
      (Matrix.toEuclideanLin M).singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [hadj]
  exact Fintype.sum_equiv (finCongr (min_comm m n)) _ _ fun _ ↦ rfl

end SpectralSum

/-! ### 2. Generalized Spectral Thresholding and Parseval–Frobenius Identities -/

section SpectralThreshold

/-- Generalized spectral thresholding operator applied to a thin SVD `D` with shrunk singular-value
profile `p : Fin (min m n) → ℝ`, reconstructing `D.U * Matrix.diagonal p * D.Vᵀ`. -/
def spectralThreshold {m n : ℕ} (D : CompactSVD m n (min m n)) (p : Fin (min m n) → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (CompactSVD.mk D.U p D.V).eval

/-- Definitional expansion of `Matrix.spectralThreshold`. -/
theorem spectralThreshold_def {m n : ℕ} (D : CompactSVD m n (min m n))
    (p : Fin (min m n) → ℝ) :
    spectralThreshold D p = (CompactSVD.mk D.U p D.V).eval :=
  rfl

/-- Matrix-product formula `D.U * Matrix.diagonal p * D.Vᵀ` for `Matrix.spectralThreshold`. -/
theorem spectralThreshold_eq_mul {m n : ℕ} (D : CompactSVD m n (min m n))
    (p : Fin (min m n) → ℝ) :
    spectralThreshold D p = D.U * Matrix.diagonal p * D.Vᵀ :=
  rfl

@[simp, grind =]
theorem spectralThreshold_apply {m n : ℕ} (D : CompactSVD m n (min m n))
    (p : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    spectralThreshold D p i j = ∑ k : Fin (min m n), D.U i k * p k * D.V j k :=
  CompactSVD.eval_apply ⟨D.U, p, D.V⟩ i j

/-- Rank-one outer-product expansion of `Matrix.spectralThreshold`. -/
theorem spectralThreshold_eq_sum_vecMulVec {m n : ℕ} (D : CompactSVD m n (min m n))
    (p : Fin (min m n) → ℝ) :
    spectralThreshold D p =
      ∑ k : Fin (min m n), p k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) :=
  (CompactSVD.mk D.U p D.V).eval_eq_sum_vecMulVec

open scoped Matrix.Norms.Frobenius in
/-- **Orthonormal-factor Frobenius Parseval identity**: for any matrices `U` and `V` with
orthonormal columns and any real vector `d : Fin r → ℝ`,
`‖U * Matrix.diagonal d * Vᵀ‖_F ^ 2 = ∑ k : Fin r, d k ^ 2`. -/
theorem frobenius_norm_sq_orthonormal_mul_diagonal_mul_transpose {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (d : Fin r → ℝ) :
    ‖U * Matrix.diagonal d * Vᵀ‖ ^ 2 = ∑ k : Fin r, d k ^ 2 := by
  have hUgram : Uᵀ * U = 1 := (Matrix.isOrthonormalCols_iff).mp hU
  have hVgram : Vᵀ * V = 1 := (Matrix.isOrthonormalCols_iff).mp hV
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmul :
      (U * Matrix.diagonal d * Vᵀ)ᵀ * (U * Matrix.diagonal d * Vᵀ) =
        V * Matrix.diagonal (fun k ↦ d k ^ 2) * Vᵀ := by
    calc
      (U * Matrix.diagonal d * Vᵀ)ᵀ * (U * Matrix.diagonal d * Vᵀ)
          = V * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Vᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
      _ = V * (Matrix.diagonal d * Matrix.diagonal d) * Vᵀ := by
            rw [hUgram, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun k ↦ d k ^ 2) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 3
            funext k
            exact (sq (d k)).symm
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVgram, Matrix.one_mul,
    Matrix.trace_diagonal]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius error of spectral thresholding**: if `D` is an ordered thin SVD of `A`, then
`‖A - spectralThreshold D p‖_F ^ 2 = ∑ i : Fin (min m n), (D.s i - p i) ^ 2`. -/
theorem frobenius_norm_sq_sub_spectralThreshold {m n : ℕ} {D : CompactSVD m n (min m n)}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD A) (p : Fin (min m n) → ℝ) :
    ‖A - spectralThreshold D p‖ ^ 2 = ∑ i : Fin (min m n), (D.s i - p i) ^ 2 := by
  rcases (CompactSVD.isOrderedThinSVD_iff D A).mp hD with ⟨hDc, _⟩
  rcases (CompactSVD.isCompactSVD_iff D A).mp hDc with ⟨hU, hV, _, hA⟩
  have hsub : A - spectralThreshold D p = D.U * Matrix.diagonal (fun i ↦ D.s i - p i) * D.Vᵀ := by
    rw [hA, CompactSVD.eval_def, spectralThreshold_eq_mul, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.diagonal_sub]
  rw [hsub]
  exact frobenius_norm_sq_orthonormal_mul_diagonal_mul_transpose
    ((Matrix.isOrthonormalCols_iff).mpr hU) ((Matrix.isOrthonormalCols_iff).mpr hV)
    (fun i ↦ D.s i - p i)

/-- Applying spectral thresholding with a nonnegative, nonincreasing profile `p` to an ordered
thin SVD `D` produces an ordered thin SVD `(CompactSVD.mk D.U p D.V)` of
`spectralThreshold D p`. -/
theorem isOrderedThinSVD_spectralThreshold {m n : ℕ} {D : CompactSVD m n (min m n)}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD A) {p : Fin (min m n) → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) :
    (CompactSVD.mk D.U p D.V).IsOrderedThinSVD (spectralThreshold D p) := by
  rcases (CompactSVD.isOrderedThinSVD_iff D A).mp hD with ⟨hDc, _⟩
  rcases (CompactSVD.isCompactSVD_iff D A).mp hDc with ⟨hU, hV, _, _⟩
  rw [CompactSVD.isOrderedThinSVD_iff, CompactSVD.isCompactSVD_iff]
  exact ⟨⟨hU, hV, hp_nonneg, rfl⟩, hp_anti⟩

/-- For any ordered thin SVD `D` of `A` and any nonnegative, nonincreasing profile `p`, the
spectral sum of `spectralThreshold D p` with respect to `φ` equals `∑ i, φ (p i)`. -/
theorem spectralSum_spectralThreshold {m n : ℕ} (φ : ℝ → ℝ) {D : CompactSVD m n (min m n)}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD A) {p : Fin (min m n) → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) :
    spectralSum φ (spectralThreshold D p) = ∑ i : Fin (min m n), φ (p i) := by
  have hThresh : (CompactSVD.mk D.U p D.V).IsOrderedThinSVD (spectralThreshold D p) :=
    isOrderedThinSVD_spectralThreshold hD hp_nonneg hp_anti
  rw [spectralSum_def]
  refine Fintype.sum_equiv (finCongr (min_comm n m)) _ _ fun i ↦ ?_
  have hsv := (hThresh.singularValues_eq (finCongr (min_comm n m) i)).symm
  simpa only [finCongr_apply, Fin.val_cast] using congrArg φ hsv

end SpectralThreshold

/-! ### 3. GSVT Optimality Theorem and Soft-Thresholding Specializations -/

section ProximalOptimality

private lemma scalar_softThreshold_prox {lam s y : ℝ} (hy : 0 ≤ y) :
    lam * max 0 (s - lam) + (s - max 0 (s - lam)) ^ 2 / 2 ≤ lam * y + (s - y) ^ 2 / 2 := by
  rcases le_total s lam with hsl | hls
  · rw [max_eq_left (sub_nonpos.mpr hsl)]
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hsl), sq_nonneg y]
  · rw [max_eq_right (sub_nonneg.mpr hls)]
    nlinarith [sq_nonneg (y - (s - lam))]

open scoped Matrix.Norms.Frobenius in
/-- **Generalized Singular Value Thresholding (GSVT) Optimality Theorem**: if `D` is an ordered
thin SVD of `A` and `p : Fin (min m n) → ℝ` is nonnegative, nonincreasing, and minimizes the
scalar proximal objective `y ↦ lam * φ y + (D.s i - y) ^ 2 / 2` on `[0, ∞)` at each index `i`,
then `spectralThreshold D p` is a global minimizer on `Matrix (Fin m) (Fin n) ℝ` of
`M ↦ lam * spectralSum φ M + ‖A - M‖_F ^ 2 / 2`. -/
theorem isMinOn_spectralSum_add_half_frobenius_sq {m n : ℕ} (φ : ℝ → ℝ) (lam : ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} {D : CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD A)
    {p : Fin (min m n) → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_anti : Antitone p)
    (hp_prox : ∀ i, ∀ y ≥ 0,
      lam * φ (p i) + (D.s i - p i) ^ 2 / 2 ≤ lam * φ y + (D.s i - y) ^ 2 / 2) :
    IsMinOn (fun M : Matrix (Fin m) (Fin n) ℝ ↦ lam * spectralSum φ M + ‖A - M‖ ^ 2 / 2)
      Set.univ (spectralThreshold D p) := by
  rw [isMinOn_univ_iff]
  intro M
  rw [spectralSum_spectralThreshold φ hD hp_nonneg hp_anti,
    frobenius_norm_sq_sub_spectralThreshold hD p]
  have hspecM :
      spectralSum φ M =
        ∑ i : Fin (min m n), φ ((Matrix.toEuclideanLin M).singularValues i) := by
    rw [spectralSum_def]
    refine Fintype.sum_equiv (finCongr (min_comm n m)) _ _ fun i ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
  have hhw :
      ∑ i : Fin (min m n), (D.s i - (Matrix.toEuclideanLin M).singularValues i) ^ 2 ≤
        ‖A - M‖ ^ 2 := by
    have hraw := Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A M
      (k := min (Fintype.card (Fin n)) (Fintype.card (Fin m)))
    have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min m n := by
      rw [Fintype.card_fin, Fintype.card_fin, min_comm]
    refine le_trans ?_ hraw
    refine (Fintype.sum_equiv (finCongr hcard.symm) _ _ fun i ↦ ?_).le
    simp only [finCongr_apply, Fin.val_cast, hD.singularValues_eq i]
  have hpoint :
      ∑ i : Fin (min m n), (lam * φ (p i) + (D.s i - p i) ^ 2 / 2) ≤
        ∑ i : Fin (min m n),
          (lam * φ ((Matrix.toEuclideanLin M).singularValues i) +
            (D.s i - (Matrix.toEuclideanLin M).singularValues i) ^ 2 / 2) :=
    Finset.sum_le_sum fun i _ ↦
      hp_prox i _ ((Matrix.toEuclideanLin M).singularValues_nonneg i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hspecM] at hpoint
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Monotone Scalar Proximal Map Corollary**: if `P : ℝ → ℝ` is monotone with `P 0 = 0` and
minimizes the scalar proximal objective `y ↦ lam * φ y + (s - y) ^ 2 / 2` on `[0, ∞)` for every
`s ≥ 0`, then `spectralThreshold D (fun i ↦ P (D.s i))` globally minimizes
`M ↦ lam * spectralSum φ M + ‖A - M‖_F ^ 2 / 2` on `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isMinOn_spectralSum_add_half_frobenius_sq_of_monotone {m n : ℕ} (φ : ℝ → ℝ) (lam : ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} {D : CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD A)
    (P : ℝ → ℝ) (hP_mono : Monotone P) (hP_zero : P 0 = 0)
    (hP_prox : ∀ s ≥ 0, ∀ y ≥ 0,
      lam * φ (P s) + (s - P s) ^ 2 / 2 ≤ lam * φ y + (s - y) ^ 2 / 2) :
    IsMinOn (fun M : Matrix (Fin m) (Fin n) ℝ ↦ lam * spectralSum φ M + ‖A - M‖ ^ 2 / 2)
      Set.univ (spectralThreshold D (fun i ↦ P (D.s i))) := by
  have hp_nonneg : ∀ i : Fin (min m n), 0 ≤ P (D.s i) := fun i ↦ by
    rw [← hP_zero]
    exact hP_mono (hD.1.2.2.1 i)
  have hp_anti : Antitone (fun i : Fin (min m n) ↦ P (D.s i)) :=
    fun _ _ hij ↦ hP_mono (hD.2 hij)
  have hp_prox : ∀ i : Fin (min m n), ∀ y ≥ 0,
      lam * φ (P (D.s i)) + (D.s i - P (D.s i)) ^ 2 / 2 ≤ lam * φ y + (D.s i - y) ^ 2 / 2 :=
    fun i y hy ↦ hP_prox (D.s i) (hD.1.2.2.1 i) y hy
  exact isMinOn_spectralSum_add_half_frobenius_sq φ lam hD hp_nonneg hp_anti hp_prox

open scoped Matrix.Norms.Frobenius in
/-- **Nuclear-norm soft-thresholding (Cai–Candès–Shen SVT) optimality**: for `0 ≤ lam` and any
ordered thin SVD `D` of `A`, singular-value soft-thresholding
`spectralThreshold D (fun i ↦ max 0 (D.s i - lam))` globally minimizes
`M ↦ lam * Matrix.nuclearNorm M + ‖A - M‖_F ^ 2 / 2` on `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isMinOn_nuclearNorm_add_half_frobenius_sq {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {A : Matrix (Fin m) (Fin n) ℝ} {D : CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD A) :
    IsMinOn (fun M : Matrix (Fin m) (Fin n) ℝ ↦ lam * Matrix.nuclearNorm M + ‖A - M‖ ^ 2 / 2)
      Set.univ (spectralThreshold D (fun i ↦ max 0 (D.s i - lam))) := by
  have hobj :
      (fun M : Matrix (Fin m) (Fin n) ℝ ↦ lam * Matrix.nuclearNorm M + ‖A - M‖ ^ 2 / 2) =
        (fun M : Matrix (Fin m) (Fin n) ℝ ↦ lam * spectralSum id M + ‖A - M‖ ^ 2 / 2) := by
    ext M
    rw [spectralSum_id_eq_nuclearNorm]
  rw [hobj]
  refine isMinOn_spectralSum_add_half_frobenius_sq_of_monotone id lam hD
    (fun s ↦ max 0 (s - lam))
    (fun _ _ hs ↦ max_le_max_left 0 (sub_le_sub_right hs lam))
    (max_eq_left (by simpa only [zero_sub] using neg_nonpos.mpr hlam))
    (fun _ _ _ hy ↦ scalar_softThreshold_prox hy)

end ProximalOptimality

/-! ### 4. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

private lemma isOrthonormalCols_one_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin (min 2 2)) ℝ).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_one

private lemma mul_diagonal_fin_two (s : Fin (min 2 2) → ℝ) :
    let I₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    I₂ * Matrix.diagonal s * I₂ᵀ =
      Matrix.diagonal ![s ⟨0, by decide⟩, s ⟨1, by decide⟩] := by
  intro I₂
  ext i j
  change (∑ k : Fin 2, (I₂ * Matrix.diagonal s) i k * I₂ᵀ k j) = _
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [I₂, Matrix.mul_apply]

private lemma isOrderedThinSVD_diagonal_fin_two {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁)
    (hanti : s₁ ≤ s₀) :
    let I₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let s : Fin (min 2 2) → ℝ := fun i ↦ if i.val = 0 then s₀ else s₁
    (⟨I₂, s, I₂⟩ : CompactSVD 2 2 (min 2 2)).IsOrderedThinSVD (Matrix.diagonal ![s₀, s₁]) := by
  intro I₂ s
  rw [CompactSVD.isOrderedThinSVD_iff, CompactSVD.isCompactSVD_def]
  refine ⟨⟨isOrthonormalCols_one_fin_two, isOrthonormalCols_one_fin_two, fun i ↦ ?_, ?_⟩,
    fun i j hij ↦ ?_⟩
  · fin_cases i
    · simpa [s] using hs₀
    · simpa [s] using hs₁
  · rw [CompactSVD.eval_def, mul_diagonal_fin_two]
    simp [s]
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    simp [s, hanti]

open scoped Matrix.Norms.Frobenius in
/-- **Non-vacuity and strict optimality witness (`Fin 2`)**: for `A = Matrix.diagonal ![3, 1 / 2]`
with ordered thin SVD `D = ⟨1, ![3, 1 / 2], 1⟩`, soft-thresholding with `lam = 1` and `φ = id`
produces `Matrix.diagonal ![2, 0]`, globally minimizes
`M ↦ 1 * spectralSum id M + ‖A - M‖_F ^ 2 / 2`, and achieves strictly smaller objective value
than both `0` and `A`. -/
theorem gsvt_diagonal_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1 / 2]
    let I₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let s : Fin (min 2 2) → ℝ := fun i ↦ if i.val = 0 then 3 else 1 / 2
    let D : CompactSVD 2 2 (min 2 2) := ⟨I₂, s, I₂⟩
    let p : Fin (min 2 2) → ℝ := fun i ↦ max 0 (D.s i - 1)
    let obj : Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun M ↦ 1 * spectralSum id M + ‖A - M‖ ^ 2 / 2
    D.IsOrderedThinSVD A ∧
      spectralThreshold D p = Matrix.diagonal ![2, 0] ∧
      IsMinOn obj Set.univ (spectralThreshold D p) ∧
      obj (spectralThreshold D p) < obj 0 ∧
      obj (spectralThreshold D p) < obj A := by
  intro A I₂ s D p obj
  have hD : D.IsOrderedThinSVD A :=
    isOrderedThinSVD_diagonal_fin_two (by norm_num) (by norm_num) (by norm_num)
  have hthresh : spectralThreshold D p = Matrix.diagonal ![2, 0] := by
    rw [spectralThreshold_eq_mul, mul_diagonal_fin_two]
    simp [D, p, s]
    norm_num
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ le_max_left 0 _
  have hp_anti : Antitone p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    simp [p, D, s]
    norm_num
  have hmin : IsMinOn obj Set.univ (spectralThreshold D p) := by
    have h := isMinOn_nuclearNorm_add_half_frobenius_sq (lam := 1) zero_le_one hD
    simpa only [obj, spectralSum_id_eq_nuclearNorm] using h
  have hobj_thresh : obj (spectralThreshold D p) = 21 / 8 := by
    simp only [obj]
    rw [spectralSum_spectralThreshold id hD hp_nonneg hp_anti,
      frobenius_norm_sq_sub_spectralThreshold hD p]
    have hsum1 : (∑ i : Fin (min 2 2), id (p i)) = 2 := by
      change (∑ i : Fin 2, id (p i)) = 2
      rw [Fin.sum_univ_two]
      simp [p, D, s]
      norm_num
    have hsum2 : (∑ i : Fin (min 2 2), (D.s i - p i) ^ 2) = 5 / 4 := by
      change (∑ i : Fin 2, (D.s i - p i) ^ 2) = 5 / 4
      rw [Fin.sum_univ_two]
      simp [p, D, s]
      norm_num
    rw [hsum1, hsum2]
    norm_num
  have hobj_zero : obj 0 = 37 / 8 := by
    simp only [obj, spectralSum_zero, id_eq, mul_zero, zero_add, sub_zero]
    have hAnorm : ‖A‖ ^ 2 = 37 / 4 := by
      have hA_eq : A = I₂ * Matrix.diagonal s * I₂ᵀ := by
        rw [mul_diagonal_fin_two]
        simp [A, s]
      rw [hA_eq, frobenius_norm_sq_orthonormal_mul_diagonal_mul_transpose
        isOrthonormalCols_one_fin_two isOrthonormalCols_one_fin_two s]
      change (∑ i : Fin 2, s i ^ 2) = 37 / 4
      rw [Fin.sum_univ_two]
      simp [s]
      norm_num
    rw [hAnorm]
    norm_num
  have hobj_A : obj A = 7 / 2 := by
    simp only [obj, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero]
    have hA_thresh : A = spectralThreshold D D.s := by
      rw [spectralThreshold_eq_mul, mul_diagonal_fin_two]
      simp [A, D, s]
    rw [hA_thresh, spectralSum_spectralThreshold id hD hD.1.2.2.1 hD.2]
    change 1 * (∑ i : Fin 2, id (D.s i)) = 7 / 2
    rw [Fin.sum_univ_two]
    simp [D, s]
    norm_num
  refine ⟨hD, hthresh, hmin, ?_, ?_⟩
  · rw [hobj_thresh, hobj_zero]; norm_num
  · rw [hobj_thresh, hobj_A]; norm_num

/-- **Sharpness witness for the `Antitone` hypothesis (`Fin 2`)**: on `A = Matrix.diagonal ![3, 1]`
with ordered thin SVD `D = ⟨1, ![3, 1], 1⟩`, choosing `p = ![1, 2]` (which is nonnegative but
violates `Antitone p`) yields `(CompactSVD.mk 1 p 1).IsCompactSVD (spectralThreshold D p)` while
`¬ (CompactSVD.mk 1 p 1).IsOrderedThinSVD (spectralThreshold D p)`. -/
theorem not_isOrderedThinSVD_spectralThreshold_of_not_antitone :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let I₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let s : Fin (min 2 2) → ℝ := fun i ↦ if i.val = 0 then 3 else 1
    let D : CompactSVD 2 2 (min 2 2) := ⟨I₂, s, I₂⟩
    let p : Fin (min 2 2) → ℝ := fun i ↦ if i.val = 0 then 1 else 2
    D.IsOrderedThinSVD A ∧
      (∀ i, 0 ≤ p i) ∧
      ¬ Antitone p ∧
      (CompactSVD.mk I₂ p I₂).IsCompactSVD (spectralThreshold D p) ∧
      ¬ (CompactSVD.mk I₂ p I₂).IsOrderedThinSVD (spectralThreshold D p) := by
  intro A I₂ s D p
  have hD : D.IsOrderedThinSVD A :=
    isOrderedThinSVD_diagonal_fin_two (by norm_num) (by norm_num) (by norm_num)
  have hp_nonneg : ∀ i : Fin (min 2 2), 0 ≤ p i := fun i ↦ by
    fin_cases i <;> simp [p]
  have hp_not_anti : ¬ Antitone p := by
    intro hanti
    have h01 : p ⟨1, by decide⟩ ≤ p ⟨0, by decide⟩ :=
      hanti (by decide : (⟨0, by decide⟩ : Fin (min 2 2)) ≤ ⟨1, by decide⟩)
    simp [p] at h01
  have hcomp : (CompactSVD.mk I₂ p I₂).IsCompactSVD (spectralThreshold D p) := by
    rw [CompactSVD.isCompactSVD_def]
    exact ⟨isOrthonormalCols_one_fin_two, isOrthonormalCols_one_fin_two, hp_nonneg, rfl⟩
  have hnot_ord : ¬ (CompactSVD.mk I₂ p I₂).IsOrderedThinSVD (spectralThreshold D p) := by
    rw [CompactSVD.isOrderedThinSVD_iff]
    exact fun h ↦ hp_not_anti h.2
  exact ⟨hD, hp_nonneg, hp_not_anti, hcomp, hnot_ord⟩

end Witnesses

end Matrix
