module

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.PseudoinverseOrder
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import PaperLib.Probability.Concentration.LeverageScoreSampling
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Moore–Penrose Leverage Scores and Sketched Frobenius Least Squares

This module develops general-rank Moore–Penrose statistical leverage scores, leverage-score
row-sampling probability measures, Frobenius least-squares approximation guarantees, and
subspace-embedding sketch distortion bounds over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **General-rank orthonormal column bases and Moore–Penrose leverage scores
   (`Matrix.mpLeverageScore`, `Matrix.mpLeverageScorePMF`,
   `Matrix.mpLeverageScoreProductMeasure`)**:
   existence of an orthonormal column basis `Q : Matrix m (Fin A.rank) 𝕜` spanning the column
   space of any (possibly rank-deficient) matrix `A : Matrix m n 𝕜`, equality of the range
   projectors `A * (Aᴴ * A).pinv * Aᴴ = A * A.pinv = Q * Qᴴ`, entrywise agreement of
   `A.mpLeverageScore i = RCLike.re ((A * (Aᴴ * A).pinv * Aᴴ) i i)` with `Q.leverageScore i`,
   bounds `0 ≤ A.mpLeverageScore i ≤ 1`, trace-rank sum `∑ i, A.mpLeverageScore i = A.rank`, and
   exact zeroing of rows whose leverage-score sampling probability vanishes.
2. **Sketched Frobenius least-squares approximation and distortion (`Matrix.sketchDistortion`,
   `Matrix.probReal_leverageScore_leastSquares`)**: deterministic Pythagorean and Cauchy–Schwarz
   least-squares error reduction under subspace embeddings and cross-term norm bounds, the
   probabilistic `(1 + ε)` Frobenius least-squares approximation theorem under
   `O(n * max (log (n / δ)) (1 / (ε * δ)))` i.i.d. leverage-score row draws, and spectral
   distortion bounds `D(S, A) = ‖S * Q‖₂ / σ_min⁺(S * Q) - 1 ≤ √((1 + ε) / (1 - ε)) - 1`
   together with the SVD computation formula `S * Q = S * A * V * Sigma⁻¹`.
3. **Concrete rank-deficient witness**: exact leverage scores, rank-sum identity, and
   leverage-score sampling instantiation on a rank-`1` `3 × 2` matrix.

## Main declarations

- `Matrix.exists_orthonormal_range_eq`, `Matrix.mul_pinv_eq_mul_conjTranspose_of_range_eq`.
- `Matrix.mpLeverageScore`, `Matrix.mpLeverageScore_def`,
  `Matrix.mpLeverageScore_eq_leverageScore`, `Matrix.mpLeverageScore_nonneg`,
  `Matrix.mpLeverageScore_le_one`, `Matrix.sum_mpLeverageScore_eq_rank`,
  `Matrix.mpLeverageScore_eq_of_real`.
- `Matrix.mpLeverageScorePMF`, `Matrix.mpLeverageScorePMF_apply`,
  `Matrix.mpLeverageScorePMF_toReal`, `Matrix.eq_zero_row_of_mpLeverageScorePMF_eq_zero`,
  `Matrix.mpLeverageScoreProductMeasure`, `Matrix.leverageRowSketch`,
  `Matrix.leverageRowSketch_def`, `Matrix.leverageRowSketch_apply`.
- `Matrix.frobenius_norm_sketched_leastSquares_le_of_embedding`,
  `Matrix.probReal_leverageScore_leastSquares`.
- `Matrix.sketchDistortion`, `Matrix.sketchDistortion_def`,
  `Matrix.sketchDistortion_le_of_isSubspaceEmbedding`,
  `Matrix.sketchDistortion_eq_of_svd_factorization`.
- `Matrix.mpLeverageScore_witness_rank_one`,
  `Matrix.leverageScore_leastSquares_witness_fin_three`.

## References

* Vivek Bharadwaj, Osman Asif Malik, Riley Murray, Laura Grigori, Aydin Buluc, et al., *Fast
  Exact Leverage Score Sampling from Khatri-Rao Products with Applications to Tensor
  Decomposition*, arXiv:2301.12584 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. General-rank orthonormal column bases and Moore–Penrose leverage scores -/

section LeverageScoreCore

variable {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Every matrix `A : Matrix m n 𝕜` (possibly rank-deficient) admits an orthonormal-column matrix
`Q : Matrix m (Fin A.rank) 𝕜` satisfying `Qᴴ * Q = 1` and
`LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin`. -/
theorem exists_orthonormal_range_eq [DecidableEq n] (A : Matrix m n 𝕜) :
    ∃ Q : Matrix m (Fin A.rank) 𝕜,
      Qᴴ * Q = 1 ∧ LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  classical
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 m) := LinearMap.range A.toEuclideanLin
  have hdim : Module.finrank 𝕜 W = A.rank := A.rank_eq_finrank_range_toEuclideanLin.symm
  let b : OrthonormalBasis (Fin A.rank) 𝕜 W := (stdOrthonormalBasis 𝕜 W).reindex (finCongr hdim)
  let Q : Matrix m (Fin A.rank) 𝕜 := Matrix.of fun i j ↦ (b j : EuclideanSpace 𝕜 m).ofLp i
  have hQ_col (j : Fin A.rank) :
      Q.toEuclideanLin (EuclideanSpace.single j (1 : 𝕜)) = (b j : EuclideanSpace 𝕜 m) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [Q, toEuclideanLin, toLpLin_apply]
  have hQ_apply (x : EuclideanSpace 𝕜 (Fin A.rank)) :
      Q.toEuclideanLin x = ∑ j : Fin A.rank, x.ofLp j • (b j : EuclideanSpace 𝕜 m) := by
    have hx : x = ∑ j : Fin A.rank, x.ofLp j • EuclideanSpace.single j (1 : 𝕜) := by
      apply WithLp.ofLp_injective 2
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hQ_col j]
  refine ⟨Q, ?_, ?_⟩
  · ext j₁ j₂
    have horth := (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
    have hinn : ⟪(b j₁ : EuclideanSpace 𝕜 m), (b j₂ : EuclideanSpace 𝕜 m)⟫_𝕜 =
        if j₁ = j₂ then 1 else 0 := by
      simpa only [Submodule.coe_inner] using horth
    rw [Matrix.one_apply, ← hinn, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [Q, Matrix.mul_apply, conjTranspose_apply, of_apply, dotProduct, Pi.star_apply,
      RCLike.star_def]
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [hQ_apply x]
      exact W.sum_mem fun j _ ↦ W.smul_mem _ (b j).property
    · intro y hy
      let yW : W := ⟨y, hy⟩
      have hrepr : (∑ j : Fin A.rank, ⟪b j, yW⟫_𝕜 • (b j : EuclideanSpace 𝕜 m)) = y := by
        have hsum := congrArg (Subtype.val : W → EuclideanSpace 𝕜 m) (b.sum_repr' yW)
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hsum
      refine ⟨WithLp.toLp 2 fun j : Fin A.rank ↦ ⟪b j, yW⟫_𝕜, ?_⟩
      rw [hQ_apply]
      simpa only [WithLp.ofLp_toLp] using hrepr

/-- If `Q : Matrix m r 𝕜` has orthonormal columns (`Qᴴ * Q = 1`) and spans the same column space as
`A : Matrix m n 𝕜`, then `A * A.pinv = Q * Qᴴ` and `A * (Aᴴ * A).pinv * Aᴴ = Q * Qᴴ`. -/
theorem mul_pinv_eq_mul_conjTranspose_of_range_eq [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {Q : Matrix m r 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin) :
    A * A.pinv = Q * Qᴴ ∧ A * (Aᴴ * A).pinv * Aᴴ = Q * Qᴴ := by
  classical
  have hAA_fix : ∀ y ∈ LinearMap.range A.toEuclideanLin, (A * A.pinv).toEuclideanLin y = y := by
    rintro _ ⟨x, rfl⟩
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, mul_pinv_mul_self]
  have hQQ_fix : ∀ y ∈ LinearMap.range Q.toEuclideanLin, (Q * Qᴴ).toEuclideanLin y = y := by
    rintro _ ⟨z, rfl⟩
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc, hQ,
      Matrix.mul_one]
  have hAA_QQ : (A * A.pinv) * (Q * Qᴴ) = Q * Qᴴ := by
    refine toEuclideanLin.injective ?_
    ext x i
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    have hmem : (Q * Qᴴ).toEuclideanLin x ∈ LinearMap.range A.toEuclideanLin := by
      rw [← hrange]
      exact ⟨Qᴴ.toEuclideanLin x, by simp [toEuclideanLin, toLpLin_mul_same]⟩
    exact congrArg (fun v : EuclideanSpace 𝕜 m ↦ v.ofLp i) (hAA_fix _ hmem)
  have hQQ_AA : (Q * Qᴴ) * (A * A.pinv) = A * A.pinv := by
    refine toEuclideanLin.injective ?_
    ext x i
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    have hmem : (A * A.pinv).toEuclideanLin x ∈ LinearMap.range Q.toEuclideanLin := by
      rw [hrange]
      exact ⟨A.pinv.toEuclideanLin x, by simp [toEuclideanLin, toLpLin_mul_same]⟩
    exact congrArg (fun v : EuclideanSpace 𝕜 m ↦ v.ofLp i) (hQQ_fix _ hmem)
  have hAA_herm : (A * A.pinv).IsHermitian := isHermitian_mul_pinv A
  have hQQ_herm : (Q * Qᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hmain : A * A.pinv = Q * Qᴴ := by
    calc A * A.pinv = (Q * Qᴴ) * (A * A.pinv) := hQQ_AA.symm
      _ = (Q * Qᴴ)ᴴ * (A * A.pinv)ᴴ := by rw [hQQ_herm.eq, hAA_herm.eq]
      _ = ((A * A.pinv) * (Q * Qᴴ))ᴴ := (conjTranspose_mul (A * A.pinv) (Q * Qᴴ)).symm
      _ = (Q * Qᴴ)ᴴ := by rw [hAA_QQ]
      _ = Q * Qᴴ := hQQ_herm.eq
  refine ⟨hmain, ?_⟩
  rw [mul_pinv_conjTranspose_mul_self_mul_conjTranspose, hmain]

/-- The **Moore–Penrose statistical leverage score** of row `i : m` of `A : Matrix m n 𝕜`:
`ℓ_i(A) = Re ((A * (Aᴴ * A)⁺ * Aᴴ)_{i, i})`. -/
noncomputable def mpLeverageScore (A : Matrix m n 𝕜) (i : m) : ℝ :=
  RCLike.re ((A * (Aᴴ * A).pinv * Aᴴ) i i)

/-- Definitional expansion of `Matrix.mpLeverageScore`. -/
theorem mpLeverageScore_def (A : Matrix m n 𝕜) (i : m) :
    A.mpLeverageScore i = RCLike.re ((A * (Aᴴ * A).pinv * Aᴴ) i i) := by rfl

/-- Over `ℝ`, `A.mpLeverageScore i` equals the diagonal entry `(A * (Aᵀ * A).pinv * Aᵀ) i i`
without an outer `RCLike.re`. -/
theorem mpLeverageScore_eq_of_real (A : Matrix m n ℝ) (i : m) :
    A.mpLeverageScore i = (A * (Aᵀ * A).pinv * Aᵀ) i i := by
  simp [mpLeverageScore, conjTranspose_eq_transpose_of_trivial]

/-- Every row leverage score of the zero matrix vanishes. -/
@[simp, grind =] theorem mpLeverageScore_zero (i : m) :
    (0 : Matrix m n 𝕜).mpLeverageScore i = 0 := by
  simp [mpLeverageScore]

/-- Every row leverage score of the identity matrix equals `1`. -/
@[simp, grind =] theorem mpLeverageScore_one [DecidableEq m] (i : m) :
    (1 : Matrix m m 𝕜).mpLeverageScore i = 1 := by
  simp [mpLeverageScore]

/-- **QR / orthonormal-basis equivalence of leverage scores**: if `Q : Matrix m r 𝕜` has
orthonormal columns (`Qᴴ * Q = 1`) and
`LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin`, then
`A.mpLeverageScore i = ∑ j : r, ‖Q i j‖ ^ 2` for every `i`. -/
theorem mpLeverageScore_eq_leverageScore [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {Q : Matrix m r 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin) (i : m) :
    A.mpLeverageScore i = ∑ j : r, ‖Q i j‖ ^ 2 := by
  rw [mpLeverageScore_def, (mul_pinv_eq_mul_conjTranspose_of_range_eq hQ hrange).2,
    Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Every statistical leverage score is nonnegative. -/
theorem mpLeverageScore_nonneg (A : Matrix m n 𝕜) (i : m) : 0 ≤ A.mpLeverageScore i := by
  classical
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormal_range_eq A
  rw [mpLeverageScore_eq_leverageScore hQ hrange i, ← leverageScore_def Q i]
  exact leverageScore_nonneg Q i

/-- Every statistical leverage score is at most `1`. -/
theorem mpLeverageScore_le_one (A : Matrix m n 𝕜) (i : m) : A.mpLeverageScore i ≤ 1 := by
  classical
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormal_range_eq A
  rw [mpLeverageScore_eq_leverageScore hQ hrange i, ← leverageScore_def Q i]
  exact leverageScore_le_one hQ i

/-- **Leverage-score rank sum identity**: the sum of all row leverage scores of `A` equals
`A.rank`. -/
theorem sum_mpLeverageScore_eq_rank (A : Matrix m n 𝕜) :
    ∑ i : m, A.mpLeverageScore i = (A.rank : ℝ) := by
  classical
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormal_range_eq A
  simp_rw [mpLeverageScore_eq_leverageScore hQ hrange, ← leverageScore_def Q]
  simpa only [Fintype.card_fin] using sum_leverageScore_eq_card hQ

end LeverageScoreCore

/-! ### 2. Leverage-score sampling probability measures -/

section LeverageScoreMeasure

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The **leverage-score row sampling PMF** `p_i = ℓ_i(A) / rank(A)` on row indices `m` for any
nonzero matrix `A : Matrix m n 𝕜`. -/
noncomputable def mpLeverageScorePMF {A : Matrix m n 𝕜} (hA : A ≠ 0) : PMF m :=
  PMF.ofFintype (fun i : m ↦ ENNReal.ofReal (A.mpLeverageScore i / (A.rank : ℝ))) (by
    have hrank_ne : (A.rank : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (A.rank_eq_zero_iff.not.mpr hA)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      div_nonneg (A.mpLeverageScore_nonneg i) (Nat.cast_nonneg _)), ← Finset.sum_div,
      A.sum_mpLeverageScore_eq_rank, div_self hrank_ne, ENNReal.ofReal_one])

@[simp, grind =] theorem mpLeverageScorePMF_apply {A : Matrix m n 𝕜} (hA : A ≠ 0) (i : m) :
    A.mpLeverageScorePMF hA i = ENNReal.ofReal (A.mpLeverageScore i / (A.rank : ℝ)) := by
  simp [mpLeverageScorePMF]

/-- Real-valued probability mass of row `i` under `A.mpLeverageScorePMF hA`. -/
theorem mpLeverageScorePMF_toReal {A : Matrix m n 𝕜} (hA : A ≠ 0) (i : m) :
    (A.mpLeverageScorePMF hA i).toReal = A.mpLeverageScore i / (A.rank : ℝ) := by
  rw [mpLeverageScorePMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (A.mpLeverageScore_nonneg i) (Nat.cast_nonneg _))]

/-- If a row `i` has zero leverage-score sampling probability under `A.mpLeverageScorePMF hA`, then
the entire `i`-th row of `A` vanishes. -/
theorem eq_zero_row_of_mpLeverageScorePMF_eq_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) {i : m}
    (hi : (A.mpLeverageScorePMF hA i).toReal = 0) : ∀ j : n, A i j = 0 := by
  classical
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormal_range_eq A
  have hrank_ne : (A.rank : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (A.rank_eq_zero_iff.not.mpr hA)
  rw [mpLeverageScorePMF_toReal, div_eq_zero_iff] at hi
  have hlev : Q.leverageScore i = 0 := by
    rw [leverageScore_def, ← A.mpLeverageScore_eq_leverageScore hQ hrange i]
    exact hi.resolve_right hrank_ne
  have hQrow : ∀ a : Fin A.rank, Q i a = 0 := (leverageScore_eq_zero_iff Q i).mp hlev
  have hAQ : A = Q * (Qᴴ * A) := by
    have hproj := (mul_pinv_eq_mul_conjTranspose_of_range_eq hQ hrange).1
    calc A = (A * A.pinv) * A := (mul_pinv_mul_self A).symm
      _ = (Q * Qᴴ) * A := by rw [hproj]
      _ = Q * (Qᴴ * A) := Matrix.mul_assoc Q Qᴴ A
  intro j
  rw [hAQ, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [hQrow a, zero_mul]

/-- The i.i.d. product probability measure on `Fin J → m` with marginal
`A.mpLeverageScorePMF hA`. -/
noncomputable def mpLeverageScoreProductMeasure [MeasurableSpace m]
    {A : Matrix m n 𝕜} (hA : A ≠ 0) (J : ℕ) : Measure (Fin J → m) :=
  Measure.pi fun _ : Fin J ↦ (A.mpLeverageScorePMF hA).toMeasure

/-- Definitional expansion of `Matrix.mpLeverageScoreProductMeasure`. -/
theorem mpLeverageScoreProductMeasure_def [MeasurableSpace m]
    {A : Matrix m n 𝕜} (hA : A ≠ 0) (J : ℕ) :
    A.mpLeverageScoreProductMeasure hA J =
      Measure.pi fun _ : Fin J ↦ (A.mpLeverageScorePMF hA).toMeasure := by rfl

instance mpLeverageScoreProductMeasure_isProbabilityMeasure [MeasurableSpace m]
    {A : Matrix m n 𝕜} (hA : A ≠ 0) (J : ℕ) :
    IsProbabilityMeasure (A.mpLeverageScoreProductMeasure hA J) := by
  rw [mpLeverageScoreProductMeasure_def]
  infer_instance

/-- **Row-subsampling sketching matrix** `S : Matrix (Fin s) m 𝕜` with entries
`S t i = 1 / √(s * p (idx t))` if `i = idx t` and `0` otherwise. -/
noncomputable def leverageRowSketch [DecidableEq m] {s : ℕ} (p : m → ℝ) (idx : Fin s → m) :
    Matrix (Fin s) m 𝕜 :=
  Matrix.of fun t i ↦
    if i = idx t then (((1 / Real.sqrt ((s : ℝ) * p (idx t))) : ℝ) : 𝕜) else 0

omit [Fintype m] in
/-- Definitional expansion of `Matrix.leverageRowSketch`. -/
theorem leverageRowSketch_def [DecidableEq m] {s : ℕ} (p : m → ℝ) (idx : Fin s → m) :
    leverageRowSketch (𝕜 := 𝕜) p idx = Matrix.of fun t i ↦
      if i = idx t then (((1 / Real.sqrt ((s : ℝ) * p (idx t))) : ℝ) : 𝕜) else 0 := by rfl

omit [Fintype m] in
@[simp, grind =]
theorem leverageRowSketch_apply [DecidableEq m] {s : ℕ} (p : m → ℝ) (idx : Fin s → m)
    (t : Fin s) (i : m) :
    leverageRowSketch (𝕜 := 𝕜) p idx t i =
      if i = idx t then (((1 / Real.sqrt ((s : ℝ) * p (idx t))) : ℝ) : 𝕜) else 0 := by rfl

omit [Fintype m] in
private lemma leverageRowSketch_eq_rowSubsampleSketch [DecidableEq m] {s : ℕ} (p : m → ℝ)
    (idx : Fin s → m) :
    leverageRowSketch (𝕜 := 𝕜) p idx = rowSubsampleSketch (𝕜 := 𝕜) p idx := by
  ext t i
  simp [leverageRowSketch_apply, rowSubsampleSketch_apply]

end LeverageScoreMeasure

/-! ### 3. Sketched Frobenius least-squares approximation and sketch distortion -/

section LeverageLeastSquaresTheorem

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n k s r : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k] [Fintype s]

private lemma conjTranspose_mul_sub_pinv_eq_zero {k' : Type*} [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix m n 𝕜} {Q : Matrix m r 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin)
    (B : Matrix m k' 𝕜) :
    Qᴴ * (B - A * (A.pinv * B)) = 0 := by
  have hproj : A * A.pinv = Q * Qᴴ := (mul_pinv_eq_mul_conjTranspose_of_range_eq hQ hrange).1
  have hQQQ : Qᴴ * (Q * Qᴴ) = Qᴴ := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  calc Qᴴ * (B - A * (A.pinv * B))
      = Qᴴ * (Q * Qᴴ) * (B - A * (A.pinv * B)) := by rw [hQQQ]
    _ = Qᴴ * (A * A.pinv) * (B - A * (A.pinv * B)) := by rw [hproj]
    _ = Qᴴ * (A * A.pinv * B - (A * A.pinv * A) * (A.pinv * B)) := by
        simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = 0 := by rw [mul_pinv_mul_self, Matrix.mul_assoc A A.pinv B, sub_self, Matrix.mul_zero]

private lemma frobenius_isSubspaceEmbedding_mul_sq [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : Matrix s m 𝕜} {Q : Matrix m r 𝕜} {ε₀ : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε₀)
    (Z : Matrix r k 𝕜) :
    (1 - ε₀) * ‖Q * Z‖ ^ 2 ≤ ‖S * Q * Z‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq,
    Finset.sum_comm, Finset.sum_comm (f := fun t i ↦ ‖(S * Q * Z) t i‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let zj : EuclideanSpace 𝕜 r := WithLp.toLp 2 (fun a : r ↦ Z a j)
  have hQz_sq : ∑ i : m, ‖(Q * Z) i j‖ ^ 2 = ‖Q.toEuclideanLin zj‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [zj, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]
  have hSQz_sq : ∑ t : s, ‖(S * Q * Z) t j‖ ^ 2 = ‖S.toEuclideanLin (Q.toEuclideanLin zj)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hent : (S.toEuclideanLin (Q.toEuclideanLin zj)).ofLp t = (S * Q * Z) t j := by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same 2]
      simp [zj, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]
    rw [hent]
  rw [hQz_sq, hSQz_sq]
  exact hS.le_norm_sq ⟨zj, rfl⟩

/-- **Deterministic leverage-score least-squares reduction**: if `Q : Matrix m r 𝕜` has orthonormal
columns spanning `range A`, `S : Matrix s m 𝕜` is an `ε₀`-subspace embedding for `range Q`, and the
cross-term satisfies `‖Qᴴ * Sᴴ * S * R*‖_F ^ 2 ≤ η * ‖R*‖_F ^ 2` where `R* = B - A * (A⁺ * B)`,
then any Frobenius least-squares minimizer `X_hat` of `(S * A, S * B)` satisfies
`‖A * X_hat - B‖_F ^ 2 ≤ (1 + 4 * η / (1 - ε₀) ^ 2) * ‖R*‖_F ^ 2`. -/
theorem frobenius_norm_sketched_leastSquares_le_of_embedding [DecidableEq m] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} (B : Matrix m k 𝕜) {Q : Matrix m r 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin)
    {S : Matrix s m 𝕜} {ε₀ : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε₀) {η : ℝ}
    (hcross : ‖Qᴴ * Sᴴ * S * (B - A * (A.pinv * B))‖ ^ 2 ≤
      η * ‖B - A * (A.pinv * B)‖ ^ 2)
    {X_hat : Matrix n k 𝕜}
    (hX_hat : ∀ X : Matrix n k 𝕜, ‖S * A * X_hat - S * B‖ ≤ ‖S * A * X - S * B‖) :
    ‖A * X_hat - B‖ ^ 2 ≤ (1 + 4 * η / (1 - ε₀) ^ 2) * ‖B - A * (A.pinv * B)‖ ^ 2 := by
  let Rstar : Matrix m k 𝕜 := B - A * (A.pinv * B)
  let Z : Matrix r k 𝕜 := Qᴴ * (A * X_hat - A * (A.pinv * B))
  have hproj : A * A.pinv = Q * Qᴴ := (mul_pinv_eq_mul_conjTranspose_of_range_eq hQ hrange).1
  have hQZ : Q * Z = A * X_hat - A * (A.pinv * B) := by
    calc Q * Z = (Q * Qᴴ) * (A * X_hat - A * (A.pinv * B)) := by simp [Z, Matrix.mul_assoc]
      _ = (A * A.pinv) * (A * X_hat - A * (A.pinv * B)) := by rw [hproj]
      _ = (A * A.pinv * A) * X_hat - (A * A.pinv * A) * (A.pinv * B) := by
          rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = A * X_hat - A * (A.pinv * B) := by rw [mul_pinv_mul_self]
  have hQRstar : Qᴴ * Rstar = 0 := conjTranspose_mul_sub_pinv_eq_zero hQ hrange B
  have hdecomp : A * X_hat - B = Q * Z - Rstar := by
    rw [hQZ, sub_sub_sub_cancel_right]
  have horth_full : ⟪Q * Z, -Rstar⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_mul, Matrix.mul_neg,
      Matrix.mul_assoc Zᴴ Qᴴ Rstar, hQRstar, Matrix.mul_zero, neg_zero, trace_zero]
  have hpyth_full : ‖A * X_hat - B‖ ^ 2 = ‖Z‖ ^ 2 + ‖Rstar‖ ^ 2 := by
    have hQ_cols : Q.IsUnitaryCols := isUnitaryCols_iff.mpr hQ
    rw [hdecomp, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth_full,
      ← sq, ← sq, norm_neg, hQ_cols.frobenius_norm_mul_left Z]
  have hopt_sketch : ‖S * Q * Z - S * Rstar‖ ^ 2 ≤ ‖S * Rstar‖ ^ 2 := by
    have h1 : S * Q * Z - S * Rstar = S * A * X_hat - S * B := by
      rw [Matrix.mul_assoc S Q Z, hQZ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc,
        sub_sub_sub_cancel_right]
    have h2 : -(S * Rstar) = S * A * (A.pinv * B) - S * B := by
      rw [Matrix.mul_sub, Matrix.mul_assoc S A (A.pinv * B), neg_sub]
    have hle := hX_hat (A.pinv * B)
    rw [← h1, ← h2] at hle
    have hsq := (sq_le_sq₀ (norm_nonneg (S * Q * Z - S * Rstar))
      (norm_nonneg (-(S * Rstar)))).mpr hle
    simpa only [norm_neg] using hsq
  have hexpand : ‖S * Q * Z - S * Rstar‖ ^ 2 =
      ‖S * Q * Z‖ ^ 2 - 2 * RCLike.re ⟪S * Q * Z, S * Rstar⟫_𝕜 + ‖S * Rstar‖ ^ 2 := by
    rw [sub_eq_add_neg, norm_add_sq (𝕜 := 𝕜) (S * Q * Z) (-(S * Rstar)),
      inner_neg_right, map_neg, norm_neg]
    ring
  have hinner_rewrite : ⟪S * Q * Z, S * Rstar⟫_𝕜 = ⟪Z, Qᴴ * Sᴴ * S * Rstar⟫_𝕜 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hcs : RCLike.re ⟪Z, Qᴴ * Sᴴ * S * Rstar⟫_𝕜 ≤
      ‖Z‖ * ‖Qᴴ * Sᴴ * S * Rstar‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm Z (Qᴴ * Sᴴ * S * Rstar))
  have hSQZ_le : ‖S * Q * Z‖ ^ 2 ≤ 2 * ‖Z‖ * ‖Qᴴ * Sᴴ * S * Rstar‖ := by
    have hre : RCLike.re ⟪S * Q * Z, S * Rstar⟫_𝕜 ≤ ‖Z‖ * ‖Qᴴ * Sᴴ * S * Rstar‖ :=
      hinner_rewrite ▸ hcs
    linarith
  have hSQZ_ge : (1 - ε₀) * ‖Q * Z‖ ^ 2 ≤ ‖S * Q * Z‖ ^ 2 :=
    frobenius_isSubspaceEmbedding_mul_sq hS Z
  have hQ_cols : Q.IsUnitaryCols := isUnitaryCols_iff.mpr hQ
  rw [hQ_cols.frobenius_norm_mul_left Z] at hSQZ_ge
  have hZ_lin : (1 - ε₀) * ‖Z‖ ≤ 2 * ‖Qᴴ * Sᴴ * S * Rstar‖ := by
    by_cases hZ0 : ‖Z‖ = 0
    · rw [hZ0, mul_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
    · have hZpos : 0 < ‖Z‖ := lt_of_le_of_ne (norm_nonneg Z) (Ne.symm hZ0)
      have hquad : (1 - ε₀) * ‖Z‖ ^ 2 ≤ 2 * ‖Z‖ * ‖Qᴴ * Sᴴ * S * Rstar‖ := hSQZ_ge.trans hSQZ_le
      nlinarith
  have hZ_sq : (1 - ε₀) ^ 2 * ‖Z‖ ^ 2 ≤ 4 * ‖Qᴴ * Sᴴ * S * Rstar‖ ^ 2 := by
    calc (1 - ε₀) ^ 2 * ‖Z‖ ^ 2 = ((1 - ε₀) * ‖Z‖) ^ 2 := by ring
      _ ≤ (2 * ‖Qᴴ * Sᴴ * S * Rstar‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hS.one_sub_pos.le (norm_nonneg Z)) hZ_lin 2
      _ = 4 * ‖Qᴴ * Sᴴ * S * Rstar‖ ^ 2 := by ring
  have hZ_bound : ‖Z‖ ^ 2 ≤ (4 * η / (1 - ε₀) ^ 2) * ‖Rstar‖ ^ 2 := by
    have hden : 0 < (1 - ε₀) ^ 2 := sq_pos_of_pos hS.one_sub_pos
    rw [div_mul_eq_mul_div, le_div_iff₀' hden]
    calc (1 - ε₀) ^ 2 * ‖Z‖ ^ 2 ≤ 4 * ‖Qᴴ * Sᴴ * S * Rstar‖ ^ 2 := hZ_sq
      _ ≤ 4 * (η * ‖Rstar‖ ^ 2) := mul_le_mul_of_nonneg_left hcross (by norm_num)
      _ = 4 * η * ‖Rstar‖ ^ 2 := by ring
  rw [hpyth_full]
  linarith

private lemma conjTranspose_mul_leverageRowSketch_mul_self_mul {k' : Type*} [DecidableEq m]
    {J : ℕ} {p : m → ℝ} (hp : ∀ i, 0 ≤ p i) (ω : Fin J → m)
    (Q : Matrix m r 𝕜) (Rstar : Matrix m k' 𝕜) :
    Qᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω)ᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω) * Rstar =
      ∑ t : Fin J, (((J : ℝ) * p (ω t))⁻¹ : ℝ) •
        Matrix.of fun a b ↦ star (Q (ω t) a) * Rstar (ω t) b := by
  ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  have h1 : ∀ i₁ : m,
      (Qᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω)ᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω)) a i₁ =
        ∑ t : Fin J, star (Q (ω t) a) *
          (if i₁ = ω t then ((((J : ℝ) * p (ω t))⁻¹ : ℝ) : 𝕜) else 0) := by
    intro i₁
    rw [Matrix.mul_apply]
    conv_lhs =>
      arg 2
      ext x
      rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsq : star (((1 / Real.sqrt ((J : ℝ) * p (ω t))) : ℝ) : 𝕜) *
        (((1 / Real.sqrt ((J : ℝ) * p (ω t))) : ℝ) : 𝕜) =
        ((((J : ℝ) * p (ω t))⁻¹ : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, one_div, ← mul_inv,
        Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg J) (hp (ω t)))]
    simp only [conjTranspose_apply, leverageRowSketch_apply]
    by_cases hi : i₁ = ω t
    · simp only [hi, ↓reduceIte, apply_ite star, star_zero]
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [mul_assoc, hsq]
    · simp [hi]
  simp_rw [h1, Finset.sum_mul]
  refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun t _ ↦ ?_)
  simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.smul_apply, Matrix.of_apply, RCLike.real_smul_eq_coe_mul, map_mul, map_inv₀]
  ring

private lemma integral_sq_cross_term_le [DecidableEq m] [DecidableEq n] [MeasurableSpace m]
    [DiscreteMeasurableSpace m]
    {A : Matrix m n 𝕜} (hA : A ≠ 0) {Q : Matrix m (Fin A.rank) 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin)
    {Rstar : Matrix m k 𝕜} (hQRstar : Qᴴ * Rstar = 0) {J : ℕ} (hJ0 : 0 < J) :
    let p : m → ℝ := fun i ↦ (A.mpLeverageScorePMF hA i).toReal
    ∫ ω : Fin J → m,
      ‖Qᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω)ᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω) * Rstar‖ ^ 2
      ∂(A.mpLeverageScoreProductMeasure hA J) ≤
      ((A.rank : ℝ) / (J : ℝ)) * ‖Rstar‖ ^ 2 := by
  intro p
  set μ := A.mpLeverageScoreProductMeasure hA J
  set μ₀ := (A.mpLeverageScorePMF hA).toMeasure
  have hp_nn (i : m) : 0 ≤ p i := by
    simp only [p, mpLeverageScorePMF_toReal]
    exact div_nonneg (A.mpLeverageScore_nonneg i) (Nat.cast_nonneg _)
  let Y : m → Matrix (Fin A.rank) k 𝕜 := fun i ↦
    (((J : ℝ) * p i)⁻¹ : ℝ) • Matrix.of fun a b ↦ star (Q i a) * Rstar i b
  have hY_zero_of_p {i : m} (hpi : p i = 0) : Y i = 0 := by
    have hlev : Q.leverageScore i = 0 := by
      rw [leverageScore_def, ← A.mpLeverageScore_eq_leverageScore hQ hrange i]
      have hrank_ne : (A.rank : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (A.rank_eq_zero_iff.not.mpr hA)
      simp only [p, mpLeverageScorePMF_toReal, div_eq_zero_iff] at hpi
      exact hpi.resolve_right hrank_ne
    ext a b
    simp [Y, (leverageScore_eq_zero_iff Q i).mp hlev a]
  have hY_mean : ∑ i : m, p i • Y i = 0 := by
    have hterm (i : m) :
        p i • Y i = ((J : ℝ)⁻¹ : ℝ) • Matrix.of fun a b ↦ star (Q i a) * Rstar i b := by
      by_cases hpi : p i = 0
      · have hlev : Q.leverageScore i = 0 := by
          rw [leverageScore_def, ← A.mpLeverageScore_eq_leverageScore hQ hrange i]
          have hrank_ne : (A.rank : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (A.rank_eq_zero_iff.not.mpr hA)
          simp only [p, mpLeverageScorePMF_toReal, div_eq_zero_iff] at hpi
          exact hpi.resolve_right hrank_ne
        ext a b
        simp [hpi, (leverageScore_eq_zero_iff Q i).mp hlev a]
      · simp only [Y, smul_smul, show p i * ((J : ℝ) * p i)⁻¹ = (J : ℝ)⁻¹ by
          rw [mul_inv, ← mul_assoc, mul_comm (p i), mul_assoc, mul_inv_cancel₀ hpi, mul_one]]
    simp_rw [hterm, ← Finset.smul_sum]
    have hsum_eq : (∑ i : m, Matrix.of fun a b ↦ star (Q i a) * Rstar i b) = Qᴴ * Rstar := by
      ext a b
      rw [Matrix.sum_apply, Matrix.mul_apply]
      simp [conjTranspose_apply]
    rw [hsum_eq, hQRstar, smul_zero]
  have hY_sq_sum : ∑ i : m, p i * ‖Y i‖ ^ 2 ≤ ((A.rank : ℝ) / (J : ℝ) ^ 2) * ‖Rstar‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hpi : p i = 0
    · rw [hY_zero_of_p hpi, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hYi_sq : ‖Y i‖ ^ 2 =
          (((J : ℝ) * p i)⁻¹) ^ 2 * (∑ a : Fin A.rank, ‖Q i a‖ ^ 2) *
            (∑ b : k, ‖Rstar i b‖ ^ 2) := by
        rw [frobenius_norm_sq_eq_sum_norm_sq]
        simp_rw [Y, Matrix.smul_apply, Matrix.of_apply, RCLike.real_smul_eq_coe_mul, norm_mul,
          RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg J)
          (hp_nn i))), norm_star, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      have hQ_sq : (∑ a : Fin A.rank, ‖Q i a‖ ^ 2) = (A.rank : ℝ) * p i := by
        have hlev := A.mpLeverageScore_eq_leverageScore hQ hrange i
        have hrank_ne : (A.rank : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (A.rank_eq_zero_iff.not.mpr hA)
        simp only [p, mpLeverageScorePMF_toReal]
        rw [hlev, mul_div_cancel₀ _ hrank_ne]
      rw [hYi_sq, hQ_sq]
      have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ0.ne'
      have hid : p i * ((((J : ℝ) * p i)⁻¹) ^ 2 * ((A.rank : ℝ) * p i) *
          ∑ b : k, ‖Rstar i b‖ ^ 2) =
          ((A.rank : ℝ) / (J : ℝ) ^ 2) * ∑ b : k, ‖Rstar i b‖ ^ 2 := by
        field_simp [hpi, hJ_ne]
      exact hid.le
  have hrewrite : ∀ ω : Fin J → m,
      ‖Qᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω)ᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω) * Rstar‖ ^ 2 =
        ∑ a : Fin A.rank, ∑ b : k, ∑ t₁ : Fin J, ∑ t₂ : Fin J,
          RCLike.re (star (Y (ω t₁) a b) * Y (ω t₂) a b) := by
    intro ω
    rw [conjTranspose_mul_leverageRowSketch_mul_self_mul hp_nn ω Q Rstar,
      frobenius_norm_sq_eq_sum_norm_sq]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hsum_ab : (∑ t : Fin J, Y (ω t)) a b = ∑ t : Fin J, Y (ω t) a b := by
      simp only [Matrix.sum_apply]
    rw [hsum_ab, ← RCLike.ofReal_re (K := 𝕜) (‖∑ t : Fin J, Y (ω t) a b‖ ^ 2),
      RCLike.ofReal_pow, ← RCLike.mul_conj, starRingEnd_apply, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    refine Eq.trans Finset.sum_comm
      (Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_)
    rw [mul_comm]
  simp_rw [hrewrite]
  have hinner_zero (a : Fin A.rank) (b : k) (t₁ t₂ : Fin J) (ht : t₁ ≠ t₂) :
      ∫ ω, RCLike.re (star (Y (ω t₁) a b) * Y (ω t₂) a b) ∂μ = 0 := by
    let Z : Fin J → (Fin J → m) → 𝕜 := fun t ω ↦ Y (ω t) a b
    have hZ_ind : iIndepFun Z μ :=
      (iIndepFun_pi (X := fun _ : Fin J ↦ (id : m → m)) (fun _ ↦ aemeasurable_id)).comp
        (fun _ i ↦ Y i a b) (fun _ ↦ measurable_of_finite _)
    have hpair : IndepFun (fun ω ↦ star (Z t₁ ω)) (Z t₂) μ :=
      (hZ_ind.indepFun ht).comp continuous_star.measurable measurable_id
    have hpm : Measure.map (fun ω ↦ (star (Z t₁ ω), Z t₂ ω)) μ =
        (Measure.map (fun ω ↦ star (Z t₁ ω)) μ).prod (Measure.map (Z t₂) μ) :=
      hpair.map_prod_eq_prod_map_map
        (measurable_of_finite (fun ω ↦ star (Z t₁ ω))).aemeasurable
        (measurable_of_finite (Z t₂)).aemeasurable
    have hmean_t2 : ∫ ω, Z t₂ ω ∂μ = 0 := by
      have hmp : MeasurePreserving (Function.eval t₂) μ μ₀ :=
        measurePreserving_eval (fun _ : Fin J ↦ μ₀) t₂
      rw [show ∫ ω, Z t₂ ω ∂μ = ∫ i, Y i a b ∂μ₀ by
        rw [← hmp.map_eq]
        exact (integral_map (μ := μ) (φ := Function.eval t₂)
          (measurable_pi_apply t₂).aemeasurable
          (measurable_of_finite fun i : m ↦ Y i a b).aestronglyMeasurable).symm,
        PMF.integral_eq_sum]
      have hzero_ab := congrArg (fun M : Matrix (Fin A.rank) k 𝕜 ↦ M a b) hY_mean
      simpa [p, Matrix.sum_apply, RCLike.real_smul_eq_coe_mul] using hzero_ab
    have hmean_map_t2 : ∫ y : 𝕜, y ∂(Measure.map (Z t₂) μ) = 0 := by
      change ∫ y : 𝕜, id y ∂(Measure.map (Z t₂) μ) = 0
      rw [integral_map (μ := μ) (φ := Z t₂) (measurable_of_finite (Z t₂)).aemeasurable
        aestronglyMeasurable_id]
      exact hmean_t2
    have hmul : ∫ ω, star (Z t₁ ω) * Z t₂ ω ∂μ = 0 := by
      have hcont : Continuous (fun q : 𝕜 × 𝕜 ↦ q.1 * q.2) := continuous_fst.mul continuous_snd
      have hint_prod : Integrable (fun q : 𝕜 × 𝕜 ↦ q.1 * q.2)
          ((Measure.map (fun ω ↦ star (Z t₁ ω)) μ).prod (Measure.map (Z t₂) μ)) := by
        rw [← hpm]
        exact (integrable_map_measure hcont.aestronglyMeasurable
          (measurable_of_finite fun ω ↦ (star (Z t₁ ω), Z t₂ ω)).aemeasurable).mpr
          Integrable.of_finite
      rw [show (∫ ω, star (Z t₁ ω) * Z t₂ ω ∂μ) =
          ∫ q : 𝕜 × 𝕜, q.1 * q.2 ∂(Measure.map (fun ω ↦ (star (Z t₁ ω), Z t₂ ω)) μ) from
        (integral_map (measurable_of_finite fun ω ↦ (star (Z t₁ ω), Z t₂ ω)).aemeasurable
          hcont.aestronglyMeasurable).symm,
        hpm, integral_prod _ hint_prod]
      conv_lhs =>
        arg 2
        ext x
        rw [integral_const_mul _ (fun y : 𝕜 ↦ y), hmean_map_t2, mul_zero]
      simp
    have hre : ∫ ω, RCLike.re (star (Z t₁ ω) * Z t₂ ω) ∂μ =
        RCLike.re (∫ ω, star (Z t₁ ω) * Z t₂ ω ∂μ) := by
      have hc := RCLike.reCLM.integral_comp_comm
        (Integrable.of_finite (μ := μ) (f := fun ω ↦ star (Z t₁ ω) * Z t₂ ω))
      simp only [RCLike.reCLM_apply] at hc
      exact hc
    change ∫ ω, RCLike.re (star (Z t₁ ω) * Z t₂ ω) ∂μ = 0
    rw [hre, hmul, map_zero]
  have hinner_diag (a : Fin A.rank) (b : k) (t : Fin J) :
      ∫ ω, RCLike.re (star (Y (ω t) a b) * Y (ω t) a b) ∂μ =
        ∑ i : m, p i * ‖Y i a b‖ ^ 2 := by
    have hmp : MeasurePreserving (Function.eval t) μ μ₀ :=
      measurePreserving_eval (fun _ : Fin J ↦ μ₀) t
    have hsimp (i : m) : RCLike.re (star (Y i a b) * Y i a b) = ‖Y i a b‖ ^ 2 := by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    simp_rw [hsimp]
    rw [show ∫ ω, ‖Y (ω t) a b‖ ^ 2 ∂μ = ∫ i, ‖Y i a b‖ ^ 2 ∂μ₀ by
      rw [← hmp.map_eq]
      exact (integral_map (μ := μ) (φ := Function.eval t) (measurable_pi_apply t).aemeasurable
        (measurable_of_finite fun i : m ↦ ‖Y i a b‖ ^ 2).aestronglyMeasurable).symm,
      PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul]
  calc ∫ ω, ∑ a : Fin A.rank, ∑ b : k, ∑ t₁ : Fin J, ∑ t₂ : Fin J,
        RCLike.re (star (Y (ω t₁) a b) * Y (ω t₂) a b) ∂μ
      = ∑ a : Fin A.rank, ∑ b : k, ∑ t₁ : Fin J, ∑ t₂ : Fin J,
          ∫ ω, RCLike.re (star (Y (ω t₁) a b) * Y (ω t₂) a b) ∂μ := by
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        exact integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
    _ = ∑ a : Fin A.rank, ∑ b : k, ∑ t : Fin J, ∑ i : m, p i * ‖Y i a b‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun t₁ _ ↦ ?_
        rw [Finset.sum_eq_single t₁ (fun t₂ _ hne ↦ hinner_zero a b t₁ t₂ hne.symm)
          (fun h ↦ absurd (Finset.mem_univ t₁) h), hinner_diag a b t₁]
    _ = ∑ _t : Fin J, ∑ i : m, p i * ‖Y i‖ ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        congr 1
        simp_rw [frobenius_norm_sq_eq_sum_norm_sq, Finset.mul_sum]
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ ≤ ∑ _t : Fin J, ((A.rank : ℝ) / (J : ℝ) ^ 2) * ‖Rstar‖ ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ hY_sq_sum
    _ = ((A.rank : ℝ) / (J : ℝ)) * ‖Rstar‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ0.ne'
        field_simp [hJ_ne]

/-- **Leverage-score sketched Frobenius least-squares approximation guarantee**: for any nonzero
matrix `A : Matrix m n 𝕜` (`[RCLike 𝕜]`), right-hand side `B : Matrix m k 𝕜`, and parameters
`ε, δ ∈ (0, 1)`, if the sample count `J : ℕ` satisfies
`36 * (Fintype.card n : ℝ) * max (Real.log ((Fintype.card n : ℝ) / δ)) (1 / (ε * δ)) ≤ J`,
then with probability at least `1 - δ` under `J` independent draws from the Moore–Penrose
leverage-score distribution `A.mpLeverageScorePMF hA`, every Frobenius least-squares minimizer
`X_hat` of the sketched system `(S * A, S * B)` satisfies
`‖A * X_hat - B‖_F ≤ (1 + ε) * ‖A * X - B‖_F` for all `X : Matrix n k 𝕜`. -/
theorem probReal_leverageScore_leastSquares
    [DecidableEq m] [MeasurableSpace m] [DiscreteMeasurableSpace m]
    {A : Matrix m n 𝕜} (hA : A ≠ 0) (B : Matrix m k 𝕜)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {J : ℕ}
    (hJ : 36 * (Fintype.card n : ℝ) *
      max (Real.log ((Fintype.card n : ℝ) / δ)) (1 / (ε * δ)) ≤ J) :
    let p : m → ℝ := fun i ↦ (A.mpLeverageScorePMF hA i).toReal
    1 - δ ≤ (A.mpLeverageScoreProductMeasure hA J).real
      {ω : Fin J → m | ∀ X_hat : Matrix n k 𝕜,
        (leverageRowSketch (𝕜 := 𝕜) p ω * A).IsMatrixLeastSquaresSol
          (leverageRowSketch (𝕜 := 𝕜) p ω * B) X_hat →
        ∀ X : Matrix n k 𝕜, ‖A * X_hat - B‖ ≤ (1 + ε) * ‖A * X - B‖} := by
  classical
  intro p
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormal_range_eq A
  have hrank_pos : 0 < A.rank := Nat.pos_of_ne_zero (A.rank_eq_zero_iff.not.mpr hA)
  have hrank_le : A.rank ≤ Fintype.card n := A.rank_le_card_width
  have hn_pos : 0 < Fintype.card n := lt_of_lt_of_le hrank_pos hrank_le
  have : Nonempty (Fin A.rank) := ⟨⟨0, hrank_pos⟩⟩
  have hεδ_pos : 0 < ε * δ := mul_pos hε0 hδ0
  have hεδ_lt : ε * δ < 1 := by
    calc ε * δ ≤ ε * 1 := mul_le_mul_of_nonneg_left hδ1.le hε0.le
      _ < 1 := by linarith
  have hone_le_inv : (1 : ℝ) ≤ 1 / (ε * δ) := (one_le_div hεδ_pos).mpr hεδ_lt.le
  have hmax_ge : (1 : ℝ) ≤ max (Real.log ((Fintype.card n : ℝ) / δ)) (1 / (ε * δ)) :=
    hone_le_inv.trans (le_max_right _ _)
  have hJ_ge_36 : (36 : ℝ) ≤ J := by
    have hn_ge : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn_pos
    nlinarith
  have hJ_pos : 0 < J := by
    by_contra hle
    have hJ0 : J = 0 := Nat.eq_zero_of_not_pos hle
    rw [hJ0] at hJ_ge_36
    norm_num at hJ_ge_36
  have hQfull_PMF : ∀ i, (leverageScorePMF hQ i).toReal = p i := fun i ↦ by
    simp only [p, mpLeverageScorePMF_toReal, leverageScorePMF_toReal, leverageScore_def,
      Fintype.card_fin, A.mpLeverageScore_eq_leverageScore hQ hrange i]
  have hPMF_eq : leverageScorePMF hQ = A.mpLeverageScorePMF hA := by
    ext i
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (leverageScorePMF hQ) i),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (A.mpLeverageScorePMF hA) i), hQfull_PMF i]
  have hmeas_eq : leverageScoreProductMeasure hQ J = A.mpLeverageScoreProductMeasure hA J := by
    rw [leverageScoreProductMeasure_def, mpLeverageScoreProductMeasure_def, hPMF_eq]
  have hlog4 : Real.log 4 ≤ 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hlt : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    exact (Real.log_lt_log (by norm_num) hlt).le.trans_eq (Real.log_exp 2)
  have hs_log : 3 * (1 / 2 : ℝ)⁻¹ ^ 2 * (Fintype.card (Fin A.rank) : ℝ) *
      Real.log (2 * (Fintype.card (Fin A.rank) : ℝ) / (δ / 2)) ≤ J := by
    have hr_le_R : (Fintype.card (Fin A.rank) : ℝ) ≤ Fintype.card n := by
      simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hrank_le
    have hlog_le : Real.log (2 * (Fintype.card (Fin A.rank) : ℝ) / (δ / 2)) ≤
        Real.log ((Fintype.card n : ℝ) / δ) + 2 := by
      have harg : 2 * (Fintype.card (Fin A.rank) : ℝ) / (δ / 2) ≤
          4 * ((Fintype.card n : ℝ) / δ) := by
        rw [show 2 * (Fintype.card (Fin A.rank) : ℝ) / (δ / 2) =
            4 * ((Fintype.card (Fin A.rank) : ℝ) / δ) by ring]
        gcongr
      calc Real.log (2 * (Fintype.card (Fin A.rank) : ℝ) / (δ / 2))
          ≤ Real.log (4 * ((Fintype.card n : ℝ) / δ)) :=
            Real.log_le_log (by positivity) harg
        _ = Real.log 4 + Real.log ((Fintype.card n : ℝ) / δ) :=
            Real.log_mul (by norm_num) (by positivity)
        _ ≤ Real.log ((Fintype.card n : ℝ) / δ) + 2 := by linarith
    have hterm_le : Real.log ((Fintype.card n : ℝ) / δ) + 2 ≤
        3 * max (Real.log ((Fintype.card n : ℝ) / δ)) (1 / (ε * δ)) := by
      have h1 := le_max_left (Real.log ((Fintype.card n : ℝ) / δ)) (1 / (ε * δ))
      have h2 := hone_le_inv.trans (le_max_right (Real.log ((Fintype.card n : ℝ) / δ))
        (1 / (ε * δ)))
      linarith
    have hlog_nn : 0 ≤ Real.log (2 * (Fintype.card (Fin A.rank) : ℝ) / (δ / 2)) := by
      have hr1 : (1 : ℝ) ≤ Fintype.card (Fin A.rank) := by
        rw [Fintype.card_fin]
        exact_mod_cast hrank_pos
      have harg1 : (1 : ℝ) ≤ 2 * (Fintype.card (Fin A.rank) : ℝ) / (δ / 2) :=
        (one_le_div (half_pos hδ0)).mpr (by linarith)
      exact Real.log_nonneg harg1
    calc 3 * (1 / 2 : ℝ)⁻¹ ^ 2 * (Fintype.card (Fin A.rank) : ℝ) *
          Real.log (2 * (Fintype.card (Fin A.rank) : ℝ) / (δ / 2))
        = 12 * (Fintype.card (Fin A.rank) : ℝ) *
            Real.log (2 * (Fintype.card (Fin A.rank) : ℝ) / (δ / 2)) := by norm_num
      _ ≤ 12 * (Fintype.card n : ℝ) * (Real.log ((Fintype.card n : ℝ) / δ) + 2) := by
          gcongr
      _ ≤ 12 * (Fintype.card n : ℝ) *
            (3 * max (Real.log ((Fintype.card n : ℝ) / δ)) (1 / (ε * δ))) := by
          gcongr
      _ = 36 * (Fintype.card n : ℝ) *
            max (Real.log ((Fintype.card n : ℝ) / δ)) (1 / (ε * δ)) := by ring
      _ ≤ J := hJ
  have hSE := probReal_leverageScore_subspaceEmbedding_of_ge_log hQ (le_refl _) hJ_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (half_pos hδ0) hs_log
  rw [hmeas_eq] at hSE
  simp_rw [hQfull_PMF, ← leverageRowSketch_eq_rowSubsampleSketch] at hSE
  let Rstar : Matrix m k 𝕜 := B - A * (A.pinv * B)
  let μ := A.mpLeverageScoreProductMeasure hA J
  let E_SE : Set (Fin J → m) := {ω | ∀ x : EuclideanSpace 𝕜 (Fin A.rank),
    (1 - 1 / 2 : ℝ) * ‖Q.toEuclideanLin x‖ ^ 2 ≤
      ‖(leverageRowSketch (𝕜 := 𝕜) p ω * Q).toEuclideanLin x‖ ^ 2 ∧
    ‖(leverageRowSketch (𝕜 := 𝕜) p ω * Q).toEuclideanLin x‖ ^ 2 ≤
      (1 + 1 / 2 : ℝ) * ‖Q.toEuclideanLin x‖ ^ 2}
  let f : (Fin J → m) → ℝ := fun ω ↦
    ‖Qᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω)ᴴ * (leverageRowSketch (𝕜 := 𝕜) p ω) * Rstar‖ ^ 2
  let E_cross : Set (Fin J → m) := {ω | (ε / 8) * ‖Rstar‖ ^ 2 < f ω}
  have hE_cross : μ.real E_cross ≤ δ / 2 := by
    by_cases hRstar : ‖Rstar‖ = 0
    · have hRstar0 : Rstar = 0 := norm_eq_zero.mp hRstar
      have hempty : E_cross = ∅ := by
        ext ω
        simp [E_cross, f, hRstar0]
      rw [hempty, measureReal_empty]
      exact (half_pos hδ0).le
    · have hRstar_pos : 0 < ‖Rstar‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _)
        (Ne.symm hRstar))
      let thresh : ℝ := (ε / 8) * ‖Rstar‖ ^ 2
      have hthresh_pos : 0 < thresh := mul_pos (div_pos hε0 (by norm_num)) hRstar_pos
      have hmark : thresh * μ.real {ω | thresh ≤ f ω} ≤ ∫ ω, f ω ∂μ := by
        simpa only [measureReal_def] using
          mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω ↦ sq_nonneg _)
            Integrable.of_finite thresh
      have hint : ∫ ω, f ω ∂μ ≤ ((A.rank : ℝ) / (J : ℝ)) * ‖Rstar‖ ^ 2 :=
        integral_sq_cross_term_le hA hQ hrange
          (conjTranspose_mul_sub_pinv_eq_zero hQ hrange B) hJ_pos
      have hsub : E_cross ⊆ {ω | thresh ≤ f ω} := fun ω (hω : thresh < f ω) ↦ le_of_lt hω
      have hmono : μ.real E_cross ≤ μ.real {ω | thresh ≤ f ω} := measureReal_mono hsub
      have hJ_cross : 16 * (A.rank : ℝ) ≤ ε * δ * (J : ℝ) := by
        have h16 : (16 : ℝ) * (A.rank : ℝ) ≤ 36 * (Fintype.card n : ℝ) := by
          have hr_le : (A.rank : ℝ) ≤ Fintype.card n := (Nat.cast_le (α := ℝ)).mpr hrank_le
          linarith
        have hJ_inv : 36 * (Fintype.card n : ℝ) * (1 / (ε * δ)) ≤ J :=
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hJ
        have hmul := mul_le_mul_of_nonneg_left hJ_inv hεδ_pos.le
        rw [show ε * δ * (36 * (Fintype.card n : ℝ) * (1 / (ε * δ))) =
            36 * (Fintype.card n : ℝ) by field_simp [hεδ_pos.ne']] at hmul
        exact h16.trans hmul
      have hrate : ((A.rank : ℝ) / (J : ℝ)) * ‖Rstar‖ ^ 2 ≤ (δ / 2) * thresh := by
        dsimp only [thresh]
        have hJ_pos_real : (0 : ℝ) < J := Nat.cast_pos.mpr hJ_pos
        rw [show (δ / 2) * ((ε / 8) * ‖Rstar‖ ^ 2) = ((ε * δ) / 16) * ‖Rstar‖ ^ 2 by ring]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [div_le_div_iff₀ hJ_pos_real (by norm_num)]
        linarith
      have hle_thresh : thresh * μ.real E_cross ≤ thresh * (δ / 2) := by
        calc thresh * μ.real E_cross ≤ thresh * μ.real {ω | thresh ≤ f ω} :=
              mul_le_mul_of_nonneg_left hmono hthresh_pos.le
          _ ≤ ∫ ω, f ω ∂μ := hmark
          _ ≤ ((A.rank : ℝ) / (J : ℝ)) * ‖Rstar‖ ^ 2 := hint
          _ ≤ (δ / 2) * thresh := hrate
          _ = thresh * (δ / 2) := mul_comm _ _
      exact le_of_mul_le_mul_left hle_thresh hthresh_pos
  have hE_SE_compl : μ.real E_SEᶜ ≤ δ / 2 := by
    have hSE' : 1 - δ / 2 ≤ μ.real E_SE := hSE
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith
  have hgood_subset : E_SE ∩ E_crossᶜ ⊆
      {ω : Fin J → m | ∀ X_hat : Matrix n k 𝕜,
        (leverageRowSketch (𝕜 := 𝕜) p ω * A).IsMatrixLeastSquaresSol
          (leverageRowSketch (𝕜 := 𝕜) p ω * B) X_hat →
        ∀ X : Matrix n k 𝕜, ‖A * X_hat - B‖ ≤ (1 + ε) * ‖A * X - B‖} := by
    rintro ω ⟨hω_SE, hω_cross⟩ X_hat hX_hat X
    have hS_emb : (leverageRowSketch (𝕜 := 𝕜) p ω).IsSubspaceEmbedding
        (LinearMap.range Q.toEuclideanLin) (1 / 2) := by
      refine ⟨by norm_num, by norm_num, ?_⟩
      rintro _ ⟨x, rfl⟩
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hω_SE x
    have hcross_le : f ω ≤ (ε / 8) * ‖Rstar‖ ^ 2 := not_lt.mp hω_cross
    have hmin_hat : ∀ Y : Matrix n k 𝕜,
        ‖leverageRowSketch (𝕜 := 𝕜) p ω * A * X_hat - leverageRowSketch (𝕜 := 𝕜) p ω * B‖ ≤
        ‖leverageRowSketch (𝕜 := 𝕜) p ω * A * Y - leverageRowSketch (𝕜 := 𝕜) p ω * B‖ :=
      fun Y ↦ by simpa only [Matrix.mul_assoc] using hX_hat Y
    have hsq_bound := frobenius_norm_sketched_leastSquares_le_of_embedding B hQ hrange hS_emb
      hcross_le hmin_hat
    have h1_2ε : 1 + 4 * (ε / 8) / (1 - (1 / 2 : ℝ)) ^ 2 ≤ (1 + ε) ^ 2 := by
      have hid : 1 + 4 * (ε / 8) / (1 - (1 / 2 : ℝ)) ^ 2 = 1 + 2 * ε := by ring
      rw [hid]
      nlinarith [sq_nonneg ε]
    have hsq_Rstar : ‖A * X_hat - B‖ ^ 2 ≤ ((1 + ε) * ‖Rstar‖) ^ 2 := by
      rw [mul_pow]
      exact hsq_bound.trans (mul_le_mul_of_nonneg_right h1_2ε (sq_nonneg _))
    have hlin_Rstar : ‖A * X_hat - B‖ ≤ (1 + ε) * ‖Rstar‖ :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp hsq_Rstar
    have hRstar_opt : ‖Rstar‖ ≤ ‖A * X - B‖ := by
      simpa only [Rstar, norm_sub_rev] using frobenius_norm_mul_pinv_mul_sub_le A B X
    exact hlin_Rstar.trans (mul_le_mul_of_nonneg_left hRstar_opt (by linarith))
  have hunion : μ.real (E_SEᶜ ∪ E_cross) ≤ δ :=
    (measureReal_union_le E_SEᶜ E_cross).trans (by linarith)
  have hcompl_eq : (E_SE ∩ E_crossᶜ)ᶜ = E_SEᶜ ∪ E_cross := by
    ext ω
    simp
  have hgood_meas : 1 - δ ≤ μ.real (E_SE ∩ E_crossᶜ) := by
    have h1 := measureReal_compl (μ := μ) (s := E_SE ∩ E_crossᶜ) MeasurableSet.of_discrete
    rw [probReal_univ, hcompl_eq] at h1
    linarith
  exact hgood_meas.trans (measureReal_mono hgood_subset)

end LeverageLeastSquaresTheorem

section SketchDistortion

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n s r : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype s]

/-- **Spectral distortion of a sketching matrix** `S : Matrix s m 𝕜` with respect to an orthonormal
column basis `Q : Matrix m r 𝕜` of the design column space:
`D(S, Q) = ‖S * Q‖₂ / σ_min⁺(S * Q) - 1`. -/
noncomputable def sketchDistortion (S : Matrix s m 𝕜) (Q : Matrix m r 𝕜) [Fintype r]
    [DecidableEq r] : ℝ :=
  (S * Q).rankCondNumber - 1

/-- Definitional expansion of `Matrix.sketchDistortion`. -/
theorem sketchDistortion_def (S : Matrix s m 𝕜) (Q : Matrix m r 𝕜) [Fintype r] [DecidableEq r] :
    S.sketchDistortion Q = ‖S * Q‖ / (S * Q).minPosSingularValue - 1 := by
  rw [sketchDistortion, rankCondNumber_def]

/-- If `Q : Matrix m r 𝕜` has orthonormal columns (`Qᴴ * Q = 1`) with `Nonempty r` and
`S : Matrix s m 𝕜` is an `ε`-subspace embedding of `range Q`, then `S * Q` has full column rank,
`√(1 - ε) ≤ (S * Q).minPosSingularValue`, `‖S * Q‖ ≤ √(1 + ε)`, and
`S.sketchDistortion Q ≤ √((1 + ε) / (1 - ε)) - 1`. -/
theorem sketchDistortion_le_of_isSubspaceEmbedding [DecidableEq m] [Fintype r] [DecidableEq r]
    [Nonempty r] {S : Matrix s m 𝕜} {Q : Matrix m r 𝕜} {ε : ℝ} (hQ : Qᴴ * Q = 1)
    (hS : S.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) :
    √(1 - ε) ≤ (S * Q).minPosSingularValue ∧
      ‖S * Q‖ ≤ √(1 + ε) ∧
      S.sketchDistortion Q ≤ √((1 + ε) / (1 - ε)) - 1 := by
  have hinj : Function.Injective (S * Q).toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (hS.mulVec_injective_mul hQ (congrArg WithLp.ofLp hxy))
  have hmin_eq : (S * Q).minPosSingularValue = (S * Q).minSingularValue :=
    minPosSingularValue_eq_minSingularValue_of_injective hinj
  have hnorm_le : ‖S * Q‖ ≤ √(1 + ε) := by
    change ‖(S * Q).toEuclideanLin.toContinuousLinearMap‖ ≤ √(1 + ε)
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    change ‖(S * Q).toEuclideanLin x‖ ≤ √(1 + ε) * ‖x‖
    have hnormQ : ‖Q.toEuclideanLin x‖ = ‖x‖ := by
      rw [← coe_toEuclideanLinearIsometry hQ]
      exact (toEuclideanLinearIsometry hQ).norm_map x
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    exact (hnormQ ▸ hS.norm_le_sqrt_mul ⟨x, rfl⟩)
  have hmin_ge : √(1 - ε) ≤ (S * Q).minPosSingularValue := by
    rw [hmin_eq, minSingularValue_def]
    have hpos_card : 0 < Fintype.card r := Fintype.card_pos
    let v := (S * Q).toEuclideanLin.rightSingularBasis
    let idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 r)) :=
      ⟨Fintype.card r - 1, by rw [finrank_euclideanSpace]; exact Nat.sub_lt hpos_card Nat.one_pos⟩
    have hv_norm : ‖v idx‖ = 1 := v.norm_eq_one idx
    have hsing_eq : (S * Q).toEuclideanLin.singularValues (Fintype.card r - 1) =
        ‖(S * Q).toEuclideanLin (v idx)‖ :=
      ((S * Q).toEuclideanLin.norm_apply_rightSingularBasis idx).symm
    have hnormQ : ‖Q.toEuclideanLin (v idx)‖ = 1 := by
      rw [← coe_toEuclideanLinearIsometry hQ, (toEuclideanLinearIsometry hQ).norm_map, hv_norm]
    have hlo := hS.sqrt_mul_norm_le ⟨v idx, rfl⟩
    rw [hnormQ, mul_one, ← LinearMap.comp_apply, ← toLpLin_mul_same 2] at hlo
    change √(1 - ε) ≤ ‖(S * Q).toEuclideanLin (v idx)‖ at hlo
    rw [← hsing_eq] at hlo
    exact hlo
  have hden_pos : 0 < √(1 - ε) := Real.sqrt_pos.mpr hS.one_sub_pos
  have hdist : S.sketchDistortion Q ≤ √((1 + ε) / (1 - ε)) - 1 := by
    rw [sketchDistortion_def, Real.sqrt_div (by linarith [hS.nonneg])]
    exact sub_le_sub_right
      (div_le_div₀ (by linarith [norm_nonneg (S * Q)]) hnorm_le hden_pos hmin_ge) 1
  exact ⟨hmin_ge, hnorm_le, hdist⟩

/-- **SVD distortion computation identity**: if `A : Matrix m n 𝕜` factors as `A = Q * Sigma * Vᴴ`
where `Sigma : Matrix r r 𝕜` is invertible (`IsUnit Sigma`) and `V : Matrix n r 𝕜` has orthonormal
columns (`Vᴴ * V = 1`), then `S * Q = S * A * V * Sigma⁻¹`, and consequently
`S.sketchDistortion Q = S.sketchDistortion (A * V * Sigma⁻¹)`. -/
theorem sketchDistortion_eq_of_svd_factorization [Fintype r] [DecidableEq r]
    (S : Matrix s m 𝕜) {A : Matrix m n 𝕜} {Q : Matrix m r 𝕜} {Sigma : Matrix r r 𝕜}
    {V : Matrix n r 𝕜} (hSigma : IsUnit Sigma) (hV : Vᴴ * V = 1)
    (hSVD : A = Q * Sigma * Vᴴ) :
    S * Q = S * A * V * Sigma⁻¹ ∧
      S.sketchDistortion Q = S.sketchDistortion (A * V * Sigma⁻¹) := by
  have hdet : IsUnit Sigma.det := (isUnit_iff_isUnit_det Sigma).mp hSigma
  have hSQ : S * Q = S * A * V * Sigma⁻¹ := by
    calc S * Q = S * Q * (Sigma * Sigma⁻¹) := by rw [mul_nonsing_inv Sigma hdet, Matrix.mul_one]
      _ = S * Q * (Sigma * (Vᴴ * V) * Sigma⁻¹) := by rw [hV, Matrix.mul_one]
      _ = S * (Q * Sigma * Vᴴ) * V * Sigma⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S * A * V * Sigma⁻¹ := by rw [hSVD]
  refine ⟨hSQ, ?_⟩
  simp only [sketchDistortion_def, Matrix.mul_assoc] at hSQ ⊢
  rw [hSQ]

end SketchDistortion

/-! ### 4. Concrete rank-deficient and conditioning witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Concrete rank-`1` `3 × 2` real matrix witness verifying `mpLeverageScore`,
`mpLeverageScore_eq_of_real`, and `sum_mpLeverageScore_eq_rank = 1`. -/
theorem mpLeverageScore_witness_rank_one :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3, 0], ![4, 0], ![0, 0]]
    A.rank = 1 ∧
      A.mpLeverageScore 0 = 9 / 25 ∧
      A.mpLeverageScore 1 = 16 / 25 ∧
      A.mpLeverageScore 2 = 0 ∧
      ∑ i : Fin 3, A.mpLeverageScore i = (A.rank : ℝ) := by
  intro A
  let Q : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5], ![0]]
  let V : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![5, 0]]
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hQconj : Qᴴ * Q = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ
  have hAQV : A = Q * V := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Q, V, Matrix.mul_apply]
  have hV_surj : Function.Surjective V.toEuclideanLin := by
    intro y
    refine ⟨WithLp.toLp 2 ![y.ofLp 0 / 5, 0], WithLp.ofLp_injective 2 ?_⟩
    ext i
    fin_cases i
    simp [V, toEuclideanLin, toLpLin_apply]
  have hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
    rw [hAQV]
    ext y
    simp only [LinearMap.mem_range, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    exact ⟨fun ⟨z, hz⟩ ↦ let ⟨x, hx⟩ := hV_surj z; ⟨x, hx.symm ▸ hz⟩,
      fun ⟨x, hx⟩ ↦ ⟨V.toEuclideanLin x, hx⟩⟩
  have hrank : A.rank = 1 := by
    rw [A.rank_eq_finrank_range_toEuclideanLin, ← hrange, ← Q.rank_eq_finrank_range_toEuclideanLin,
      (isUnitaryCols_iff.mpr hQconj).rank_eq_card, Fintype.card_fin]
  have hl0 : A.mpLeverageScore 0 = 9 / 25 := by
    rw [mpLeverageScore_eq_leverageScore hQconj hrange 0, Fin.sum_univ_one]
    simp [Q]; norm_num
  have hl1 : A.mpLeverageScore 1 = 16 / 25 := by
    rw [mpLeverageScore_eq_leverageScore hQconj hrange 1, Fin.sum_univ_one]
    simp [Q]; norm_num
  have hl2 : A.mpLeverageScore 2 = 0 := by
    rw [mpLeverageScore_eq_leverageScore hQconj hrange 2, Fin.sum_univ_one]
    simp [Q]
  refine ⟨hrank, hl0, hl1, hl2, ?_⟩
  rw [Fin.sum_univ_three, hl0, hl1, hl2, hrank]
  norm_num

/-- Non-vacuity instantiation of `Matrix.probReal_leverageScore_leastSquares` on the rank-`1`
`3 × 2` real matrix `A` with `ε = 1 / 2`, `δ = 1 / 2`, and `J = 288`. -/
theorem leverageScore_leastSquares_witness_fin_three :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3, 0], ![4, 0], ![0, 0]]
    have hA : A ≠ 0 := fun h ↦ by simpa [A] using congrArg (fun M ↦ M 0 0) h
    let B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![5], ![1]]
    let p : Fin 3 → ℝ := fun i ↦ (A.mpLeverageScorePMF hA i).toReal
    1 - (1 / 2 : ℝ) ≤ (A.mpLeverageScoreProductMeasure hA 288).real
      {ω : Fin 288 → Fin 3 | ∀ X_hat : Matrix (Fin 2) (Fin 1) ℝ,
        (leverageRowSketch (𝕜 := ℝ) p ω * A).IsMatrixLeastSquaresSol
          (leverageRowSketch (𝕜 := ℝ) p ω * B) X_hat →
        ∀ X : Matrix (Fin 2) (Fin 1) ℝ, ‖A * X_hat - B‖ ≤ (1 + 1 / 2 : ℝ) * ‖A * X - B‖} := by
  intro A hA B p
  have hlog : Real.log ((Fintype.card (Fin 2) : ℝ) / (1 / 2)) ≤ 4 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hexp4 : (16 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith
    have hlt : (Fintype.card (Fin 2) : ℝ) / (1 / 2) < Real.exp 4 := by
      norm_num
      linarith
    exact (Real.log_lt_log (by norm_num) hlt).le.trans_eq (Real.log_exp 4)
  have hJ : 36 * (Fintype.card (Fin 2) : ℝ) *
      max (Real.log ((Fintype.card (Fin 2) : ℝ) / (1 / 2))) ((1 : ℝ) / ((1 / 2) * (1 / 2))) ≤
      ((288 : ℕ) : ℝ) := by
    have hmax : max (Real.log ((Fintype.card (Fin 2) : ℝ) / (1 / 2)))
        ((1 : ℝ) / ((1 / 2) * (1 / 2))) = 4 := by
      rw [max_eq_right]
      · norm_num
      · exact hlog.trans (by norm_num)
    rw [hmax]
    norm_num
  exact probReal_leverageScore_leastSquares hA B (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hJ

end Witnesses

end Matrix
