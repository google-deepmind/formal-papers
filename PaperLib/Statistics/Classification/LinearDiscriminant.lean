/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Linear Discriminant Analysis, Scatter Matrices, and the Fisher–Rayleigh Quotient

Finite-sample algebraic, spectral-rank, and variational theory of multi-class Linear Discriminant
Analysis over real feature spaces `δ → ℝ`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Statistics.classMean`, `PaperLib.Statistics.overallMean`,
  `PaperLib.Statistics.classFiber`: sample centroids and class-label fibers.
* `PaperLib.Statistics.classScatter`, `PaperLib.Statistics.centeredClassMatrix`,
  `PaperLib.Statistics.withinClassScatter`, `PaperLib.Statistics.betweenClassScatter`,
  `PaperLib.Statistics.totalScatter`: empirical scatter matrices and centered class data matrix.
* `PaperLib.Statistics.translateRows`: uniform row translation of a data matrix.
* `PaperLib.Statistics.fisherRayleighQuotient`, `PaperLib.Statistics.fisherRayleighFDeriv`:
  generalized Fisher–Rayleigh quotient and its Fréchet differential.

## Main results

* `PaperLib.Statistics.sum_card_eq_card`, `PaperLib.Statistics.sum_card_smul_classMean`,
  `PaperLib.Statistics.overallMean_eq_weighted_sum_classMean`,
  `PaperLib.Statistics.transpose_centeredClassMatrix_mul_self`: partition centroid identities and
  centered Gram factorization $M_S^\top M_S = S_S$.
* `PaperLib.Statistics.classScatter_mul`, `PaperLib.Statistics.withinClassScatter_mul`,
  `PaperLib.Statistics.betweenClassScatter_mul`, `PaperLib.Statistics.totalScatter_mul`,
  `PaperLib.Statistics.betweenClassScatter_translateRows`: projection congruence and uniform
  row-translation invariance.
* `PaperLib.Statistics.posSemidef_withinClassScatter`,
  `PaperLib.Statistics.posSemidef_betweenClassScatter`,
  `PaperLib.Statistics.withinClassScatter_add_betweenClassScatter`,
  `PaperLib.Statistics.rank_betweenClassScatter_le`: positive semidefiniteness, ANOVA scatter
  decomposition $S_w + S_b = S_t$, and between-class rank bound $\mathrm{rank}(S_b) \le |\kappa|-1$.
* `PaperLib.Statistics.hasFDerivAt_fisherRayleighQuotient`,
  `PaperLib.Statistics.fderiv_fisherRayleighQuotient_eq_zero_iff`,
  `PaperLib.Statistics.fisherRayleighQuotient_le_of_quadForm_le`,
  `PaperLib.Statistics.fisherRayleighQuotient_eq_of_genEigenvec`: Fréchet stationarity and
  generalized eigenvalue optimality for the Fisher–Rayleigh quotient.

## References

* R. A. Fisher, *The use of multiple measurements in taxonomic problems*, Annals of Eugenics 7
  (1936), no. 2, 179–188, `doi:10.1111/j.1469-1809.1936.tb02137.x`.
* C. R. Rao, *The utilization of multiple measurements in problems of biological classification*,
  Journal of the Royal Statistical Society Series B (Statistical Methodology) 10 (1948), no. 2,
  159–203, `doi:10.1111/j.2517-6161.1948.tb00008.x`.
* T. Hastie, R. Tibshirani, and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer, New York, 2009, `ISBN 978-0-387-84857-0`, `doi:10.1007/978-0-387-84858-7`.
* Luis Suarez, Maria K. Cameron, William F. Fagan, Doron Levy, *A predator-prey model with
  age-structured role reversal*, arXiv:2502.19748 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Statistics

/-! ### Class and overall sample means and partition identities -/

section MeansAndPartitions

variable {ι κ δ : Type*}

/-- Sample mean vector $|S|^{-1} \sum_{k \in S} X_k$ of the rows of `X` indexed by `S`. -/
noncomputable def classMean (S : Finset ι) (X : Matrix ι δ ℝ) : δ → ℝ :=
  (S.card : ℝ)⁻¹ • ∑ k ∈ S, X k

@[grind =]
theorem classMean_apply (S : Finset ι) (X : Matrix ι δ ℝ) (j : δ) :
    classMean S X j = (S.card : ℝ)⁻¹ * ∑ k ∈ S, X k j := by
  rw [classMean, Pi.smul_apply, smul_eq_mul]
  exact congrArg ((S.card : ℝ)⁻¹ * ·) (Finset.sum_apply j S fun k ↦ X k)

/-- Multiplying `classMean S X` by `S.card` recovers the row sum $\sum_{k \in S} X_k$. -/
theorem card_smul_classMean (S : Finset ι) (X : Matrix ι δ ℝ) :
    (S.card : ℝ) • classMean S X = ∑ k ∈ S, X k := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.card_empty, Nat.cast_zero, zero_smul]
    exact (Finset.sum_empty (f := fun k ↦ X k)).symm
  · rw [classMean, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne'), one_smul]

/-- Centered rows over any finite subset `S` sum to zero: $\sum_{k \in S} (X_k - \mu_S) = 0$. -/
theorem sum_sub_classMean (S : Finset ι) (X : Matrix ι δ ℝ) :
    ∑ k ∈ S, (X k - classMean S X) = 0 := by
  ext j; rw [Finset.sum_apply j S fun k ↦ X k - classMean S X]
  simp only [Pi.sub_apply, Pi.zero_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    classMean_apply]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne'), one_mul, sub_self]

/-- The sample mean over the empty subset is zero. -/
@[simp]
theorem classMean_empty (X : Matrix ι δ ℝ) : classMean ∅ X = 0 := by
  ext j; simp [classMean_apply]

/-- The sample mean over a singleton subset `{k}` equals row `X k`. -/
@[simp]
theorem classMean_singleton (k : ι) (X : Matrix ι δ ℝ) : classMean {k} X = X k := by
  ext j; simp [classMean_apply]

/-- Grand sample mean vector $|\iota|^{-1} \sum_{k \in \iota} X_k$ across all rows of `X`. -/
noncomputable def overallMean [Fintype ι] (X : Matrix ι δ ℝ) : δ → ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ k : ι, X k

@[grind =]
theorem overallMean_apply [Fintype ι] (X : Matrix ι δ ℝ) (j : δ) :
    overallMean X j = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, X k j := by
  rw [overallMean, Pi.smul_apply, smul_eq_mul]
  exact congrArg ((Fintype.card ι : ℝ)⁻¹ * ·) (Finset.sum_apply j Finset.univ fun k ↦ X k)

/-- The grand sample mean equals the subset sample mean over `Finset.univ`. -/
theorem overallMean_eq_classMean_univ [Fintype ι] (X : Matrix ι δ ℝ) :
    overallMean X = classMean Finset.univ X := by simp [overallMean, classMean]

/-- Multiplying `overallMean X` by `Fintype.card ι` recovers the total row sum
$\sum_{k \in \iota} X_k$. -/
theorem card_smul_overallMean [Fintype ι] (X : Matrix ι δ ℝ) :
    (Fintype.card ι : ℝ) • overallMean X = ∑ k : ι, X k := by
  rw [overallMean_eq_classMean_univ, ← Finset.card_univ, card_smul_classMean]

/-- Centered rows across all of `ι` sum to zero: $\sum_{k \in \iota} (X_k - \mu) = 0$. -/
theorem sum_sub_overallMean [Fintype ι] (X : Matrix ι δ ℝ) :
    ∑ k : ι, (X k - overallMean X) = 0 := by
  simpa [overallMean_eq_classMean_univ] using sum_sub_classMean Finset.univ X

/-- Fiber $\{k \in \iota \mid \mathrm{label}(k) = c\}$ of sample indices assigned to class `c`. -/
def classFiber [Fintype ι] [DecidableEq κ] (label : ι → κ) (c : κ) : Finset ι :=
  Finset.univ.filter fun k ↦ label k = c

@[simp, grind =]
theorem mem_classFiber [Fintype ι] [DecidableEq κ] (label : ι → κ) (c : κ) (k : ι) :
    k ∈ classFiber label c ↔ label k = c := by simp [classFiber]

/-- Distinct class-label fibers are pairwise disjoint. -/
theorem pairwise_disjoint_classFiber [Fintype ι] [DecidableEq κ] (label : ι → κ) :
    Pairwise fun c₁ c₂ ↦ Disjoint (classFiber label c₁) (classFiber label c₂) := by
  intro c₁ c₂ hne; rw [Finset.disjoint_left]; intro k hk₁ hk₂
  rw [mem_classFiber] at hk₁ hk₂; exact hne (hk₁.symm.trans hk₂)

/-- Every sample index belongs to the fiber of its assigned class label. -/
theorem exists_mem_classFiber [Fintype ι] [DecidableEq κ] (label : ι → κ) (k : ι) :
    ∃ c : κ, k ∈ classFiber label c := ⟨label k, by simp⟩

private lemma sum_over_partition [Fintype ι] [Fintype κ] {M : Type*} [AddCommMonoid M]
    {I : κ → Finset ι} (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (I c₁) (I c₂))
    (hcov : ∀ k : ι, ∃ c : κ, k ∈ I c) (f : ι → M) : (∑ c : κ, ∑ k ∈ I c, f k) = ∑ k : ι, f k := by
  classical
  have hbi : ((Finset.univ : Finset κ) : Set κ).PairwiseDisjoint I :=
    fun c₁ _ c₂ _ hne ↦ hdisj hne
  have huniv : Finset.univ.biUnion I = Finset.univ := by ext k; simp [hcov k]
  rw [← Finset.sum_biUnion hbi, huniv]

/-- Class cardinalities across a pairwise-disjoint cover sum to `Fintype.card ι`. -/
theorem sum_card_eq_card [Fintype ι] [Fintype κ] {I : κ → Finset ι}
    (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (I c₁) (I c₂)) (hcov : ∀ k : ι, ∃ c : κ, k ∈ I c) :
    ∑ c : κ, (I c).card = Fintype.card ι := by
  simpa using sum_over_partition hdisj hcov fun _ : ι ↦ (1 : ℕ)

/-- Weighted class centroids sum to $\sum_{k \in \iota} X_k$ across any partition of `ι`. -/
theorem sum_card_smul_classMean [Fintype ι] [Fintype κ] {I : κ → Finset ι}
    (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (I c₁) (I c₂)) (hcov : ∀ k : ι, ∃ c : κ, k ∈ I c)
    (X : Matrix ι δ ℝ) : ∑ c : κ, ((I c).card : ℝ) • classMean (I c) X = ∑ k : ι, X k := by
  simp_rw [card_smul_classMean]; exact sum_over_partition hdisj hcov fun k ↦ X k

/-- The grand sample mean equals the cardinality-weighted average of the class centroids. -/
theorem overallMean_eq_weighted_sum_classMean [Fintype ι] [Fintype κ] {I : κ → Finset ι}
    (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (I c₁) (I c₂)) (hcov : ∀ k : ι, ∃ c : κ, k ∈ I c)
    (X : Matrix ι δ ℝ) :
    overallMean X = (Fintype.card ι : ℝ)⁻¹ • ∑ c : κ, ((I c).card : ℝ) • classMean (I c) X := by
  rw [sum_card_smul_classMean hdisj hcov, overallMean]

end MeansAndPartitions

/-! ### Class, within-class, between-class, and total scatter matrices -/

section ScatterMatrices

variable {ι κ δ : Type*}

/-- Empirical scatter matrix $\sum_{k \in S} (X_k - \mu_S)(X_k - \mu_S)^\top$ of subset `S`. -/
noncomputable def classScatter (S : Finset ι) (X : Matrix ι δ ℝ) : Matrix δ δ ℝ :=
  ∑ k ∈ S, Matrix.vecMulVec (X k - classMean S X) (X k - classMean S X)

@[grind =]
theorem classScatter_apply (S : Finset ι) (X : Matrix ι δ ℝ) (i j : δ) :
    classScatter S X i j =
      ∑ k ∈ S, (X k i - classMean S X i) * (X k j - classMean S X j) := by
  simp [classScatter, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The empirical scatter matrix over the empty subset is zero. -/
@[simp]
theorem classScatter_empty (X : Matrix ι δ ℝ) : classScatter ∅ X = 0 := by
  ext i j; simp [classScatter_apply]

/-- The empirical scatter matrix over a singleton subset `{k}` is zero. -/
@[simp]
theorem classScatter_singleton (k : ι) (X : Matrix ι δ ℝ) : classScatter {k} X = 0 := by
  ext i j; simp [classScatter_apply]

/-- Centered class data matrix indexed by `{k : ι // k ∈ S}` with rows $X_k - \mu_S$. -/
noncomputable def centeredClassMatrix (S : Finset ι) (X : Matrix ι δ ℝ) : Matrix S δ ℝ :=
  Matrix.of fun k j ↦ X k.val j - classMean S X j

@[grind =]
theorem centeredClassMatrix_apply (S : Finset ι) (X : Matrix ι δ ℝ) (k : S) (j : δ) :
    centeredClassMatrix S X k j = X k.val j - classMean S X j := by rfl

/-- Gram factorization $M_S^\top M_S = S_S$ for `classScatter S X`. -/
theorem transpose_centeredClassMatrix_mul_self (S : Finset ι) (X : Matrix ι δ ℝ) :
    (centeredClassMatrix S X)ᵀ * centeredClassMatrix S X = classScatter S X := by
  ext i j
  rw [Matrix.mul_apply, classScatter_apply, ← S.sum_attach]
  simp [Finset.univ_eq_attach, centeredClassMatrix_apply]

/-- Pooled within-class scatter matrix $S_w = \sum_{c \in \kappa} S_{I_c}(X)$. -/
noncomputable def withinClassScatter [Fintype κ] (I : κ → Finset ι) (X : Matrix ι δ ℝ) :
    Matrix δ δ ℝ := ∑ c : κ, classScatter (I c) X

@[grind =]
theorem withinClassScatter_apply [Fintype κ] (I : κ → Finset ι) (X : Matrix ι δ ℝ) (i j : δ) :
    withinClassScatter I X i j = ∑ c : κ, classScatter (I c) X i j := by
  simp [withinClassScatter, Matrix.sum_apply]

/-- Between-class scatter matrix
$S_b = \sum_{c \in \kappa} |I_c| (\mu_{I_c} - \mu)(\mu_{I_c} - \mu)^\top$. -/
noncomputable def betweenClassScatter [Fintype ι] [Fintype κ] (I : κ → Finset ι)
    (X : Matrix ι δ ℝ) : Matrix δ δ ℝ :=
  ∑ c : κ, ((I c).card : ℝ) •
    Matrix.vecMulVec (classMean (I c) X - overallMean X) (classMean (I c) X - overallMean X)

@[grind =]
theorem betweenClassScatter_apply [Fintype ι] [Fintype κ] (I : κ → Finset ι) (X : Matrix ι δ ℝ)
    (i j : δ) : betweenClassScatter I X i j = ∑ c : κ, ((I c).card : ℝ) *
      ((classMean (I c) X i - overallMean X i) * (classMean (I c) X j - overallMean X j)) := by
  simp [betweenClassScatter, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Total sample scatter matrix $S_t = \sum_{k \in \iota} (X_k - \mu)(X_k - \mu)^\top$. -/
noncomputable def totalScatter [Fintype ι] (X : Matrix ι δ ℝ) : Matrix δ δ ℝ :=
  ∑ k : ι, Matrix.vecMulVec (X k - overallMean X) (X k - overallMean X)

@[grind =]
theorem totalScatter_apply [Fintype ι] (X : Matrix ι δ ℝ) (i j : δ) :
    totalScatter X i j = ∑ k : ι, (X k i - overallMean X i) * (X k j - overallMean X j) := by
  simp [totalScatter, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The total scatter matrix equals `classScatter Finset.univ X`. -/
theorem totalScatter_eq_classScatter_univ [Fintype ι] (X : Matrix ι δ ℝ) :
    totalScatter X = classScatter Finset.univ X := by
  simp [totalScatter, classScatter, overallMean_eq_classMean_univ]

end ScatterMatrices

/-! ### Linear projection equivariance and row-translation invariance -/

section ProjectionAndTranslation

variable {ι κ δ δ₁ : Type*}

private lemma row_mul_eq_transpose_mulVec [Fintype δ] (X : Matrix ι δ ℝ) (W : Matrix δ δ₁ ℝ)
    (k : ι) : (X * W) k = Wᵀ *ᵥ X k := by
  ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma vecMulVec_transpose_mulVec [Fintype δ] (W : Matrix δ δ₁ ℝ) (u v : δ → ℝ) :
    Matrix.vecMulVec (Wᵀ *ᵥ u) (Wᵀ *ᵥ v) = Wᵀ * Matrix.vecMulVec u v * W := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Right-multiplying `X` by `W` transforms `classMean` via `Wᵀ *ᵥ ·`. -/
theorem classMean_mul [Fintype δ] (S : Finset ι) (X : Matrix ι δ ℝ) (W : Matrix δ δ₁ ℝ) :
    classMean S (X * W) = Wᵀ *ᵥ classMean S X := by
  ext j
  simp only [classMean_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Right-multiplying `X` by `W` transforms `overallMean` via `Wᵀ *ᵥ ·`. -/
theorem overallMean_mul [Fintype ι] [Fintype δ] (X : Matrix ι δ ℝ) (W : Matrix δ δ₁ ℝ) :
    overallMean (X * W) = Wᵀ *ᵥ overallMean X := by
  rw [overallMean_eq_classMean_univ, overallMean_eq_classMean_univ, classMean_mul]

/-- Subset scatter transforms by congruence $S_S(X W) = W^\top S_S(X) W$. -/
theorem classScatter_mul [Fintype δ] (S : Finset ι) (X : Matrix ι δ ℝ) (W : Matrix δ δ₁ ℝ) :
    classScatter S (X * W) = Wᵀ * classScatter S X * W := by
  rw [classScatter, classScatter, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [row_mul_eq_transpose_mulVec, classMean_mul, ← Matrix.mulVec_sub, vecMulVec_transpose_mulVec]

/-- Within-class scatter transforms by congruence $S_w(X W) = W^\top S_w(X) W$. -/
theorem withinClassScatter_mul [Fintype κ] [Fintype δ] (I : κ → Finset ι) (X : Matrix ι δ ℝ)
    (W : Matrix δ δ₁ ℝ) : withinClassScatter I (X * W) = Wᵀ * withinClassScatter I X * W := by
  rw [withinClassScatter, withinClassScatter, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ classScatter_mul (I c) X W

/-- Between-class scatter transforms by congruence $S_b(X W) = W^\top S_b(X) W$. -/
theorem betweenClassScatter_mul [Fintype ι] [Fintype κ] [Fintype δ] (I : κ → Finset ι)
    (X : Matrix ι δ ℝ) (W : Matrix δ δ₁ ℝ) :
    betweenClassScatter I (X * W) = Wᵀ * betweenClassScatter I X * W := by
  rw [betweenClassScatter, betweenClassScatter, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [classMean_mul, overallMean_mul, ← Matrix.mulVec_sub, vecMulVec_transpose_mulVec,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Total scatter transforms by congruence $S_t(X W) = W^\top S_t(X) W$. -/
theorem totalScatter_mul [Fintype ι] [Fintype δ] (X : Matrix ι δ ℝ) (W : Matrix δ δ₁ ℝ) :
    totalScatter (X * W) = Wᵀ * totalScatter X * W := by
  rw [totalScatter_eq_classScatter_univ, totalScatter_eq_classScatter_univ, classScatter_mul]

/-- Uniform translation of every sample row of `X` by a shift vector `v : δ → ℝ`. -/
def translateRows (X : Matrix ι δ ℝ) (v : δ → ℝ) : Matrix ι δ ℝ :=
  Matrix.of fun k j ↦ X k j + v j

@[simp, grind =]
theorem translateRows_apply (X : Matrix ι δ ℝ) (v : δ → ℝ) (k : ι) (j : δ) :
    translateRows X v k j = X k j + v j := by rfl

private lemma translateRows_row (X : Matrix ι δ ℝ) (v : δ → ℝ) (k : ι) :
    translateRows X v k = X k + v := by ext j; simp

/-- Uniform row translation shifts `classMean S` by `v` for nonempty `S`. -/
theorem classMean_translateRows {S : Finset ι} (hS : S.Nonempty) (X : Matrix ι δ ℝ)
    (v : δ → ℝ) : classMean S (translateRows X v) = classMean S X + v := by
  have hne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  ext j; simp [classMean_apply, Finset.sum_add_distrib, mul_add, hne]

/-- Uniform row translation shifts `overallMean` by `v` on nonempty `ι`. -/
theorem overallMean_translateRows [Fintype ι] [Nonempty ι] (X : Matrix ι δ ℝ) (v : δ → ℝ) :
    overallMean (translateRows X v) = overallMean X + v := by
  rw [overallMean_eq_classMean_univ, overallMean_eq_classMean_univ]
  exact classMean_translateRows Finset.univ_nonempty X v

/-- Subset scatter is invariant under uniform row translation. -/
@[simp]
theorem classScatter_translateRows (S : Finset ι) (X : Matrix ι δ ℝ) (v : δ → ℝ) :
    classScatter S (translateRows X v) = classScatter S X := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [classScatter]
  · rw [classScatter, classScatter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [translateRows_row, classMean_translateRows hS, add_sub_add_right_eq_sub]

/-- Within-class scatter is invariant under uniform row translation. -/
@[simp]
theorem withinClassScatter_translateRows [Fintype κ] (I : κ → Finset ι) (X : Matrix ι δ ℝ)
    (v : δ → ℝ) : withinClassScatter I (translateRows X v) = withinClassScatter I X := by
  simp [withinClassScatter]

/-- Between-class scatter is unconditionally invariant under uniform row translation. -/
@[simp]
theorem betweenClassScatter_translateRows [Fintype ι] [Fintype κ] (I : κ → Finset ι)
    (X : Matrix ι δ ℝ) (v : δ → ℝ) :
    betweenClassScatter I (translateRows X v) = betweenClassScatter I X := by
  rw [betweenClassScatter, betweenClassScatter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rcases (I c).eq_empty_or_nonempty with hc | hc
  · simp [hc]
  · have : Nonempty ι := ⟨hc.choose⟩
    rw [classMean_translateRows hc, overallMean_translateRows, add_sub_add_right_eq_sub]

/-- Total scatter is invariant under uniform row translation. -/
@[simp]
theorem totalScatter_translateRows [Fintype ι] (X : Matrix ι δ ℝ) (v : δ → ℝ) :
    totalScatter (translateRows X v) = totalScatter X := by
  rw [totalScatter_eq_classScatter_univ, totalScatter_eq_classScatter_univ,
    classScatter_translateRows]

end ProjectionAndTranslation

/-! ### Symmetry, positive semidefiniteness, ANOVA decomposition, and between-class rank bound -/

section PSDAnovaAndRank

variable {ι κ δ : Type*}

private lemma isSymm_vecMulVec_self (u : δ → ℝ) : (Matrix.vecMulVec u u).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma isSymm_sum {α : Type*} (s : Finset α) (f : α → Matrix δ δ ℝ)
    (hf : ∀ a ∈ s, (f a).IsSymm) : (∑ a ∈ s, f a).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]; exact Finset.sum_congr rfl fun a ha ↦ hf a ha

/-- Every subset scatter matrix is symmetric. -/
theorem isSymm_classScatter (S : Finset ι) (X : Matrix ι δ ℝ) : (classScatter S X).IsSymm :=
  isSymm_sum S _ fun _ _ ↦ isSymm_vecMulVec_self _

/-- The within-class scatter matrix is symmetric. -/
theorem isSymm_withinClassScatter [Fintype κ] (I : κ → Finset ι) (X : Matrix ι δ ℝ) :
    (withinClassScatter I X).IsSymm :=
  isSymm_sum Finset.univ _ fun c _ ↦ isSymm_classScatter (I c) X

/-- The between-class scatter matrix is symmetric. -/
theorem isSymm_betweenClassScatter [Fintype ι] [Fintype κ] (I : κ → Finset ι) (X : Matrix ι δ ℝ) :
    (betweenClassScatter I X).IsSymm :=
  isSymm_sum Finset.univ _ fun _ _ ↦ (isSymm_vecMulVec_self _).smul _

/-- The total scatter matrix is symmetric. -/
theorem isSymm_totalScatter [Fintype ι] (X : Matrix ι δ ℝ) : (totalScatter X).IsSymm :=
  isSymm_sum Finset.univ _ fun _ _ ↦ isSymm_vecMulVec_self _

private lemma dotProduct_vecMulVec_self_mulVec [Fintype δ] (u v : δ → ℝ) :
    v ⬝ᵥ (Matrix.vecMulVec u u *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mulVec_finset_sum {α : Type*} [Fintype δ] (s : Finset α) (f : α → Matrix δ δ ℝ)
    (v : δ → ℝ) : (∑ a ∈ s, f a) *ᵥ v = ∑ a ∈ s, f a *ᵥ v := by
  ext i; rw [Finset.sum_apply i s fun a ↦ f a *ᵥ v]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

/-- Quadratic form identity $v^\top S_S(X) v = \sum_{k \in S} ((X_k - \mu_S) \cdot v)^2$. -/
theorem dotProduct_classScatter_mulVec [Fintype δ] (S : Finset ι) (X : Matrix ι δ ℝ)
    (v : δ → ℝ) : v ⬝ᵥ (classScatter S X *ᵥ v) = ∑ k ∈ S, ((X k - classMean S X) ⬝ᵥ v) ^ 2 := by
  rw [classScatter, mulVec_finset_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ ↦ dotProduct_vecMulVec_self_mulVec _ v

/-- Quadratic form evaluation for `withinClassScatter`. -/
theorem dotProduct_withinClassScatter_mulVec [Fintype κ] [Fintype δ] (I : κ → Finset ι)
    (X : Matrix ι δ ℝ) (v : δ → ℝ) :
    v ⬝ᵥ (withinClassScatter I X *ᵥ v) =
      ∑ c : κ, ∑ k ∈ I c, ((X k - classMean (I c) X) ⬝ᵥ v) ^ 2 := by
  rw [withinClassScatter, mulVec_finset_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun c _ ↦ dotProduct_classScatter_mulVec (I c) X v

/-- Quadratic form evaluation for `betweenClassScatter`. -/
theorem dotProduct_betweenClassScatter_mulVec [Fintype ι] [Fintype κ] [Fintype δ]
    (I : κ → Finset ι) (X : Matrix ι δ ℝ) (v : δ → ℝ) :
    v ⬝ᵥ (betweenClassScatter I X *ᵥ v) =
      ∑ c : κ, ((I c).card : ℝ) * ((classMean (I c) X - overallMean X) ⬝ᵥ v) ^ 2 := by
  rw [betweenClassScatter, mulVec_finset_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec]

/-- Quadratic form evaluation for `totalScatter`. -/
theorem dotProduct_totalScatter_mulVec [Fintype ι] [Fintype δ] (X : Matrix ι δ ℝ) (v : δ → ℝ) :
    v ⬝ᵥ (totalScatter X *ᵥ v) = ∑ k : ι, ((X k - overallMean X) ⬝ᵥ v) ^ 2 := by
  rw [totalScatter, mulVec_finset_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ ↦ dotProduct_vecMulVec_self_mulVec _ v

private lemma posSemidef_vecMulVec_self (u : δ → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  have h : Matrix.vecMulVec u u =
      (Matrix.of fun (_ : Unit) j ↦ u j)ᴴ * Matrix.of fun (_ : Unit) j ↦ u j := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma posSemidef_finset_sum {α : Type*} (s : Finset α) (f : α → Matrix δ δ ℝ)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Every subset scatter matrix is positive semidefinite. -/
theorem posSemidef_classScatter (S : Finset ι) (X : Matrix ι δ ℝ) :
    (classScatter S X).PosSemidef := by
  rw [← transpose_centeredClassMatrix_mul_self, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The within-class scatter matrix is positive semidefinite. -/
theorem posSemidef_withinClassScatter [Fintype κ] (I : κ → Finset ι)
    (X : Matrix ι δ ℝ) : (withinClassScatter I X).PosSemidef :=
  posSemidef_finset_sum Finset.univ _ fun c _ ↦ posSemidef_classScatter (I c) X

/-- The between-class scatter matrix is positive semidefinite. -/
theorem posSemidef_betweenClassScatter [Fintype ι] [Fintype κ] (I : κ → Finset ι)
    (X : Matrix ι δ ℝ) : (betweenClassScatter I X).PosSemidef :=
  posSemidef_finset_sum Finset.univ _ fun c _ ↦
    (posSemidef_vecMulVec_self _).smul (Nat.cast_nonneg (I c).card)

/-- The total scatter matrix is positive semidefinite. -/
theorem posSemidef_totalScatter [Fintype ι] (X : Matrix ι δ ℝ) :
    (totalScatter X).PosSemidef := by
  rw [totalScatter_eq_classScatter_univ]; exact posSemidef_classScatter Finset.univ X

/-- ANOVA scatter decomposition $S_w + S_b = S_t$ across any partition `I : κ → Finset ι`. -/
theorem withinClassScatter_add_betweenClassScatter [Fintype ι] [Fintype κ] {I : κ → Finset ι}
    (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (I c₁) (I c₂)) (hcov : ∀ k : ι, ∃ c : κ, k ∈ I c)
    (X : Matrix ι δ ℝ) : withinClassScatter I X + betweenClassScatter I X = totalScatter X := by
  ext i j
  rw [Matrix.add_apply, withinClassScatter_apply, betweenClassScatter_apply, totalScatter_apply,
    ← Finset.sum_add_distrib,
    ← sum_over_partition hdisj hcov
      (fun k ↦ (X k i - overallMean X i) * (X k j - overallMean X j))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [classScatter_apply]
  have hsum (l : δ) : ∑ k ∈ I c, (X k l - classMean (I c) X l) = 0 := by
    simpa [Finset.sum_apply l (I c) fun k ↦ X k - classMean (I c) X] using
      congrFun (sum_sub_classMean (I c) X) l
  have hsplit : ∀ k ∈ I c,
      (X k i - overallMean X i) * (X k j - overallMean X j) =
        (X k i - classMean (I c) X i) * (X k j - classMean (I c) X j) +
          (X k i - classMean (I c) X i) * (classMean (I c) X j - overallMean X j) +
          (classMean (I c) X i - overallMean X i) * (X k j - classMean (I c) X j) +
          (classMean (I c) X i - overallMean X i) * (classMean (I c) X j - overallMean X j) :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum i, hsum j]
  simp

/-- Weighted centered class centroids sum to zero:
$\sum_{c \in \kappa} |I_c| (\mu_{I_c} - \mu) = 0$. -/
theorem sum_card_smul_classMean_sub_overallMean [Fintype ι] [Fintype κ] {I : κ → Finset ι}
    (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (I c₁) (I c₂)) (hcov : ∀ k : ι, ∃ c : κ, k ∈ I c)
    (X : Matrix ι δ ℝ) :
    ∑ c : κ, ((I c).card : ℝ) • (classMean (I c) X - overallMean X) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Nat.cast_sum,
    sum_card_eq_card hdisj hcov, sum_card_smul_classMean hdisj hcov, card_smul_overallMean,
    sub_self]

/-- Between-class scatter rank bound $\mathrm{rank}(S_b) \le |\kappa| - 1$ on nonempty `ι`. -/
theorem rank_betweenClassScatter_le [Fintype ι] [Nonempty ι] [Fintype κ] [Finite δ]
    {I : κ → Finset ι} (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (I c₁) (I c₂))
    (hcov : ∀ k : ι, ∃ c : κ, k ∈ I c) (X : Matrix ι δ ℝ) :
    (betweenClassScatter I X).rank ≤ Fintype.card κ - 1 := by
  classical
  have : Fintype δ := Fintype.ofFinite δ
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  obtain ⟨c₀, hk₀⟩ := hcov k₀
  have hc₀_ne : ((I c₀).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨k₀, hk₀⟩).ne'
  let d : κ → (δ → ℝ) := fun c ↦ classMean (I c) X - overallMean X
  let S₀ : Finset (δ → ℝ) := (Finset.univ.erase c₀).image d
  let V : Submodule ℝ (δ → ℝ) := Submodule.span ℝ (S₀ : Set (δ → ℝ))
  have hd_ne : ∀ c : κ, c ≠ c₀ → d c ∈ V := fun c hc ↦
    Submodule.subset_span
      (Finset.mem_image_of_mem d (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩))
  have hd_c₀ : d c₀ ∈ V := by
    have hdep := sum_card_smul_classMean_sub_overallMean hdisj hcov X
    change ∑ c : κ, ((I c).card : ℝ) • d c = 0 at hdep
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), add_eq_zero_iff_eq_neg] at hdep
    have hsolve : d c₀ = -(((I c₀).card : ℝ)⁻¹ • ∑ c ∈ Finset.univ.erase c₀,
        ((I c).card : ℝ) • d c) := by
      rw [← smul_neg, ← hdep, smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul]
    rw [hsolve]
    exact V.neg_mem (V.smul_mem _ (V.sum_mem fun c hc ↦
      V.smul_mem _ (hd_ne c (Finset.mem_erase.mp hc).1)))
  have hd_mem : ∀ c : κ, d c ∈ V := fun c ↦ if h : c = c₀ then h ▸ hd_c₀ else hd_ne c h
  have hrange : LinearMap.range (betweenClassScatter I X).mulVecLin ≤ V := by
    rintro _ ⟨v, rfl⟩; change betweenClassScatter I X *ᵥ v ∈ V
    rw [betweenClassScatter, mulVec_finset_sum]
    refine V.sum_mem fun c _ ↦ ?_
    have hvec : (((I c).card : ℝ) • Matrix.vecMulVec (d c) (d c)) *ᵥ v =
        (((I c).card : ℝ) * (d c ⬝ᵥ v)) • d c := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvec]; exact V.smul_mem _ (hd_mem c)
  have hspan_le : Module.finrank ℝ V ≤ S₀.card := by
    simpa using finrank_span_le_card (R := ℝ) (S₀ : Set (δ → ℝ))
  calc (betweenClassScatter I X).rank
      = Module.finrank ℝ (LinearMap.range (betweenClassScatter I X).mulVecLin) :=
        (Matrix.finrank_range_mulVecLin _).symm
    _ ≤ Module.finrank ℝ V := Submodule.finrank_mono hrange
    _ ≤ S₀.card := hspan_le
    _ ≤ (Finset.univ.erase c₀).card := Finset.card_image_le
    _ = Fintype.card κ - 1 := Finset.card_erase_of_mem (Finset.mem_univ c₀)

end PSDAnovaAndRank

/-! ### Fisher–Rayleigh quotient, Fréchet derivative, and generalized eigenvalue optimality -/

section FisherRayleigh

variable {δ δ₁ : Type*} [Fintype δ]

/-- Fisher–Rayleigh discriminant quotient $J(w) = (w^\top S_b w) / (w^\top S_w w)$. -/
noncomputable def fisherRayleighQuotient (S_b S_w : Matrix δ δ ℝ) (w : δ → ℝ) : ℝ :=
  (w ⬝ᵥ (S_b *ᵥ w)) / (w ⬝ᵥ (S_w *ᵥ w))

@[grind =]
theorem fisherRayleighQuotient_apply (S_b S_w : Matrix δ δ ℝ) (w : δ → ℝ) :
    fisherRayleighQuotient S_b S_w w = (w ⬝ᵥ (S_b *ᵥ w)) / (w ⬝ᵥ (S_w *ᵥ w)) := by rfl

/-- Scale invariance $J(a w) = J(w)$ of the Fisher–Rayleigh quotient for `a ≠ 0`. -/
theorem fisherRayleighQuotient_smul (S_b S_w : Matrix δ δ ℝ) {a : ℝ} (ha : a ≠ 0) (w : δ → ℝ) :
    fisherRayleighQuotient S_b S_w (a • w) = fisherRayleighQuotient S_b S_w w := by
  have ha2 : a * a ≠ 0 := mul_ne_zero ha ha
  have hquad (A : Matrix δ δ ℝ) : (a • w) ⬝ᵥ (A *ᵥ (a • w)) = (a * a) * (w ⬝ᵥ (A *ᵥ w)) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [fisherRayleighQuotient, fisherRayleighQuotient, hquad S_b, hquad S_w,
    mul_div_mul_left _ _ ha2]

/-- Congruence equivariance $J_{R^\top S_b R, R^\top S_w R}(w) = J_{S_b, S_w}(R w)$. -/
theorem fisherRayleighQuotient_conjTranspose_mul [Fintype δ₁] (S_b S_w : Matrix δ δ ℝ)
    (R : Matrix δ δ₁ ℝ) (w : δ₁ → ℝ) :
    fisherRayleighQuotient (Rᵀ * S_b * R) (Rᵀ * S_w * R) w =
      fisherRayleighQuotient S_b S_w (R *ᵥ w) := by
  have hquad (A : Matrix δ δ ℝ) : w ⬝ᵥ ((Rᵀ * A * R) *ᵥ w) = (R *ᵥ w) ⬝ᵥ (A *ᵥ (R *ᵥ w)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [fisherRayleighQuotient, hquad]

/-- Continuous linear map candidate for the Fréchet derivative of `fisherRayleighQuotient S_b S_w`
at `w`, sending `v` to $(2 / (w^\top S_w w)) ((S_b w - J(w) S_w w) \cdot v)$. -/
noncomputable def fisherRayleighFDeriv (S_b S_w : Matrix δ δ ℝ) (w : δ → ℝ) : (δ → ℝ) →L[ℝ] ℝ :=
  (2 / (w ⬝ᵥ (S_w *ᵥ w))) • ∑ i : δ,
    (S_b *ᵥ w - fisherRayleighQuotient S_b S_w w • (S_w *ᵥ w)) i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : δ ↦ ℝ) i

@[grind =]
theorem fisherRayleighFDeriv_apply (S_b S_w : Matrix δ δ ℝ) (w v : δ → ℝ) :
    fisherRayleighFDeriv S_b S_w w v =
      (2 / (w ⬝ᵥ (S_w *ᵥ w))) *
        ((S_b *ᵥ w - fisherRayleighQuotient S_b S_w w • (S_w *ᵥ w)) ⬝ᵥ v) := by
  simp [fisherRayleighFDeriv, dotProduct]

private lemma hasFDerivAt_quadForm {A : Matrix δ δ ℝ} (hA : A.IsSymm) (w : δ → ℝ) :
    HasFDerivAt (fun x : δ → ℝ ↦ x ⬝ᵥ (A *ᵥ x))
      ((2 : ℝ) • ∑ i : δ, (A *ᵥ w) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : δ ↦ ℝ) i) w := by
  let pr : δ → ((δ → ℝ) →L[ℝ] ℝ) := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : δ ↦ ℝ) i
  have hfun : (fun x : δ → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) =
      fun x : δ → ℝ ↦ ∑ i : δ, ∑ j : δ, A i j • (x i • x j) := by
    ext x; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  have hi (i : δ) : HasFDerivAt (fun x : δ → ℝ ↦ x i) (pr i) w :=
    ContinuousLinearMap.hasFDerivAt (pr i)
  have hraw := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((hi i).fun_smul (hi j)).const_smul (A i j)
  refine hraw.congr_fderiv ?_
  ext v
  simp only [pr, sum_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp_rw [mul_comm (v _) (w _), mul_add, Finset.sum_add_distrib]
  have h2 : (∑ i : δ, ∑ j : δ, A i j * (w i * v j)) =
      ∑ j : δ, (∑ i : δ, A j i * w i) * v j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply i j]; ring
  have h3 : (∑ i : δ, ∑ j : δ, A i j * (w j * v i)) =
      ∑ i : δ, (∑ j : δ, A i j * w j) * v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2, h3]; simp only [Matrix.mulVec, dotProduct]; ring

/-- Fréchet differentiability of `fisherRayleighQuotient` for symmetric `S_b, S_w` when
`w ⬝ᵥ (S_w *ᵥ w) ≠ 0`. -/
theorem hasFDerivAt_fisherRayleighQuotient {S_b S_w : Matrix δ δ ℝ} (hSb : S_b.IsSymm)
    (hSw : S_w.IsSymm) {w : δ → ℝ} (hw : w ⬝ᵥ (S_w *ᵥ w) ≠ 0) :
    HasFDerivAt (fisherRayleighQuotient S_b S_w) (fisherRayleighFDeriv S_b S_w w) w := by
  have hb := hasFDerivAt_quadForm hSb w
  have hwf := hasFDerivAt_quadForm hSw w
  have hquot := hb.mul ((hasDerivAt_inv hw).comp_hasFDerivAt w hwf)
  have hfun : fisherRayleighQuotient S_b S_w =
      fun x : δ → ℝ ↦ (x ⬝ᵥ (S_b *ᵥ x)) * (x ⬝ᵥ (S_w *ᵥ x))⁻¹ := by
    ext x; exact div_eq_mul_inv _ _
  rw [hfun]; refine hquot.congr_fderiv ?_; ext v
  simp only [fisherRayleighFDeriv_apply, fisherRayleighQuotient, add_apply, smul_apply,
    sum_apply, ContinuousLinearMap.proj_apply, Function.comp_apply, smul_eq_mul,
    sub_dotProduct, smul_dotProduct]
  have hw' : ∑ x : δ, w x * (S_w *ᵥ w) x ≠ 0 := hw
  simp only [dotProduct]; field_simp [hw']; ring

/-- Stationarity equivalence: for symmetric `S_b, S_w` and `w ⬝ᵥ (S_w *ᵥ w) ≠ 0`, the Fréchet
derivative of `fisherRayleighQuotient` vanishes at `w` iff $S_b w = J(w) S_w w$. -/
theorem fderiv_fisherRayleighQuotient_eq_zero_iff {S_b S_w : Matrix δ δ ℝ} (hSb : S_b.IsSymm)
    (hSw : S_w.IsSymm) {w : δ → ℝ} (hw : w ⬝ᵥ (S_w *ᵥ w) ≠ 0) :
    fderiv ℝ (fisherRayleighQuotient S_b S_w) w = 0 ↔
      S_b *ᵥ w = fisherRayleighQuotient S_b S_w w • (S_w *ᵥ w) := by
  rw [(hasFDerivAt_fisherRayleighQuotient hSb hSw hw).fderiv]
  constructor
  · intro h0
    let u : δ → ℝ := S_b *ᵥ w - fisherRayleighQuotient S_b S_w w • (S_w *ᵥ w)
    have hu : (2 / (w ⬝ᵥ (S_w *ᵥ w))) * (u ⬝ᵥ u) = 0 := by
      simpa [fisherRayleighFDeriv_apply, u] using DFunLike.congr_fun h0 u
    have hcoeff : (2 : ℝ) / (w ⬝ᵥ (S_w *ᵥ w)) ≠ 0 := div_ne_zero two_ne_zero hw
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hcoeff))
  · intro heig; ext v
    rw [fisherRayleighFDeriv_apply, zero_apply, sub_eq_zero.mpr heig, zero_dotProduct, mul_zero]

/-- Upper bound $J(v) \le \mu$ from uniform quadratic dominance $x^\top S_b x \le \mu x^\top S_w x$
whenever $v^\top S_w v > 0$. -/
theorem fisherRayleighQuotient_le_of_quadForm_le {S_b S_w : Matrix δ δ ℝ} {μ : ℝ}
    (hle : ∀ x : δ → ℝ, x ⬝ᵥ (S_b *ᵥ x) ≤ μ * (x ⬝ᵥ (S_w *ᵥ x))) {v : δ → ℝ}
    (hv : 0 < v ⬝ᵥ (S_w *ᵥ v)) : fisherRayleighQuotient S_b S_w v ≤ μ := by
  rw [fisherRayleighQuotient, div_le_iff₀ hv]; exact hle v

/-- Any generalized eigenvector `w` satisfying $S_b w = \mu S_w w$ with $w^\top S_w w \neq 0$
attains Fisher–Rayleigh quotient $J(w) = \mu$. -/
theorem fisherRayleighQuotient_eq_of_genEigenvec {S_b S_w : Matrix δ δ ℝ} {μ : ℝ} {w : δ → ℝ}
    (hw : w ⬝ᵥ (S_w *ᵥ w) ≠ 0) (heig : S_b *ᵥ w = μ • (S_w *ᵥ w)) :
    fisherRayleighQuotient S_b S_w w = μ := by
  rw [fisherRayleighQuotient, heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hw]

/-- Nonnegativity of `fisherRayleighQuotient S_b S_w w` when `S_b` and `S_w` are positive
semidefinite. -/
theorem fisherRayleighQuotient_nonneg {S_b S_w : Matrix δ δ ℝ} (hSb : S_b.PosSemidef)
    (hSw : S_w.PosSemidef) (w : δ → ℝ) : 0 ≤ fisherRayleighQuotient S_b S_w w := by
  rw [fisherRayleighQuotient]
  exact div_nonneg (by simpa using hSb.dotProduct_mulVec_nonneg w)
    (by simpa using hSw.dotProduct_mulVec_nonneg w)

end FisherRayleigh

/-! ### Non-degenerate three-class witness in $\mathbb{R}^2$ -/

section Witness

private def threeClassMatrix : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of ![![-4, -1], ![-2, -1], ![0, 1], ![0, 3], ![3, -2], ![3, 0]]

private def threeClassLabel : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

private lemma classFiber_threeClass :
    classFiber threeClassLabel 0 = ({0, 1} : Finset (Fin 6)) ∧
      classFiber threeClassLabel 1 = ({2, 3} : Finset (Fin 6)) ∧
      classFiber threeClassLabel 2 = ({4, 5} : Finset (Fin 6)) := by decide

private lemma classMean_threeClass :
    classMean (classFiber threeClassLabel 0) threeClassMatrix = ![-3, -1] ∧
      classMean (classFiber threeClassLabel 1) threeClassMatrix = ![0, 2] ∧
      classMean (classFiber threeClassLabel 2) threeClassMatrix = ![3, -1] ∧
      overallMean threeClassMatrix = ![0, 0] := by
  rcases classFiber_threeClass with ⟨h0, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;>
    norm_num [classMean_apply, overallMean_apply, Fin.sum_univ_six, h0, h1, h2, threeClassMatrix]

private lemma scatters_threeClass_eq :
    withinClassScatter (classFiber threeClassLabel) threeClassMatrix = Matrix.diagonal ![2, 4] ∧
      betweenClassScatter (classFiber threeClassLabel) threeClassMatrix =
        Matrix.diagonal ![36, 12] := by
  rcases classFiber_threeClass with ⟨hf0, hf1, hf2⟩
  rcases classMean_threeClass with ⟨hm0, hm1, hm2, hmo⟩
  constructor <;> ext i j
  · rw [withinClassScatter_apply, Fin.sum_univ_three, classScatter_apply, classScatter_apply,
      classScatter_apply, hm0, hm1, hm2, hf0, hf1, hf2]
    fin_cases i <;> fin_cases j <;> norm_num [threeClassMatrix]
  · rw [betweenClassScatter_apply, Fin.sum_univ_three, hm0, hm1, hm2, hmo, hf0, hf1, hf2]
    fin_cases i <;> fin_cases j <;> norm_num

private theorem threeClass_lda_witness :
    let I := classFiber threeClassLabel
    let S_w := withinClassScatter I threeClassMatrix
    let S_b := betweenClassScatter I threeClassMatrix
    let w : Fin 2 → ℝ := ![1, 0]
    S_w.PosDef ∧ S_b ≠ 0 ∧ S_b.rank = 2 ∧ S_b.rank ≤ Fintype.card (Fin 3) - 1 ∧
      S_b *ᵥ w = (18 : ℝ) • (S_w *ᵥ w) ∧ fisherRayleighQuotient S_b S_w w = 18 ∧
      fderiv ℝ (fisherRayleighQuotient S_b S_w) w = 0 ∧
      ∀ v : Fin 2 → ℝ, v ≠ 0 → fisherRayleighQuotient S_b S_w v ≤ 18 := by
  dsimp only
  set I := classFiber threeClassLabel
  set S_w := withinClassScatter I threeClassMatrix
  set S_b := betweenClassScatter I threeClassMatrix
  set w : Fin 2 → ℝ := ![1, 0]
  have hSw_eq : S_w = Matrix.diagonal ![2, 4] := scatters_threeClass_eq.1
  have hSb_eq : S_b = Matrix.diagonal ![36, 12] := scatters_threeClass_eq.2
  have hSw_pd : S_w.PosDef := by
    rw [hSw_eq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hSb_ne : S_b ≠ 0 := by
    intro h0; have h00 : S_b 0 0 = 0 := by simp [h0]
    rw [hSb_eq] at h00; norm_num at h00
  have hSb_rank : S_b.rank = 2 := by
    have hsurj : Function.Surjective S_b.mulVecLin := fun y ↦
      ⟨![y 0 / 36, y 1 / 12], by
        ext i; fin_cases i <;> simp [hSb_eq, Matrix.mulVec_diagonal] <;> ring⟩
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_pi, Fintype.card_fin]
  have hSb_le : S_b.rank ≤ Fintype.card (Fin 3) - 1 :=
    rank_betweenClassScatter_le (pairwise_disjoint_classFiber threeClassLabel)
      (exists_mem_classFiber threeClassLabel) threeClassMatrix
  have heig : S_b *ᵥ w = (18 : ℝ) • (S_w *ᵥ w) := by
    ext i; fin_cases i <;> norm_num [hSb_eq, hSw_eq, w, Matrix.mulVec_diagonal]
  have hw_pos : 0 < w ⬝ᵥ (S_w *ᵥ w) := by
    simp [hSw_eq, w, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hJ_w : fisherRayleighQuotient S_b S_w w = 18 :=
    fisherRayleighQuotient_eq_of_genEigenvec hw_pos.ne' heig
  have hfderiv : fderiv ℝ (fisherRayleighQuotient S_b S_w) w = 0 := by
    rw [fderiv_fisherRayleighQuotient_eq_zero_iff
      (isSymm_betweenClassScatter I threeClassMatrix)
      (isSymm_withinClassScatter I threeClassMatrix) hw_pos.ne', hJ_w]
    exact heig
  have hopt : ∀ v : Fin 2 → ℝ, v ≠ 0 → fisherRayleighQuotient S_b S_w v ≤ 18 := by
    have hquad (x : Fin 2 → ℝ) : x ⬝ᵥ (S_b *ᵥ x) ≤ 18 * (x ⬝ᵥ (S_w *ᵥ x)) := by
      simp [hSb_eq, hSw_eq, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
      nlinarith [sq_nonneg (x 1)]
    intro v hv
    have hv_pos : 0 < v ⬝ᵥ (S_w *ᵥ v) := by
      have hnz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h]
      simp only [hSw_eq, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hnz with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
    exact fisherRayleighQuotient_le_of_quadForm_le hquad hv_pos
  exact ⟨hSw_pd, hSb_ne, hSb_rank, hSb_le, heig, hJ_w, hfderiv, hopt⟩

end Witness

end PaperLib.Statistics
