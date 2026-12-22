module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HouseholderComplement
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.OrthogonalConditioning
public import PaperLib.Probability.RandomMatrix.WishartSchurComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Adaptive Orthonormal Query Decomposition of Real Wishart Matrices

Adaptive Wishart query decomposition (`W = G * Gᵀ` with `G ~ stdGaussianMatrix n n`) for
adaptively chosen orthonormal queries `q₀, …, q_{m-1} ∈ ℝⁿ` (`m ≤ n`), establishing the exact
rank-`m` Schur-complement update `wishartQueryDelta` plus an independent residual Wishart block
`V * (Ĝ * Ĝᵀ) * Vᵀ` on the Householder orthogonal complement frame `V = wishartComplementFrame`:

1. **Adaptive orthonormal query scheme**: `adaptiveOrthonormalQueryHist`,
   `adaptiveOrthonormalQ`, and `adaptiveOrthonormalR` recursively produce the `n × m` query and
   response matrices `Q(A)` and `R(A) = A * Q(A)`.
2. **Canonical complement frame and Schur-complement delta**: `wishartComplementFrame` wraps
   `Matrix.householderComplement`, and `wishartQueryDelta Q R = R * (Qᵀ * R)⁻¹ * Rᵀ` depends
   measurably on `(Q, R)` alone.
3. **Deterministic, general-law, and randomized decomposition theorems**:
   `wishart_adaptive_query_decomp`, `wishart_adaptive_query_decomp_of_hasLaw`, and
   `wishart_adaptive_query_decomp_randomized`, together with a concrete `n = 2, m = 1` witness
   (`exists_wishart_adaptive_query_decomp_fin_two_witness`) and a zero-query boundary
   counterexample (`exists_wishart_adaptive_query_counterexample_zero_query`).

## Main declarations

* `ProbabilityTheory.adaptiveOrthonormalQueryHist`, `ProbabilityTheory.adaptiveOrthonormalQ`,
  `ProbabilityTheory.adaptiveOrthonormalR`, `ProbabilityTheory.wishartComplementFrame`,
  `ProbabilityTheory.wishartQueryDelta`, `ProbabilityTheory.wishartAdaptiveResidual`.
* `ProbabilityTheory.wishart_adaptive_query_decomp`,
  `ProbabilityTheory.wishart_adaptive_query_decomp_of_hasLaw`,
  `ProbabilityTheory.wishart_adaptive_query_decomp_randomized`.
* `ProbabilityTheory.exists_wishart_adaptive_query_decomp_fin_two_witness`,
  `ProbabilityTheory.exists_wishart_adaptive_query_counterexample_zero_query`.

## References

* Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, et al., *Query
  Efficient Structured Matrix Learning*, arXiv:2507.19290 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal

namespace ProbabilityTheory

section AdaptiveWishartScheme

private lemma measurable_transpose {m n R : Type*} [MeasurableSpace R] :
    Measurable (Matrix.transpose : Matrix m n R → Matrix n m R) := by
  rw [Matrix.measurable_iff]; intro i j; exact Matrix.measurable_apply

private lemma measurable_mulVec {α : Type*} [MeasurableSpace α] {a b : ℕ}
    {f : α → Matrix (Fin a) (Fin b) ℝ} {g : α → Fin b → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x *ᵥ g x) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦
    ((Matrix.measurable_iff.mp hf) i j).mul ((measurable_pi_apply j).comp hg)

private lemma measurable_replicateCol {α : Type*} [MeasurableSpace α] {r : ℕ}
    {v : α → Fin r → ℝ} (hv : Measurable v) :
    Measurable (fun x ↦ Matrix.replicateCol (Fin 1) (v x)) := by
  rw [Matrix.measurable_iff]; intro i _; exact (measurable_pi_apply i).comp hv

private lemma measurable_colsToMatrix {α : Type*} [MeasurableSpace α] {n k : ℕ}
    {f : α → Fin k → Fin n → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ Matrix.of fun (i : Fin n) (j : Fin k) ↦ f x j i) := by
  rw [Matrix.measurable_iff]; intro i j
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hf)

/-- Recursive history `(qs, rs)` of `k ≤ m` adaptive orthonormal queries `q₀, …, q_{k-1} ∈ ℝⁿ`
and linear responses `r_j = A *ᵥ q_j` produced by `qStep`. -/
def adaptiveOrthonormalQueryHist {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ) :
    (k : ℕ) → k ≤ m → Matrix (Fin n) (Fin n) ℝ → (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ)
  | 0, _, _ => (Fin.elim0, Fin.elim0)
  | k + 1, hk, A =>
    let prev := adaptiveOrthonormalQueryHist qStep k (Nat.le_of_succ_le hk) A
    let qk := qStep ⟨k, hk⟩ prev.1 prev.2
    (@Fin.snoc k (fun _ ↦ Fin n → ℝ) prev.1 qk,
      @Fin.snoc k (fun _ ↦ Fin n → ℝ) prev.2 (A *ᵥ qk))

/-- Base-case unfolding of `adaptiveOrthonormalQueryHist` at `k = 0`. -/
theorem adaptiveOrthonormalQueryHist_zero {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (h0 : 0 ≤ m) (A : Matrix (Fin n) (Fin n) ℝ) :
    adaptiveOrthonormalQueryHist qStep 0 h0 A = (Fin.elim0, Fin.elim0) := by rfl

/-- Recursive step unfolding of `adaptiveOrthonormalQueryHist` at `k + 1 ≤ m`. -/
theorem adaptiveOrthonormalQueryHist_succ {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    {k : ℕ} (hk : k + 1 ≤ m) (A : Matrix (Fin n) (Fin n) ℝ) :
    let prev := adaptiveOrthonormalQueryHist qStep k (Nat.le_of_succ_le hk) A
    let qk := qStep ⟨k, hk⟩ prev.1 prev.2
    adaptiveOrthonormalQueryHist qStep (k + 1) hk A =
      (@Fin.snoc k (fun _ ↦ Fin n → ℝ) prev.1 qk,
        @Fin.snoc k (fun _ ↦ Fin n → ℝ) prev.2 (A *ᵥ qk)) := by rfl

/-- Every response vector in `adaptiveOrthonormalQueryHist` equals `A *ᵥ q_j`. -/
theorem adaptiveOrthonormalQueryHist_snd_eq_mulVec {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ) :
    ∀ {k : ℕ} (hk : k ≤ m) (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin k),
      (adaptiveOrthonormalQueryHist qStep k hk A).2 j =
        A *ᵥ (adaptiveOrthonormalQueryHist qStep k hk A).1 j
  | 0, _, _, j => Fin.elim0 j
  | k + 1, hk, A, j => by
    cases j using Fin.lastCases with
    | last => simp [adaptiveOrthonormalQueryHist_succ]
    | cast j' =>
      simpa [adaptiveOrthonormalQueryHist_succ] using
        adaptiveOrthonormalQueryHist_snd_eq_mulVec qStep (Nat.le_of_succ_le hk) A j'

/-- If `qStep` preserves unit norm and orthogonality to prior queries, then every prefix of
`adaptiveOrthonormalQueryHist` consists of orthonormal vectors in `ℝⁿ`. -/
theorem isOrthonormal_adaptiveOrthonormalQueryHist {m n : ℕ}
    {qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_orth : ∀ (k : Fin m) (qs rs : Fin k → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep k qs rs ⬝ᵥ qStep k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep k qs rs = 0) :
    ∀ {k : ℕ} (hk : k ≤ m) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ j : Fin k, (adaptiveOrthonormalQueryHist qStep k hk A).1 j ⬝ᵥ
        (adaptiveOrthonormalQueryHist qStep k hk A).1 j = 1) ∧
      (∀ i j : Fin k, i ≠ j → (adaptiveOrthonormalQueryHist qStep k hk A).1 i ⬝ᵥ
        (adaptiveOrthonormalQueryHist qStep k hk A).1 j = 0)
  | 0, _, _ => ⟨fun j ↦ Fin.elim0 j, fun i _ _ ↦ Fin.elim0 i⟩
  | k + 1, hk, A => by
    obtain ⟨ih1, ih0⟩ :=
      isOrthonormal_adaptiveOrthonormalQueryHist hq_orth (Nat.le_of_succ_le hk) A
    obtain ⟨hq1, hq0⟩ := hq_orth ⟨k, hk⟩ _ _ ih1 ih0
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · cases j using Fin.lastCases with
      | last => simpa [adaptiveOrthonormalQueryHist_succ] using hq1
      | cast j' => simpa [adaptiveOrthonormalQueryHist_succ] using ih1 j'
    · cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j' =>
          have h0 := hq0 j'
          rw [dotProduct_comm] at h0
          simpa [adaptiveOrthonormalQueryHist_succ] using h0
      | cast i' =>
        cases j using Fin.lastCases with
        | last => simpa [adaptiveOrthonormalQueryHist_succ] using hq0 i'
        | cast j' =>
          have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
          simpa [adaptiveOrthonormalQueryHist_succ] using ih0 i' j' hne

private lemma measurable_adaptiveOrthonormalQueryHist_param {α : Type*} [MeasurableSpace α]
    {m n : ℕ}
    {qStep : α → (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : α × (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦
        qStep p.1 k p.2.1 p.2.2)) :
    ∀ {k : ℕ} (hk : k ≤ m),
      Measurable (fun p : α × Matrix (Fin n) (Fin n) ℝ ↦
        adaptiveOrthonormalQueryHist (qStep p.1) k hk p.2)
  | 0, _ => measurable_const
  | k + 1, hk => by
    have ih := measurable_adaptiveOrthonormalQueryHist_param hq_meas (Nat.le_of_succ_le hk)
    have hqk : Measurable (fun p : α × Matrix (Fin n) (Fin n) ℝ ↦
        qStep p.1 ⟨k, hk⟩
          (adaptiveOrthonormalQueryHist (qStep p.1) k (Nat.le_of_succ_le hk) p.2).1
          (adaptiveOrthonormalQueryHist (qStep p.1) k (Nat.le_of_succ_le hk) p.2).2) :=
      (hq_meas ⟨k, hk⟩).comp (measurable_fst.prodMk ih)
    have hrk : Measurable (fun p : α × Matrix (Fin n) (Fin n) ℝ ↦
        p.2 *ᵥ qStep p.1 ⟨k, hk⟩
          (adaptiveOrthonormalQueryHist (qStep p.1) k (Nat.le_of_succ_le hk) p.2).1
          (adaptiveOrthonormalQueryHist (qStep p.1) k (Nat.le_of_succ_le hk) p.2).2) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).mul
          ((measurable_pi_apply j).comp hqk)
    refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_) (measurable_pi_iff.mpr fun j ↦ ?_)
    · cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact hqk
      | cast j' =>
        simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j').comp (measurable_fst.comp ih)
    · cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact hrk
      | cast j' =>
        simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j').comp (measurable_snd.comp ih)

/-- The `n × m` matrix `Q(A)` whose columns are the `m` adaptive orthonormal queries produced by
`qStep`. -/
def adaptiveOrthonormalQ {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (adaptiveOrthonormalQueryHist qStep m (le_refl m) A).1 j i

/-- The `n × m` response matrix `R(A) = A * Q(A)` of the adaptive query scheme. -/
def adaptiveOrthonormalR {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (adaptiveOrthonormalQueryHist qStep m (le_refl m) A).2 j i

/-- Definitional unfolding of `adaptiveOrthonormalQ`. -/
theorem adaptiveOrthonormalQ_def {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    adaptiveOrthonormalQ qStep A =
      Matrix.of fun i j ↦ (adaptiveOrthonormalQueryHist qStep m (le_refl m) A).1 j i := by rfl

/-- Definitional unfolding of `adaptiveOrthonormalR`. -/
theorem adaptiveOrthonormalR_def {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    adaptiveOrthonormalR qStep A =
      Matrix.of fun i j ↦ (adaptiveOrthonormalQueryHist qStep m (le_refl m) A).2 j i := by rfl

@[simp, grind =]
theorem adaptiveOrthonormalQ_apply {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin m) :
    adaptiveOrthonormalQ qStep A i j =
      (adaptiveOrthonormalQueryHist qStep m (le_refl m) A).1 j i := by rfl

@[simp, grind =]
theorem adaptiveOrthonormalR_apply {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin m) :
    adaptiveOrthonormalR qStep A i j =
      (adaptiveOrthonormalQueryHist qStep m (le_refl m) A).2 j i := by rfl

/-- When `qStep` is orthonormal-preserving, `adaptiveOrthonormalQ qStep A` has unitary columns for
every `A`. -/
theorem isUnitaryCols_adaptiveOrthonormalQ {m n : ℕ}
    {qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_orth : ∀ (k : Fin m) (qs rs : Fin k → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep k qs rs ⬝ᵥ qStep k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep k qs rs = 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (adaptiveOrthonormalQ qStep A).IsUnitaryCols := by
  obtain ⟨h1, h0⟩ := isOrthonormal_adaptiveOrthonormalQueryHist hq_orth (le_refl m) A
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  by_cases hij : i = j
  · subst hij; simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using h1 i
  · simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, hij] using h0 i j hij

/-- The response matrix satisfies `adaptiveOrthonormalR qStep A = A * adaptiveOrthonormalQ qStep
A`. -/
theorem adaptiveOrthonormalR_eq_mul {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    adaptiveOrthonormalR qStep A = A * adaptiveOrthonormalQ qStep A := by
  ext i j
  rw [adaptiveOrthonormalR_apply, adaptiveOrthonormalQueryHist_snd_eq_mulVec, Matrix.mulVec,
    dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Measurability of `A ↦ adaptiveOrthonormalQ qStep A`. -/
theorem measurable_adaptiveOrthonormalQ {m n : ℕ}
    {qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦ qStep k p.1 p.2)) :
    Measurable (adaptiveOrthonormalQ qStep) := by
  have hpar := measurable_adaptiveOrthonormalQueryHist_param (α := Unit) (n := n)
    (qStep := fun _ ↦ qStep) (fun k ↦ (hq_meas k).comp measurable_snd) (le_refl m)
  rw [Matrix.measurable_iff]; intro i j
  exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp
    (measurable_fst.comp hpar))).comp ((measurable_const (a := ())).prodMk measurable_id)

/-- Measurability of `A ↦ adaptiveOrthonormalR qStep A`. -/
theorem measurable_adaptiveOrthonormalR {m n : ℕ}
    {qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦ qStep k p.1 p.2)) :
    Measurable (adaptiveOrthonormalR qStep) := by
  have hpar := measurable_adaptiveOrthonormalQueryHist_param (α := Unit) (n := n)
    (qStep := fun _ ↦ qStep) (fun k ↦ (hq_meas k).comp measurable_snd) (le_refl m)
  rw [Matrix.measurable_iff]; intro i j
  exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp
    (measurable_snd.comp hpar))).comp ((measurable_const (a := ())).prodMk measurable_id)

/-- Canonical orthogonal complement frame `V(Q) = Matrix.householderComplement hmn Q` of the
query matrix `Q : Matrix (Fin n) (Fin m) ℝ` (`m ≤ n`). -/
def wishartComplementFrame {m n : ℕ} (hmn : m ≤ n) (Q : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (n - m)) ℝ :=
  Matrix.householderComplement hmn Q

/-- Definitional unfolding of `wishartComplementFrame`. -/
theorem wishartComplementFrame_def {m n : ℕ} (hmn : m ≤ n) (Q : Matrix (Fin n) (Fin m) ℝ) :
    wishartComplementFrame hmn Q = Matrix.householderComplement hmn Q := by rfl

@[simp, grind =]
theorem wishartComplementFrame_apply {m n : ℕ} (hmn : m ≤ n) (Q : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin (n - m)) :
    wishartComplementFrame hmn Q i j = Matrix.householderComplement hmn Q i j := by rfl

/-- `wishartComplementFrame hmn Q` always has unitary columns. -/
theorem isUnitaryCols_wishartComplementFrame {m n : ℕ} (hmn : m ≤ n)
    (Q : Matrix (Fin n) (Fin m) ℝ) :
    (wishartComplementFrame hmn Q).IsUnitaryCols :=
  Matrix.isUnitaryCols_householderComplement hmn Q

/-- `wishartComplementFrame hmn Q` is always orthogonal to the columns of `Q`. -/
@[simp, grind =]
theorem transpose_mul_wishartComplementFrame {m n : ℕ} (hmn : m ≤ n)
    (Q : Matrix (Fin n) (Fin m) ℝ) :
    Qᵀ * wishartComplementFrame hmn Q = 0 := by
  rw [wishartComplementFrame_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_mul_householderComplement hmn Q

/-- When `Q` has unitary columns, `V * Vᵀ = 1 - Q * Qᵀ` for `V = wishartComplementFrame hmn Q`.
-/
theorem wishartComplementFrame_mul_transpose_eq_one_sub {m n : ℕ} (hmn : m ≤ n)
    {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Q.IsUnitaryCols) :
    wishartComplementFrame hmn Q * (wishartComplementFrame hmn Q)ᵀ = 1 - Q * Qᵀ := by
  rw [wishartComplementFrame_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.householderComplement_mul_conjTranspose_eq_one_sub hmn hQ

/-- Borel measurability of `Q ↦ wishartComplementFrame hmn Q`. -/
@[fun_prop]
theorem measurable_wishartComplementFrame {m n : ℕ} (hmn : m ≤ n) :
    Measurable (wishartComplementFrame (n := n) hmn) :=
  Matrix.measurable_householderComplement hmn

/-- Canonical rank-`m` Schur-complement query matrix `Δ(Q, R) = R * (Qᵀ * R)⁻¹ * Rᵀ`. -/
def wishartQueryDelta {m n : ℕ} (Q R : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  R * (Qᵀ * R)⁻¹ * Rᵀ

/-- Definitional unfolding of `wishartQueryDelta`. -/
theorem wishartQueryDelta_def {m n : ℕ} (Q R : Matrix (Fin n) (Fin m) ℝ) :
    wishartQueryDelta Q R = R * (Qᵀ * R)⁻¹ * Rᵀ := by rfl

/-- When `m = 0`, `wishartQueryDelta Q R = 0`. -/
@[simp]
theorem wishartQueryDelta_zero_cols {n : ℕ} (Q R : Matrix (Fin n) (Fin 0) ℝ) :
    wishartQueryDelta Q R = 0 := by
  ext i j; simp [wishartQueryDelta, Matrix.mul_apply]

/-- Joint Borel measurability of `(Q, R) ↦ wishartQueryDelta Q R`. -/
@[fun_prop]
theorem measurable_wishartQueryDelta {m n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      wishartQueryDelta p.1 p.2) := by
  have hQR := TauCeti.measurable_matrix_inv.comp (TauCeti.measurable_matrix_mul.comp
    (((measurable_transpose (m := Fin n) (n := Fin m) (R := ℝ)).comp measurable_fst).prodMk
      measurable_snd))
  exact TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_mul.comp (measurable_snd.prodMk hQR)).prodMk
      (measurable_transpose.comp measurable_snd))

private def safeUnitVec {r : ℕ} (hr : 1 ≤ r) (v : Fin r → ℝ) : Fin r → ℝ :=
  if v = 0 then Pi.single ⟨0, hr⟩ 1 else (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

private lemma safeUnitVec_dotProduct_self {r : ℕ} (hr : 1 ≤ r) (v : Fin r → ℝ) :
    safeUnitVec hr v ⬝ᵥ safeUnitVec hr v = 1 := by
  by_cases hv : v = 0
  · simp [safeUnitVec, hv]
  · have hpos : 0 < v ⬝ᵥ v := by
      have hne : ∃ i : Fin r, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
      obtain ⟨i₀, hi₀⟩ := hne
      simpa [dotProduct, sq] using Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    simp only [safeUnitVec, hv, ↓reduceIte, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma measurable_safeUnitVec {r : ℕ} (hr : 1 ≤ r) : Measurable (safeUnitVec hr) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hdot : Measurable (fun v : Fin r → ℝ ↦ v ⬝ᵥ v) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul (measurable_pi_apply i)
  exact measurable_pi_iff.mpr fun i ↦
    ((continuous_sqrt.measurable.comp hdot).inv).mul (measurable_pi_apply i)

private lemma orthComplement_align_orth {n k : ℕ} (hk1 : k + 1 ≤ n)
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Q.IsUnitaryCols) {q : Fin n → ℝ}
    (hq1 : q ⬝ᵥ q = 1) (hq0 : ∀ j : Fin k, (fun i ↦ Q i j) ⬝ᵥ q = 0) :
    let r := n - k
    let hr1 : 1 ≤ r := by omega
    let Vk := wishartComplementFrame (by omega : k ≤ n) Q
    let u := Vkᵀ *ᵥ q
    let V'u := Matrix.householderComplement hr1 (Matrix.replicateCol (Fin 1) u)
    let Vk1 := wishartComplementFrame hk1 (Q.snocCol q)
    let O := Vk1ᵀ * (Vk * V'u)
    u ⬝ᵥ u = 1 ∧ Vk *ᵥ u = q ∧ (Matrix.replicateCol (Fin 1) u)ᵀ * V'u = 0 ∧
      Oᵀ * O = 1 ∧ Vk1 * O = Vk * V'u := by
  intro r hr1 Vk u V'u Vk1 O
  have hVk_orth : Vkᵀ * Vk = 1 := by
    have h := isUnitaryCols_wishartComplementFrame (by omega : k ≤ n) Q
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hVk_proj : Vk * Vkᵀ = 1 - Q * Qᵀ :=
    wishartComplementFrame_mul_transpose_eq_one_sub (by omega : k ≤ n) hQ
  have hQtq : Qᵀ *ᵥ q = 0 := by ext j; simpa [Matrix.mulVec, dotProduct] using hq0 j
  have hVku : Vk *ᵥ u = q := by
    have hQQq : (Q * Qᵀ) *ᵥ q = 0 := by rw [← Matrix.mulVec_mulVec, hQtq, Matrix.mulVec_zero]
    calc Vk *ᵥ u = (Vk * Vkᵀ) *ᵥ q := by simp [u, Matrix.mulVec_mulVec]
      _ = (1 - Q * Qᵀ) *ᵥ q := by rw [hVk_proj]
      _ = q := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hQQq, sub_zero]
  have hu1 : u ⬝ᵥ u = 1 := by
    calc u ⬝ᵥ u = (q ᵥ* Vk) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
      _ = q ⬝ᵥ (Vk *ᵥ u) := by rw [← Matrix.dotProduct_mulVec]
      _ = 1 := by rw [hVku, hq1]
  have hrep_u : (Matrix.replicateCol (Fin 1) u)ᵀ * V'u = 0 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_householderComplement hr1 (Matrix.replicateCol (Fin 1) u)
  have hQ' : (Q.snocCol q).IsUnitaryCols := Matrix.isUnitaryCols_snocCol hQ hq1 hq0
  have hVV_t : (Vk * V'u)ᵀ * (Vk * V'u) = 1 := by
    have hV'u_t := Matrix.isUnitaryCols_householderComplement hr1 (Matrix.replicateCol (Fin 1) u)
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at hV'u_t
    calc (Vk * V'u)ᵀ * (Vk * V'u) = V'uᵀ * (Vkᵀ * Vk) * V'u := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVk_orth, Matrix.mul_one, hV'u_t]
  have hVV_cols : (Vk * V'u).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hVV_t
  have hQ'VV : (Q.snocCol q)ᵀ * (Vk * V'u) = 0 := by
    rw [← Matrix.mul_assoc]; ext i j
    cases i using Fin.lastCases with
    | last =>
      have h0 := congrFun (congrFun hrep_u 0) j
      have hrow : ∀ y, ((Q.snocCol q)ᵀ * Vk) (Fin.last k) y = u y := fun y ↦ by
        simp [Matrix.mul_apply, u, Matrix.mulVec, dotProduct, mul_comm]
      simpa [Matrix.mul_apply, hrow] using h0
    | cast i' =>
      have h0 :=
        congrFun (congrFun (transpose_mul_wishartComplementFrame (by omega : k ≤ n) Q) i')
      have hrow : ∀ y, ((Q.snocCol q)ᵀ * Vk) i'.castSucc y = 0 := fun y ↦ by
        have h0y : (Qᵀ * Vk) i' y = 0 := h0 y
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.snocCol_apply_castSucc] using
          h0y
      simp [Matrix.mul_apply, hrow]
  have hproj_eq : (Vk * V'u) * (Vk * V'u)ᵀ = Vk1 * Vk1ᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.complement_mul_conjTranspose_unique hk1 hQ' hVV_cols
        (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ'VV)
        (isUnitaryCols_wishartComplementFrame hk1 (Q.snocCol q))
        (by simp [Matrix.conjTranspose_eq_transpose_of_trivial])
  have hOtO : Oᵀ * O = 1 := by
    calc Oᵀ * O = (Vk * V'u)ᵀ * (Vk1 * Vk1ᵀ) * (Vk * V'u) := by
          simp [O, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Vk * V'u)ᵀ * (Vk * V'u)) * ((Vk * V'u)ᵀ * (Vk * V'u)) := by
          rw [← hproj_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV_t, Matrix.mul_one]
  have hVO : Vk1 * O = Vk * V'u := by
    calc Vk1 * O = (Vk1 * Vk1ᵀ) * (Vk * V'u) := by simp [O, Matrix.mul_assoc]
      _ = (Vk * V'u) * ((Vk * V'u)ᵀ * (Vk * V'u)) := by rw [← hproj_eq, Matrix.mul_assoc]
      _ = Vk * V'u := by rw [hVV_t, Matrix.mul_one]
  exact ⟨hu1, hVku, hrep_u, hOtO, hVO⟩

private def wishartStep {n k : ℕ} (hk1 : k + 1 ≤ n)
    (qk : Fin n → ℝ) (Qk : Matrix (Fin n) (Fin k) ℝ)
    (Gk : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    Matrix (Fin (n - (k + 1))) (Fin (n - (k + 1))) ℝ :=
  let r := n - k
  let hr1 : 1 ≤ r := by omega
  let Qk1 := Qk.snocCol qk
  let Vk := wishartComplementFrame (by omega : k ≤ n) Qk
  let Vk1 : Matrix (Fin n) (Fin (r - 1)) ℝ := wishartComplementFrame hk1 Qk1
  let uk := Vkᵀ *ᵥ qk
  let V'k := Matrix.householderComplement hr1 (Matrix.replicateCol (Fin 1) uk)
  let U'k := Matrix.concatOrthonormalCols hr1 (Matrix.replicateCol (Fin 1) uk) V'k
  let H := U'kᵀ * Gk
  let h1 : Fin r → ℝ := H ⟨0, hr1⟩
  let H2 : Matrix (Fin (r - 1)) (Fin r) ℝ := Matrix.of fun i j ↦ H ⟨1 + i.val, by omega⟩ j
  let wh := safeUnitVec hr1 h1
  let V'h := Matrix.householderComplement hr1 (Matrix.replicateCol (Fin 1) wh)
  let Ok := Vk1ᵀ * (Vk * V'k)
  Ok * (H2 * V'h)

/-- Residual standard Gaussian `(n - k) × (n - k)` matrix factor `Ĝ_k(G)` produced recursively at
stage `k ≤ m` along the Householder orthogonal complements of the adaptive orthonormal queries
`q₀, …, q_{k-1}`. -/
def wishartAdaptiveResidual {m n : ℕ}
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (hmn : m ≤ n) :
    (k : ℕ) → k ≤ m → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin (n - k)) (Fin (n - k)) ℝ
  | 0, _, G =>
    let Q0 : Matrix (Fin n) (Fin 0) ℝ := Matrix.of fun _ j ↦ Fin.elim0 j
    (wishartComplementFrame (Nat.zero_le n) Q0)ᵀ * G
  | k + 1, hk, G =>
    let prev := adaptiveOrthonormalQueryHist qStep k (Nat.le_of_succ_le hk) (G * Gᵀ)
    let Qk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ prev.1 j i
    let qk := qStep ⟨k, hk⟩ prev.1 prev.2
    let Gk := wishartAdaptiveResidual qStep hmn k (Nat.le_of_succ_le hk) G
    wishartStep (by omega : k + 1 ≤ n) qk Qk Gk

private lemma measurable_wishartStep_comp {α : Type*} [MeasurableSpace α] {n k : ℕ}
    (hk1 : k + 1 ≤ n) {qk : α → Fin n → ℝ} {Qk : α → Matrix (Fin n) (Fin k) ℝ}
    {Gk : α → Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hqk : Measurable qk) (hQk : Measurable Qk) (hGk : Measurable Gk) :
    Measurable (fun p : α ↦ wishartStep hk1 (qk p) (Qk p) (Gk p)) := by
  let r := n - k
  have hr1 : 1 ≤ r := by omega
  let Vk : α → Matrix (Fin n) (Fin r) ℝ :=
    fun p ↦ wishartComplementFrame (by omega : k ≤ n) (Qk p)
  let Vk1 : α → Matrix (Fin n) (Fin (r - 1)) ℝ :=
    fun p ↦ wishartComplementFrame hk1 ((Qk p).snocCol (qk p))
  let uk : α → Fin r → ℝ := fun p ↦ (Vk p)ᵀ *ᵥ qk p
  let rep_u : α → Matrix (Fin r) (Fin 1) ℝ := fun p ↦ Matrix.replicateCol (Fin 1) (uk p)
  let V'k : α → Matrix (Fin r) (Fin (r - 1)) ℝ :=
    fun p ↦ Matrix.householderComplement hr1 (rep_u p)
  let U'k : α → Matrix (Fin r) (Fin r) ℝ :=
    fun p ↦ Matrix.concatOrthonormalCols hr1 (rep_u p) (V'k p)
  let H : α → Matrix (Fin r) (Fin r) ℝ := fun p ↦ (U'k p)ᵀ * Gk p
  let h1 : α → Fin r → ℝ := fun p ↦ H p ⟨0, hr1⟩
  let H2 : α → Matrix (Fin (r - 1)) (Fin r) ℝ :=
    fun p ↦ Matrix.of fun i j ↦ H p ⟨1 + i.val, by omega⟩ j
  let rep_w : α → Matrix (Fin r) (Fin 1) ℝ :=
    fun p ↦ Matrix.replicateCol (Fin 1) (safeUnitVec hr1 (h1 p))
  let V'h : α → Matrix (Fin r) (Fin (r - 1)) ℝ :=
    fun p ↦ Matrix.householderComplement hr1 (rep_w p)
  let Ok : α → Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ :=
    fun p ↦ (Vk1 p)ᵀ * (Vk p * V'k p)
  have hQk1 : Measurable (fun p ↦ (Qk p).snocCol (qk p)) := by
    rw [Matrix.measurable_iff]; intro i j
    cases j using Fin.lastCases with
    | last => simp only [Matrix.snocCol_apply_last]; exact (measurable_pi_apply i).comp hqk
    | cast j' =>
      simp only [Matrix.snocCol_apply_castSucc]
      exact (Matrix.measurable_iff.mp hQk) i j'
  have hVk : Measurable Vk := (measurable_wishartComplementFrame (by omega : k ≤ n)).comp hQk
  have hVk1 : Measurable Vk1 := (measurable_wishartComplementFrame hk1).comp hQk1
  have huk : Measurable uk := measurable_mulVec (measurable_transpose.comp hVk) hqk
  have hrep_u : Measurable rep_u := measurable_replicateCol huk
  have hV'k : Measurable V'k := (Matrix.measurable_householderComplement hr1).comp hrep_u
  have hU'k : Measurable U'k :=
    (Matrix.measurable_concatOrthonormalCols hr1).comp (hrep_u.prodMk hV'k)
  have hH : Measurable H :=
    TauCeti.measurable_matrix_mul.comp ((measurable_transpose.comp hU'k).prodMk hGk)
  have hh1 : Measurable h1 :=
    measurable_pi_iff.mpr fun j ↦ (Matrix.measurable_iff.mp hH) ⟨0, hr1⟩ j
  have hH2 : Measurable H2 := by
    rw [Matrix.measurable_iff]; intro i j
    exact (Matrix.measurable_iff.mp hH) ⟨1 + i.val, by omega⟩ j
  have hrep_w : Measurable rep_w :=
    measurable_replicateCol ((measurable_safeUnitVec hr1).comp hh1)
  have hV'h : Measurable V'h := (Matrix.measurable_householderComplement hr1).comp hrep_w
  have hOk : Measurable Ok :=
    TauCeti.measurable_matrix_mul.comp ((measurable_transpose.comp hVk1).prodMk
      (TauCeti.measurable_matrix_mul.comp (hVk.prodMk hV'k)))
  change Measurable (fun p ↦ Ok p * (H2 p * V'h p))
  exact TauCeti.measurable_matrix_mul.comp
    (hOk.prodMk (TauCeti.measurable_matrix_mul.comp (hH2.prodMk hV'h)))

private lemma measurable_wishartAdaptiveResidual {α : Type*} [MeasurableSpace α] {m n : ℕ}
    (hmn : m ≤ n)
    {qStep : α → (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : α × (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦
        qStep p.1 k p.2.1 p.2.2)) :
    ∀ {k : ℕ} (hk : k ≤ m),
      Measurable (fun p : α × Matrix (Fin n) (Fin n) ℝ ↦
        wishartAdaptiveResidual (qStep p.1) hmn k hk p.2)
  | 0, _ => by
    dsimp only [wishartAdaptiveResidual]
    exact TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk measurable_snd)
  | k + 1, hk => by
    dsimp only [wishartAdaptiveResidual]
    have ih := measurable_wishartAdaptiveResidual hmn hq_meas (Nat.le_of_succ_le hk)
    have hA_meas : Measurable (fun p : α × Matrix (Fin n) (Fin n) ℝ ↦ (p.1, p.2 * p.2ᵀ)) :=
      measurable_fst.prodMk (TauCeti.measurable_matrix_mul.comp
        (measurable_snd.prodMk (measurable_transpose.comp measurable_snd)))
    have hprev := (measurable_adaptiveOrthonormalQueryHist_param hq_meas
      (Nat.le_of_succ_le hk)).comp hA_meas
    have hQk : Measurable (fun p : α × Matrix (Fin n) (Fin n) ℝ ↦
        Matrix.of fun i j ↦ (adaptiveOrthonormalQueryHist (qStep p.1) k
          (Nat.le_of_succ_le hk) (p.2 * p.2ᵀ)).1 j i) :=
      measurable_colsToMatrix (measurable_fst.comp hprev)
    have hqk := (hq_meas ⟨k, hk⟩).comp (measurable_fst.prodMk hprev)
    exact measurable_wishartStep_comp (by omega : k + 1 ≤ n) hqk hQk ih

private def wishartNextHist {Ω : Type*} {n k : ℕ} (hk1 : k + 1 ≤ n)
    (qk_of : ((Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ)) × Ω → Fin n → ℝ)
    (U'k_of : ((Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ)) × Ω →
      Matrix (Fin (n - k)) (Fin (n - k)) ℝ)
    (z : ((((Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ)) × Ω) ×
      Matrix (Fin 1) (Fin (n - k)) ℝ) × Matrix (Fin (n - k - 1)) (Fin 1) ℝ) :
    ((Fin (k + 1) → Fin n → ℝ) × (Fin (k + 1) → Fin n → ℝ)) × Ω :=
  let x := z.1.1
  let y1 := z.1.2
  let c1 := z.2
  let Qk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ x.1.1 j i
  let Rk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ x.1.2 j i
  let Δk := wishartQueryDelta Qk Rk
  let Vk := wishartComplementFrame (by omega : k ≤ n) Qk
  let h1 : Fin (n - k) → ℝ := fun j ↦ y1 0 j
  let zv : Fin (n - k) → ℝ := fun i ↦
    if hi : i.val = 0 then h1 ⬝ᵥ h1
    else Real.sqrt (h1 ⬝ᵥ h1) * c1 ⟨i.val - 1, by omega⟩ 0
  let rk := Δk *ᵥ qk_of x + Vk *ᵥ (U'k_of x *ᵥ zv)
  ((@Fin.snoc k (fun _ ↦ Fin n → ℝ) x.1.1 (qk_of x),
    @Fin.snoc k (fun _ ↦ Fin n → ℝ) x.1.2 rk), x.2)

private lemma measurable_wishartNextHist {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (hk1 : k + 1 ≤ n)
    {qk_of : ((Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ)) × Ω → Fin n → ℝ}
    {U'k_of : ((Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ)) × Ω →
      Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hqk : Measurable qk_of) (hU'k : Measurable U'k_of) :
    Measurable (wishartNextHist hk1 qk_of U'k_of) := by
  let Z := ((((Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ)) × Ω) ×
    Matrix (Fin 1) (Fin (n - k)) ℝ) × Matrix (Fin (n - k - 1)) (Fin 1) ℝ
  have hx : Measurable (fun z : Z ↦ z.1.1) := measurable_fst.comp measurable_fst
  have hy1 : Measurable (fun z : Z ↦ z.1.2) := measurable_snd.comp measurable_fst
  have hc1 : Measurable (fun z : Z ↦ z.2) := measurable_snd
  have hQk : Measurable (fun z : Z ↦ (Matrix.of fun i j ↦ z.1.1.1.1 j i :
      Matrix (Fin n) (Fin k) ℝ)) :=
    measurable_colsToMatrix (measurable_fst.comp (measurable_fst.comp hx))
  have hRk : Measurable (fun z : Z ↦ (Matrix.of fun i j ↦ z.1.1.1.2 j i :
      Matrix (Fin n) (Fin k) ℝ)) :=
    measurable_colsToMatrix (measurable_snd.comp (measurable_fst.comp hx))
  have hΔ := measurable_wishartQueryDelta.comp (hQk.prodMk hRk)
  have hVk := (measurable_wishartComplementFrame (by omega : k ≤ n)).comp hQk
  have hh1 : Measurable (fun z : Z ↦ (fun j : Fin (n - k) ↦ z.1.2 0 j)) :=
    measurable_pi_iff.mpr fun j ↦ (Matrix.measurable_iff.mp hy1) 0 j
  have hdot : Measurable (fun z : Z ↦
      (fun j : Fin (n - k) ↦ z.1.2 0 j) ⬝ᵥ (fun j ↦ z.1.2 0 j)) :=
    Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp hh1).mul ((measurable_pi_apply j).comp hh1)
  have hzv : Measurable (fun z : Z ↦ fun i : Fin (n - k) ↦
      if hi : i.val = 0 then (fun j : Fin (n - k) ↦ z.1.2 0 j) ⬝ᵥ (fun j ↦ z.1.2 0 j)
      else Real.sqrt ((fun j : Fin (n - k) ↦ z.1.2 0 j) ⬝ᵥ (fun j ↦ z.1.2 0 j)) *
        z.2 ⟨i.val - 1, by omega⟩ 0) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte]; exact hdot
    · simp only [hi, ↓reduceDIte]
      exact (continuous_sqrt.measurable.comp hdot).mul
        ((Matrix.measurable_iff.mp hc1) ⟨i.val - 1, by omega⟩ 0)
  have hrk := (measurable_mulVec hΔ (hqk.comp hx)).add
    (measurable_mulVec hVk (measurable_mulVec (hU'k.comp hx) hzv))
  refine Measurable.prodMk (Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
    (measurable_pi_iff.mpr fun j ↦ ?_)) (measurable_snd.comp hx)
  · cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hqk.comp hx
    | cast j' =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j').comp (measurable_fst.comp (measurable_fst.comp hx))
  · cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hrk
    | cast j' =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j').comp (measurable_snd.comp (measurable_fst.comp hx))

private lemma wishartAdaptiveResidual_step_eq {m n : ℕ} (hmn : m ≤ n)
    (qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ)
    (hq_orth : ∀ (k : Fin m) (qs rs : Fin k → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep k qs rs ⬝ᵥ qStep k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep k qs rs = 0)
    (k : ℕ) (hk : k + 1 ≤ m) (G : Matrix (Fin n) (Fin n) ℝ) (hpos : (G * Gᵀ).PosDef)
    (ih_eq : let hist := adaptiveOrthonormalQueryHist qStep k (Nat.le_of_succ_le hk) (G * Gᵀ)
      let Qk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.1 j i
      let Rk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.2 j i
      let Vk := wishartComplementFrame (by omega : k ≤ n) Qk
      let Gk := wishartAdaptiveResidual qStep hmn k (Nat.le_of_succ_le hk) G
      G * Gᵀ = wishartQueryDelta Qk Rk + Vk * (Gk * Gkᵀ) * Vkᵀ) :
    let hist1 := adaptiveOrthonormalQueryHist qStep (k + 1) hk (G * Gᵀ)
    let Qk1 : Matrix (Fin n) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦ hist1.1 j i
    let Rk1 : Matrix (Fin n) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦ hist1.2 j i
    let Vk1 := wishartComplementFrame (by omega : k + 1 ≤ n) Qk1
    let Gk1 := wishartAdaptiveResidual qStep hmn (k + 1) hk G
    G * Gᵀ = wishartQueryDelta Qk1 Rk1 + Vk1 * (Gk1 * Gk1ᵀ) * Vk1ᵀ := by
  dsimp only at ih_eq ⊢
  let A := G * Gᵀ
  have hposA : A.PosDef := hpos
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hposA.1
  let hist := adaptiveOrthonormalQueryHist qStep k (Nat.le_of_succ_le hk) A
  let Qk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.1 j i
  let Rk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.2 j i
  let qk := qStep ⟨k, hk⟩ hist.1 hist.2
  let Vk := wishartComplementFrame (by omega : k ≤ n) Qk
  let Vk1 := wishartComplementFrame (by omega : k + 1 ≤ n) (Qk.snocCol qk)
  let Gk := wishartAdaptiveResidual qStep hmn k (Nat.le_of_succ_le hk) G
  have hr1 : 1 ≤ n - k := by omega
  let u := Vkᵀ *ᵥ qk
  let V'u := Matrix.householderComplement hr1 (Matrix.replicateCol (Fin 1) u)
  let U'u := Matrix.concatOrthonormalCols hr1 (Matrix.replicateCol (Fin 1) u) V'u
  let O := Vk1ᵀ * (Vk * V'u)
  obtain ⟨ih1, ih0⟩ := isOrthonormal_adaptiveOrthonormalQueryHist hq_orth (Nat.le_of_succ_le hk) A
  obtain ⟨hqk1, hqk0⟩ := hq_orth ⟨k, hk⟩ _ _ ih1 ih0
  have hQk_cols : Qk.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; by_cases hij : i = j
    · subst hij; simpa [Qk, Matrix.mul_apply, Matrix.one_apply, dotProduct] using ih1 i
    · simpa [Qk, Matrix.mul_apply, Matrix.one_apply, dotProduct, hij] using ih0 i j hij
  have hqk0' : ∀ j : Fin k, (fun i ↦ Qk i j) ⬝ᵥ qk = 0 := fun j ↦ by simpa [Qk, qk] using hqk0 j
  obtain ⟨hu1, hVku, hrep_u, _, hVO⟩ :=
    orthComplement_align_orth (by omega : k + 1 ≤ n) hQk_cols hqk1 hqk0'
  have hU'u_mem : U'u ∈ Matrix.unitaryGroup (Fin (n - k)) ℝ := by
    have hUcols : (Matrix.replicateCol (Fin 1) u).IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; simpa [Matrix.mul_apply, dotProduct] using hu1
    exact Matrix.concatOrthonormalCols_mem_unitaryGroup hr1 hUcols
      (Matrix.isUnitaryCols_householderComplement hr1 _)
      (Matrix.conjTranspose_mul_householderComplement hr1 _)
  have hU'u_col0 : ∀ i : Fin (n - k), U'u i ⟨0, hr1⟩ = u i := fun i ↦ by
    simp [U'u, Matrix.concatOrthonormalCols_apply]
  obtain ⟨_, _, _, _, huSu⟩ :=
    Matrix.dotProduct_mul_transpose_mulVec_orth_eq hr1 u U'u hU'u_mem hU'u_col0 Gk
  have hRk_eq : Rk = A * Qk := by
    ext i j; change hist.2 j i = (A * Qk) i j
    rw [adaptiveOrthonormalQueryHist_snd_eq_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rfl
  have hQk1_cols : (Qk.snocCol qk).IsUnitaryCols :=
    Matrix.isUnitaryCols_snocCol hQk_cols hqk1 hqk0'
  have hM_pd : (Qkᵀ * (A * Qk)).PosDef := by
    simpa only [Matrix.mul_assoc] using
      Matrix.posDef_transpose_mul_mul_of_isUnitaryCols hposA hQk_cols
  have hα_pos : 0 < qk ⬝ᵥ ((A - wishartQueryDelta Qk Rk) *ᵥ qk) := by
    simpa only [wishartQueryDelta, ← hRk_eq] using
      Matrix.schurComplement_snocCol_pos_of_posDef hposA hQk1_cols
  have hα_ne : qk ⬝ᵥ ((A - (A * Qk) * (Qkᵀ * (A * Qk))⁻¹ * (A * Qk)ᵀ) *ᵥ qk) ≠ 0 := by
    simpa only [wishartQueryDelta, ← hRk_eq] using hα_pos.ne'
  let Δk := wishartQueryDelta Qk Rk
  let sk := (A - Δk) *ᵥ qk
  have hΔk_upd : wishartQueryDelta (Qk.snocCol qk) (A * Qk.snocCol qk) =
      Δk + (qk ⬝ᵥ sk)⁻¹ • Matrix.vecMulVec sk sk := by
    simpa only [wishartQueryDelta, Δk, sk, ← hRk_eq] using
      Matrix.mul_inv_transpose_mul_snocCol hAsymm Qk qk hM_pd.isUnit hα_ne
  have hihA : A = Δk + Vk * (Gk * Gkᵀ) * Vkᵀ := ih_eq
  have hA_sub : A - Δk = Vk * (Gk * Gkᵀ) * Vkᵀ := (eq_sub_of_add_eq' hihA.symm).symm
  have hsk_eq : sk = Vk *ᵥ ((Gk * Gkᵀ) *ᵥ u) := by
    change (A - Δk) *ᵥ qk = _
    rw [hA_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdot_eq : qk ⬝ᵥ sk = u ⬝ᵥ ((Gk * Gkᵀ) *ᵥ u) := by
    rw [hsk_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h11_pos : 0 < ((U'uᵀ * Gk) ⟨0, hr1⟩) ⬝ᵥ ((U'uᵀ * Gk) ⟨0, hr1⟩) := by
    rw [← huSu, ← hdot_eq]; exact hα_pos
  have h1_ne : (U'uᵀ * Gk) ⟨0, hr1⟩ ≠ 0 := fun h ↦ by simp [h] at h11_pos
  let H := U'uᵀ * Gk
  let h1 : Fin (n - k) → ℝ := H ⟨0, hr1⟩
  let H2' : Matrix (Fin (n - k - 1)) (Fin (n - k)) ℝ :=
    Matrix.of fun i j ↦ H ⟨1 + i.val, by omega⟩ j
  let wh : Fin (n - k) → ℝ := (Real.sqrt (h1 ⬝ᵥ h1))⁻¹ • h1
  let V'h := Matrix.householderComplement hr1 (Matrix.replicateCol (Fin 1) wh)
  let G'' := H2' * V'h
  have hrank1 := Matrix.orthComplement_rankOne_sub_eq hr1 hu1
    (Matrix.isUnitaryCols_householderComplement hr1 _) hrep_u Gk h1_ne
  have hrank1' : Gk * Gkᵀ - (u ⬝ᵥ ((Gk * Gkᵀ) *ᵥ u))⁻¹ •
      Matrix.vecMulVec ((Gk * Gkᵀ) *ᵥ u) ((Gk * Gkᵀ) *ᵥ u) = V'u * (G'' * G''ᵀ) * V'uᵀ :=
    hrank1
  have hGk1_eq : wishartAdaptiveResidual qStep hmn (k + 1) hk G = O * G'' := by
    have h1_ne' : h1 ≠ 0 := h1_ne
    have hsafe_eq : safeUnitVec hr1 h1 = wh := by simp only [safeUnitVec, h1_ne', ↓reduceIte, wh]
    change O * (H2' * Matrix.householderComplement hr1
      (Matrix.replicateCol (Fin 1) (safeUnitVec hr1 h1))) = O * G''
    rw [hsafe_eq]
  have hstep1 : Vk * (Gk * Gkᵀ) * Vkᵀ - (qk ⬝ᵥ sk)⁻¹ • Matrix.vecMulVec sk sk =
      (Vk * V'u) * (G'' * G''ᵀ) * (Vk * V'u)ᵀ := by
    have hfac : Vk * (Gk * Gkᵀ) * Vkᵀ - (qk ⬝ᵥ sk)⁻¹ • Matrix.vecMulVec sk sk =
        Vk * (Gk * Gkᵀ - (u ⬝ᵥ ((Gk * Gkᵀ) *ᵥ u))⁻¹ •
          Matrix.vecMulVec ((Gk * Gkᵀ) *ᵥ u) ((Gk * Gkᵀ) *ᵥ u)) * Vkᵀ := by
      rw [hdot_eq, hsk_eq, Matrix.vecMulVec_mulVec_both]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hfac, hrank1']; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hstep2 : (Vk * V'u) * (G'' * G''ᵀ) * (Vk * V'u)ᵀ =
      Vk1 * (wishartAdaptiveResidual qStep hmn (k + 1) hk G *
        (wishartAdaptiveResidual qStep hmn (k + 1) hk G)ᵀ) * Vk1ᵀ := by
    have hVO' : Vk1 * O = Vk * V'u := hVO
    rw [hGk1_eq, ← hVO']; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hQk1_hist : (Matrix.of fun i j ↦
      (adaptiveOrthonormalQueryHist qStep (k + 1) hk A).1 j i) = Qk.snocCol qk := by
    ext i j; rw [adaptiveOrthonormalQueryHist_succ]
    cases j using Fin.lastCases with
    | last => simp only [Matrix.of_apply, Fin.snoc_last, Matrix.snocCol_apply_last]; rfl
    | cast j' =>
      simp only [Matrix.of_apply, Fin.snoc_castSucc, Matrix.snocCol_apply_castSucc]; rfl
  have hRk1_hist : (Matrix.of fun i j ↦
      (adaptiveOrthonormalQueryHist qStep (k + 1) hk A).2 j i) = A * Qk.snocCol qk := by
    ext i j; rw [adaptiveOrthonormalQueryHist_succ, Matrix.mul_snocCol]
    cases j using Fin.lastCases with
    | last => simp only [Matrix.of_apply, Fin.snoc_last, Matrix.snocCol_apply_last]; rfl
    | cast j' =>
      simp only [Matrix.of_apply, Fin.snoc_castSucc, Matrix.snocCol_apply_castSucc]
      rw [← hRk_eq]; rfl
  rw [hQk1_hist, hRk1_hist]
  change A = wishartQueryDelta (Qk.snocCol qk) (A * Qk.snocCol qk) +
    Vk1 * (wishartAdaptiveResidual qStep hmn (k + 1) hk G *
      (wishartAdaptiveResidual qStep hmn (k + 1) hk G)ᵀ) * Vk1ᵀ
  rw [hΔk_upd, ← hstep2, ← hstep1, hihA]
  abel

private lemma wishartAdaptiveResidual_step {Ω : Type*} [MeasurableSpace Ω]
    {P_Ω : Measure Ω} {m n : ℕ} (hmn : m ≤ n)
    {qStep : Ω → (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : Ω × (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦
        qStep p.1 k p.2.1 p.2.2))
    (hq_orth : ∀ (ω : Ω) (k : Fin m) (qs rs : Fin k → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep ω k qs rs ⬝ᵥ qStep ω k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep ω k qs rs = 0)
    (k : ℕ) (hk : k + 1 ≤ m)
    (ih_law : HasLaw (fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
        wishartAdaptiveResidual (qStep p.2) hmn k (Nat.le_of_succ_le hk) p.1)
      (TauCeti.Probability.stdGaussianMatrix (n - k) (n - k))
      ((TauCeti.Probability.stdGaussianMatrix n n).prod P_Ω))
    (ih_ind : IndepFun (fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
        (adaptiveOrthonormalQueryHist (qStep p.2) k (Nat.le_of_succ_le hk) (p.1 * p.1ᵀ), p.2))
      (fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
        wishartAdaptiveResidual (qStep p.2) hmn k (Nat.le_of_succ_le hk) p.1)
      ((TauCeti.Probability.stdGaussianMatrix n n).prod P_Ω))
    (ih_eq : ∀ p : Matrix (Fin n) (Fin n) ℝ × Ω, (p.1 * p.1ᵀ).PosDef →
      let hist := adaptiveOrthonormalQueryHist (qStep p.2) k (Nat.le_of_succ_le hk) (p.1 * p.1ᵀ)
      let Qk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.1 j i
      let Rk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.2 j i
      let Vk := wishartComplementFrame (by omega : k ≤ n) Qk
      p.1 * p.1ᵀ = wishartQueryDelta Qk Rk +
        Vk * (wishartAdaptiveResidual (qStep p.2) hmn k (Nat.le_of_succ_le hk) p.1 *
          (wishartAdaptiveResidual (qStep p.2) hmn k (Nat.le_of_succ_le hk) p.1)ᵀ) * Vkᵀ) :
    let P := (TauCeti.Probability.stdGaussianMatrix n n).prod P_Ω
    let Gk1 := fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
      wishartAdaptiveResidual (qStep p.2) hmn (k + 1) hk p.1
    let Xk1 := fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
      (adaptiveOrthonormalQueryHist (qStep p.2) (k + 1) hk (p.1 * p.1ᵀ), p.2)
    HasLaw Gk1 (TauCeti.Probability.stdGaussianMatrix (n - (k + 1)) (n - (k + 1))) P ∧
      IndepFun Xk1 Gk1 P ∧
      (∀ p : Matrix (Fin n) (Fin n) ℝ × Ω, (p.1 * p.1ᵀ).PosDef →
        let hist := adaptiveOrthonormalQueryHist (qStep p.2) (k + 1) hk (p.1 * p.1ᵀ)
        let Qk1 : Matrix (Fin n) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦ hist.1 j i
        let Rk1 : Matrix (Fin n) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦ hist.2 j i
        let Vk1 := wishartComplementFrame (by omega : k + 1 ≤ n) Qk1
        p.1 * p.1ᵀ = wishartQueryDelta Qk1 Rk1 + Vk1 * (Gk1 p * (Gk1 p)ᵀ) * Vk1ᵀ) := by
  intro P Gk1 Xk1
  let r := n - k
  have hr1 : 1 ≤ r := by omega
  let αk := ((Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ)) × Ω
  let Gk := fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
    wishartAdaptiveResidual (qStep p.2) hmn k (Nat.le_of_succ_le hk) p.1
  let Xk := fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
    (adaptiveOrthonormalQueryHist (qStep p.2) k (Nat.le_of_succ_le hk) (p.1 * p.1ᵀ), p.2)
  have hA_meas : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦ p.1 * p.1ᵀ) :=
    TauCeti.measurable_matrix_mul.comp
      (measurable_fst.prodMk (measurable_transpose.comp measurable_fst))
  have hXk_meas : Measurable Xk :=
    ((measurable_adaptiveOrthonormalQueryHist_param hq_meas (Nat.le_of_succ_le hk)).comp
      (measurable_snd.prodMk hA_meas)).prodMk measurable_snd
  have hGk_meas : Measurable Gk :=
    (measurable_wishartAdaptiveResidual hmn hq_meas (Nat.le_of_succ_le hk)).comp measurable_swap
  let Qk_of : αk → Matrix (Fin n) (Fin k) ℝ := fun x ↦ Matrix.of fun i j ↦ x.1.1 j i
  let Rk_of : αk → Matrix (Fin n) (Fin k) ℝ := fun x ↦ Matrix.of fun i j ↦ x.1.2 j i
  let qk_of : αk → Fin n → ℝ := fun x ↦ qStep x.2 ⟨k, hk⟩ x.1.1 x.1.2
  let Qk1_of : αk → Matrix (Fin n) (Fin (k + 1)) ℝ := fun x ↦ (Qk_of x).snocCol (qk_of x)
  let Vk_of : αk → Matrix (Fin n) (Fin r) ℝ :=
    fun x ↦ wishartComplementFrame (by omega : k ≤ n) (Qk_of x)
  let Vk1_of : αk → Matrix (Fin n) (Fin (r - 1)) ℝ :=
    fun x ↦ wishartComplementFrame (by omega : k + 1 ≤ n) (Qk1_of x)
  let uk_raw : αk → Fin r → ℝ := fun x ↦ (Vk_of x)ᵀ *ᵥ qk_of x
  let uk_safe : αk → Fin r → ℝ :=
    fun x ↦ if uk_raw x ⬝ᵥ uk_raw x = 1 then uk_raw x else Pi.single ⟨0, hr1⟩ 1
  let V'k_raw : αk → Matrix (Fin r) (Fin (r - 1)) ℝ :=
    fun x ↦ Matrix.householderComplement hr1 (Matrix.replicateCol (Fin 1) (uk_raw x))
  let V'k_safe : αk → Matrix (Fin r) (Fin (r - 1)) ℝ :=
    fun x ↦ Matrix.householderComplement hr1 (Matrix.replicateCol (Fin 1) (uk_safe x))
  let U'k_safe : αk → Matrix (Fin r) (Fin r) ℝ := fun x ↦
    Matrix.concatOrthonormalCols hr1 (Matrix.replicateCol (Fin 1) (uk_safe x)) (V'k_safe x)
  let Ok_raw : αk → Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ :=
    fun x ↦ (Vk1_of x)ᵀ * (Vk_of x * V'k_raw x)
  let Ok_safe : αk → Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ :=
    fun x ↦ if (Ok_raw x)ᵀ * Ok_raw x = 1 then Ok_raw x else 1
  have hQk_meas : Measurable Qk_of := measurable_colsToMatrix (measurable_fst.comp measurable_fst)
  have hqk_meas : Measurable qk_of :=
    (hq_meas ⟨k, hk⟩).comp (measurable_snd.prodMk measurable_fst)
  have hQk1_meas : Measurable Qk1_of := by
    rw [Matrix.measurable_iff]; intro i j; cases j using Fin.lastCases with
    | last =>
      simp only [Qk1_of, Matrix.snocCol_apply_last]
      exact (measurable_pi_apply i).comp hqk_meas
    | cast j' =>
      simp only [Qk1_of, Matrix.snocCol_apply_castSucc]
      exact (Matrix.measurable_apply (i := i) (j := j')).comp hQk_meas
  have hVk_meas : Measurable Vk_of :=
    (measurable_wishartComplementFrame (by omega : k ≤ n)).comp hQk_meas
  have hVk1_meas : Measurable Vk1_of :=
    (measurable_wishartComplementFrame (by omega : k + 1 ≤ n)).comp hQk1_meas
  have huk_raw_meas : Measurable uk_raw :=
    measurable_mulVec (measurable_transpose.comp hVk_meas) hqk_meas
  have huk_safe_meas : Measurable uk_safe :=
    Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp huk_raw_meas).mul
        ((measurable_pi_apply i).comp huk_raw_meas))) huk_raw_meas measurable_const
  have hrep_raw_meas : Measurable (fun x ↦ Matrix.replicateCol (Fin 1) (uk_raw x)) :=
    measurable_replicateCol huk_raw_meas
  have hrep_safe_meas : Measurable (fun x ↦ Matrix.replicateCol (Fin 1) (uk_safe x)) :=
    measurable_replicateCol huk_safe_meas
  have hV'k_raw_meas := (Matrix.measurable_householderComplement hr1).comp hrep_raw_meas
  have hV'k_safe_meas := (Matrix.measurable_householderComplement hr1).comp hrep_safe_meas
  have hU'k_safe_meas : Measurable U'k_safe :=
    (Matrix.measurable_concatOrthonormalCols hr1).comp (hrep_safe_meas.prodMk hV'k_safe_meas)
  have hOk_raw_meas : Measurable Ok_raw :=
    TauCeti.measurable_matrix_mul.comp ((measurable_transpose.comp hVk1_meas).prodMk
      (TauCeti.measurable_matrix_mul.comp (hVk_meas.prodMk hV'k_raw_meas)))
  have hOk_safe_meas : Measurable Ok_safe := by
    have hm : Measurable (fun x : αk ↦ (Ok_raw x)ᵀ * Ok_raw x) :=
      TauCeti.measurable_matrix_mul.comp
        ((measurable_transpose.comp hOk_raw_meas).prodMk hOk_raw_meas)
    have hset : MeasurableSet {x : αk | (Ok_raw x)ᵀ * Ok_raw x = 1} := by
      have heq : {x : αk | (Ok_raw x)ᵀ * Ok_raw x = 1} = ⋂ i, ⋂ j,
          (fun x : αk ↦ ((Ok_raw x)ᵀ * Ok_raw x) i j) ⁻¹' {(1 : Matrix _ _ ℝ) i j} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h i j ↦ by rw [h], fun h ↦ by ext i j; exact h i j⟩
      rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        (measurableSet_singleton _).preimage ((Matrix.measurable_apply (i := i) (j := j)).comp hm)
    exact Measurable.ite hset hOk_raw_meas measurable_const
  have hU'k_orth : ∀ x : αk, ((U'k_safe x)ᵀ)ᵀ * (U'k_safe x)ᵀ = 1 := fun x ↦ by
    have hu_norm : uk_safe x ⬝ᵥ uk_safe x = 1 := by
      by_cases h : uk_raw x ⬝ᵥ uk_raw x = 1 <;> simp [uk_safe, h]
    have hUcols : (Matrix.replicateCol (Fin 1) (uk_safe x)).IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; simpa [Matrix.mul_apply, dotProduct] using hu_norm
    have hmem : U'k_safe x ∈ Matrix.unitaryGroup (Fin r) ℝ :=
      Matrix.concatOrthonormalCols_mem_unitaryGroup hr1 hUcols
        (Matrix.isUnitaryCols_householderComplement hr1 _)
        (Matrix.conjTranspose_mul_householderComplement hr1 _)
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hmem
  have hOk_orth : ∀ x : αk, (Ok_safe x)ᵀ * Ok_safe x = 1 := fun x ↦ by
    by_cases h : (Ok_raw x)ᵀ * Ok_raw x = 1 <;> simp [Ok_safe, h]
  let H_fun := fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦ (U'k_safe (Xk p))ᵀ * Gk p
  obtain ⟨hH_law, hH_ind⟩ := indepFun_mul_left_of_orth hXk_meas.aemeasurable ih_law ih_ind
    (measurable_transpose.comp hU'k_safe_meas) hU'k_orth
  have hH_meas : Measurable H_fun :=
    TauCeti.measurable_matrix_mul.comp
      ((measurable_transpose.comp (hU'k_safe_meas.comp hXk_meas)).prodMk hGk_meas)
  let split1_fn : Matrix (Fin r) (Fin r) ℝ →
      Matrix (Fin 1) (Fin r) ℝ × Matrix (Fin (r - 1)) (Fin r) ℝ := fun M ↦
    ((M.submatrix (finCongr (by omega : 1 + (r - 1) = r)) id).submatrix (Fin.castAdd (r - 1)) id,
     (M.submatrix (finCongr (by omega : 1 + (r - 1) = r)) id).submatrix (Fin.natAdd 1) id)
  have split1 := measurePreserving_splitRows_fin hr1
  let H1 := fun p ↦ (split1_fn (H_fun p)).1
  let H2 := fun p ↦ (split1_fn (H_fun p)).2
  have hH1_meas : Measurable H1 := (measurable_fst.comp split1.measurable).comp hH_meas
  have hH2_meas : Measurable H2 := (measurable_snd.comp split1.measurable).comp hH_meas
  have : IsProbabilityMeasure P := ih_law.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map Xk) := ⟨by
    rw [Measure.map_apply hXk_meas .univ, Set.preimage_univ, measure_univ]⟩
  have hSplit1_law := hasLaw_pair_comp_of_indepFun hXk_meas.aemeasurable hH_law hH_ind split1
  obtain ⟨_, hH2_law, hXkH1_H2_ind⟩ := indepFun_prod_assoc_of_hasLaw_prod
    hXk_meas.aemeasurable hH1_meas.aemeasurable hH2_meas.aemeasurable hSplit1_law
  let h1_of : Matrix (Fin 1) (Fin r) ℝ → Fin r → ℝ := fun y j ↦ y 0 j
  let V'h_of : Matrix (Fin 1) (Fin r) ℝ → Matrix (Fin r) (Fin (r - 1)) ℝ := fun y ↦
    Matrix.householderComplement hr1 (Matrix.replicateCol (Fin 1) (safeUnitVec hr1 (h1_of y)))
  let Ph_of : Matrix (Fin 1) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ := fun y ↦
    Matrix.concatOrthonormalCols hr1
      (Matrix.replicateCol (Fin 1) (safeUnitVec hr1 (h1_of y))) (V'h_of y)
  have hh1_meas : Measurable h1_of :=
    measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply (i := 0) (j := j)
  have hwh_rep_meas : Measurable (fun y ↦
      Matrix.replicateCol (Fin 1) (safeUnitVec hr1 (h1_of y))) :=
    measurable_replicateCol ((measurable_safeUnitVec hr1).comp hh1_meas)
  have hV'h_meas : Measurable V'h_of :=
    (Matrix.measurable_householderComplement hr1).comp hwh_rep_meas
  have hPh_meas : Measurable Ph_of :=
    (Matrix.measurable_concatOrthonormalCols hr1).comp (hwh_rep_meas.prodMk hV'h_meas)
  have hPh_orth : ∀ z : αk × Matrix (Fin 1) (Fin r) ℝ, (Ph_of z.2)ᵀ * Ph_of z.2 = 1 := fun z ↦ by
    have hwh_cols :
        (Matrix.replicateCol (Fin 1) (safeUnitVec hr1 (h1_of z.2))).IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j
      simpa [Matrix.mul_apply, dotProduct] using safeUnitVec_dotProduct_self hr1 (h1_of z.2)
    have hmem : Ph_of z.2 ∈ Matrix.unitaryGroup (Fin r) ℝ :=
      Matrix.concatOrthonormalCols_mem_unitaryGroup hr1 hwh_cols
        (Matrix.isUnitaryCols_householderComplement hr1 _)
        (Matrix.conjTranspose_mul_householderComplement hr1 _)
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hmem
  obtain ⟨hH2rot_law, hH2rot_ind⟩ := indepFun_mul_right_of_orth
    (hXk_meas.prodMk hH1_meas).aemeasurable hH2_law hXkH1_H2_ind
    (hPh_meas.comp measurable_snd) hPh_orth
  let split2_fn : Matrix (Fin (r - 1)) (Fin r) ℝ →
      Matrix (Fin (r - 1)) (Fin 1) ℝ × Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ := fun M ↦
    (((Mᵀ.submatrix (finCongr (by omega : 1 + (r - 1) = r)) id).submatrix
        (Fin.castAdd (r - 1)) id)ᵀ,
     ((Mᵀ.submatrix (finCongr (by omega : 1 + (r - 1) = r)) id).submatrix
        (Fin.natAdd 1) id)ᵀ)
  have split2 := measurePreserving_splitCols_fin hr1
  let C1 := fun p ↦ (split2_fn (H2 p * Ph_of (H1 p))).1
  let G' := fun p ↦ (split2_fn (H2 p * Ph_of (H1 p))).2
  have hH2rot_meas : Measurable (fun p ↦ H2 p * Ph_of (H1 p)) :=
    TauCeti.measurable_matrix_mul.comp (hH2_meas.prodMk (hPh_meas.comp hH1_meas))
  have hC1_meas : Measurable C1 := (measurable_fst.comp split2.measurable).comp hH2rot_meas
  have hG'_meas : Measurable G' := (measurable_snd.comp split2.measurable).comp hH2rot_meas
  have : IsProbabilityMeasure (P.map (fun p ↦ (Xk p, H1 p))) := ⟨by
    rw [Measure.map_apply (hXk_meas.prodMk hH1_meas) .univ, Set.preimage_univ, measure_univ]⟩
  have hSplit2_law := hasLaw_pair_comp_of_indepFun
    (hXk_meas.prodMk hH1_meas).aemeasurable hH2rot_law hH2rot_ind split2
  obtain ⟨_, hG'_law, hXkH1C1_G'_ind⟩ := indepFun_prod_assoc_of_hasLaw_prod
    (hXk_meas.prodMk hH1_meas).aemeasurable hC1_meas.aemeasurable hG'_meas.aemeasurable
    hSplit2_law
  let Gk1_safe := fun p ↦ Ok_safe (Xk p) * G' p
  obtain ⟨hGk1_safe_law, hGk1_safe_ind⟩ := indepFun_mul_left_of_orth
    ((hXk_meas.prodMk hH1_meas).prodMk hC1_meas).aemeasurable hG'_law hXkH1C1_G'_ind
    (hOk_safe_meas.comp (measurable_fst.comp measurable_fst)) (fun z ↦ hOk_orth z.1.1)
  have hsplit1_1 : ∀ M : Matrix (Fin r) (Fin r) ℝ,
      h1_of (split1_fn M).1 = M ⟨0, hr1⟩ := fun M ↦ by
    ext j; change M (finCongr _ (Fin.castAdd (r - 1) 0)) j = M ⟨0, hr1⟩ j; congr 1
  have hsplit1_2 : ∀ M : Matrix (Fin r) (Fin r) ℝ,
      (split1_fn M).2 = Matrix.of fun i j ↦ M ⟨1 + i.val, by omega⟩ j := fun M ↦ by
    ext i j; change M (finCongr _ (Fin.natAdd 1 i)) j = M ⟨1 + i.val, by omega⟩ j; congr 1
  have hsplit2_1 : ∀ (M : Matrix (Fin (r - 1)) (Fin r) ℝ) (w : Fin r → ℝ)
      (V : Matrix (Fin r) (Fin (r - 1)) ℝ),
      (split2_fn (M * Matrix.concatOrthonormalCols hr1 (Matrix.replicateCol (Fin 1) w) V)).1 =
        Matrix.replicateCol (Fin 1) (M *ᵥ w) := fun M w V ↦ by
    ext i j; fin_cases j
    change (M * Matrix.concatOrthonormalCols hr1 (Matrix.replicateCol (Fin 1) w) V) i
        (finCongr _ (Fin.castAdd (r - 1) 0)) = (M *ᵥ w) i
    rw [show finCongr (by omega : 1 + (r - 1) = r) (Fin.castAdd (r - 1) (0 : Fin 1)) = ⟨0, hr1⟩
      from Fin.ext rfl, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [Matrix.concatOrthonormalCols_apply]
  have hsplit2_2 : ∀ (M : Matrix (Fin (r - 1)) (Fin r) ℝ) (w : Fin r → ℝ)
      (V : Matrix (Fin r) (Fin (r - 1)) ℝ),
      (split2_fn (M * Matrix.concatOrthonormalCols hr1 (Matrix.replicateCol (Fin 1) w) V)).2 =
        M * V := fun M w V ↦ by
    ext i j; change (M * Matrix.concatOrthonormalCols hr1 (Matrix.replicateCol (Fin 1) w) V) i
        (finCongr _ (Fin.natAdd 1 j)) = (M * V) i j
    rw [show finCongr (by omega : 1 + (r - 1) = r) (Fin.natAdd 1 j) = ⟨1 + j.val, by omega⟩ from
      Fin.ext rfl, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnot : ¬ (1 + j.val < 1) := by omega
    simp [Matrix.concatOrthonormalCols_apply, hnot]
  have halign : ∀ p : Matrix (Fin n) (Fin n) ℝ × Ω,
      U'k_safe (Xk p) = Matrix.concatOrthonormalCols hr1
        (Matrix.replicateCol (Fin 1) (uk_raw (Xk p))) (V'k_raw (Xk p)) ∧
      Ok_safe (Xk p) = Ok_raw (Xk p) := fun p ↦ by
    obtain ⟨ih1, ih0⟩ := isOrthonormal_adaptiveOrthonormalQueryHist (hq_orth p.2)
      (Nat.le_of_succ_le hk) (p.1 * p.1ᵀ)
    obtain ⟨hqk1, hqk0⟩ := hq_orth p.2 ⟨k, hk⟩ _ _ ih1 ih0
    have hQk_cols : (Qk_of (Xk p)).IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; by_cases hij : i = j
      · subst hij; simpa [Qk_of, Xk, Matrix.mul_apply, Matrix.one_apply, dotProduct] using ih1 i
      · simpa [Qk_of, Xk, Matrix.mul_apply, Matrix.one_apply, dotProduct, hij] using ih0 i j hij
    have hqk0' : ∀ j : Fin k, (fun i ↦ Qk_of (Xk p) i j) ⬝ᵥ qk_of (Xk p) = 0 := fun j ↦ by
      simpa [Qk_of, qk_of, Xk] using hqk0 j
    obtain ⟨hu1, _, _, hOtO, _⟩ :=
      orthComplement_align_orth (by omega : k + 1 ≤ n) hQk_cols hqk1 hqk0'
    have hu1' : uk_raw (Xk p) ⬝ᵥ uk_raw (Xk p) = 1 := hu1
    have huk_eq : uk_safe (Xk p) = uk_raw (Xk p) := by simp only [uk_safe, hu1', ↓reduceIte]
    have hV'k_eq : V'k_safe (Xk p) = V'k_raw (Xk p) := by simp only [V'k_safe, V'k_raw, huk_eq]
    have hOtO' : (Ok_raw (Xk p))ᵀ * Ok_raw (Xk p) = 1 := hOtO
    exact ⟨by simp only [U'k_safe, huk_eq, hV'k_eq], by simp only [Ok_safe, hOtO', ↓reduceIte]⟩
  have hGk1_eq : Gk1_safe = Gk1 := funext fun p ↦ by
    obtain ⟨hU'k_eq, hOk_eq⟩ := halign p
    have hH_eq : H_fun p = (Matrix.concatOrthonormalCols hr1
        (Matrix.replicateCol (Fin 1) (uk_raw (Xk p))) (V'k_raw (Xk p)))ᵀ * Gk p := by
      simp only [H_fun, hU'k_eq]
    have hh1_eq : h1_of (H1 p) = (H_fun p) ⟨0, hr1⟩ := hsplit1_1 (H_fun p)
    have hH2_eq : H2 p = Matrix.of fun i j ↦ (H_fun p) ⟨1 + i.val, by omega⟩ j :=
      hsplit1_2 (H_fun p)
    have hG'_eq : G' p = H2 p * V'h_of (H1 p) := hsplit2_2 (H2 p) _ _
    change Ok_safe (Xk p) * G' p =
      wishartStep (by omega : k + 1 ≤ n) (qk_of (Xk p)) (Qk_of (Xk p)) (Gk p)
    rw [hOk_eq, hG'_eq, hH2_eq]; dsimp only [V'h_of, wishartStep]; rw [hh1_eq, hH_eq]
  have hGk1_law : HasLaw Gk1 (TauCeti.Probability.stdGaussianMatrix (n - (k + 1)) (n - (k + 1)))
      P := by
    change HasLaw Gk1_safe (TauCeti.Probability.stdGaussianMatrix (n - (k + 1)) (n - (k + 1)))
      P at hGk1_safe_law
    rwa [← hGk1_eq]
  have hGk1_ind_aux : IndepFun (fun p ↦ ((Xk p, H1 p), C1 p)) Gk1 P := by
    change IndepFun (fun p ↦ ((Xk p, H1 p), C1 p)) Gk1_safe P at hGk1_safe_ind
    rwa [← hGk1_eq]
  let Φ := wishartNextHist (by omega : k + 1 ≤ n) qk_of U'k_safe
  have hΦ_meas : Measurable Φ := measurable_wishartNextHist (by omega : k + 1 ≤ n)
    hqk_meas hU'k_safe_meas
  have hΦ_pos : ∀ p : Matrix (Fin n) (Fin n) ℝ × Ω, (p.1 * p.1ᵀ).PosDef →
      Φ ((Xk p, H1 p), C1 p) = Xk1 p := fun p hpos ↦ by
    obtain ⟨hU'k_eq, _⟩ := halign p
    have hh1_eq : h1_of (H1 p) = (H_fun p) ⟨0, hr1⟩ := hsplit1_1 (H_fun p)
    have hH2_eq : H2 p = Matrix.of fun i j ↦ (H_fun p) ⟨1 + i.val, by omega⟩ j :=
      hsplit1_2 (H_fun p)
    have hC1_eq : C1 p = Matrix.replicateCol (Fin 1)
        (H2 p *ᵥ safeUnitVec hr1 (h1_of (H1 p))) := hsplit2_1 (H2 p) _ _
    have hzv_eq : (fun i : Fin r ↦
        if hi : i.val = 0 then h1_of (H1 p) ⬝ᵥ h1_of (H1 p)
        else Real.sqrt (h1_of (H1 p) ⬝ᵥ h1_of (H1 p)) * (C1 p) ⟨i.val - 1, by omega⟩ 0) =
        (H_fun p) *ᵥ h1_of (H1 p) := by
      ext i; by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hr1⟩ := Fin.ext hi
        simp only [hi0, ↓reduceDIte, hh1_eq, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      · simp only [hi, ↓reduceDIte, hC1_eq, Matrix.replicateCol_apply]
        let i' : Fin (r - 1) := ⟨i.val - 1, by omega⟩
        have hi' : (⟨1 + i'.val, by omega⟩ : Fin r) = i := Fin.ext (by dsimp [i']; omega)
        have hH_row : (H_fun p *ᵥ h1_of (H1 p)) i = (H2 p *ᵥ h1_of (H1 p)) i' := by
          rw [← hi', hH2_eq]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hH_row]
        by_cases h0 : h1_of (H1 p) = 0
        · simp [h0]
        · have h11 : 0 < h1_of (H1 p) ⬝ᵥ h1_of (H1 p) := by
            have hne : ∃ j : Fin r, h1_of (H1 p) j ≠ 0 := by
              by_contra h; push Not at h; exact h0 (funext h)
            obtain ⟨j₀, hj₀⟩ := hne
            simpa [dotProduct, sq] using Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
              ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
          simp only [safeUnitVec, h0, ↓reduceIte, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr h11).ne', one_mul]
    have hU'k_mem : U'k_safe (Xk p) ∈ Matrix.unitaryGroup (Fin r) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hU'k_orth (Xk p)
    have hU'k_col0 : ∀ i : Fin r, U'k_safe (Xk p) i ⟨0, hr1⟩ = uk_raw (Xk p) i := fun i ↦ by
      rw [hU'k_eq]; simp [Matrix.concatOrthonormalCols_apply]
    obtain ⟨_, _, _, hSu, _⟩ := Matrix.dotProduct_mul_transpose_mulVec_orth_eq hr1
      (uk_raw (Xk p)) (U'k_safe (Xk p)) hU'k_mem hU'k_col0 (Gk p)
    have hrk_eq : wishartQueryDelta (Qk_of (Xk p)) (Rk_of (Xk p)) *ᵥ qk_of (Xk p) +
        Vk_of (Xk p) *ᵥ (U'k_safe (Xk p) *ᵥ (H_fun p *ᵥ h1_of (H1 p))) =
        (p.1 * p.1ᵀ) *ᵥ qk_of (Xk p) := by
      have hSu' : U'k_safe (Xk p) *ᵥ (H_fun p *ᵥ h1_of (H1 p)) =
          (Gk p * (Gk p)ᵀ) *ᵥ uk_raw (Xk p) := by simpa only [H_fun, hh1_eq] using hSu.symm
      have hih_p : p.1 * p.1ᵀ = wishartQueryDelta (Qk_of (Xk p)) (Rk_of (Xk p)) +
          Vk_of (Xk p) * (Gk p * (Gk p)ᵀ) * (Vk_of (Xk p))ᵀ := ih_eq p hpos
      rw [hSu', hih_p, Matrix.add_mulVec]
      change _ + Vk_of (Xk p) *ᵥ ((Gk p * (Gk p)ᵀ) *ᵥ ((Vk_of (Xk p))ᵀ *ᵥ qk_of (Xk p))) = _
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hrk_eq' : wishartQueryDelta (Qk_of (Xk p)) (Rk_of (Xk p)) *ᵥ qk_of (Xk p) +
        Vk_of (Xk p) *ᵥ (U'k_safe (Xk p) *ᵥ (fun i : Fin r ↦
          if hi : i.val = 0 then h1_of (H1 p) ⬝ᵥ h1_of (H1 p)
          else Real.sqrt (h1_of (H1 p) ⬝ᵥ h1_of (H1 p)) * (C1 p) ⟨i.val - 1, by omega⟩ 0)) =
        (p.1 * p.1ᵀ) *ᵥ qk_of (Xk p) := by rw [hzv_eq]; exact hrk_eq
    dsimp only [Φ, wishartNextHist, Xk1]; rw [adaptiveOrthonormalQueryHist_succ]
    exact congrArg (fun r_vec ↦ ((@Fin.snoc k (fun _ ↦ Fin n → ℝ) (Xk p).1.1 (qk_of (Xk p)),
      @Fin.snoc k (fun _ ↦ Fin n → ℝ) (Xk p).1.2 r_vec), (Xk p).2)) hrk_eq'
  have hae_pos : ∀ᵐ p ∂P, (p.1 * p.1ᵀ).PosDef :=
    Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (le_refl n))
  have hXk1_ind : IndepFun Xk1 Gk1 P :=
    (hGk1_ind_aux.comp hΦ_meas measurable_id).congr
      (hae_pos.mono fun p hp ↦ hΦ_pos p hp) Filter.EventuallyEq.rfl
  exact ⟨hGk1_law, hXk1_ind, fun p hpos ↦
    wishartAdaptiveResidual_step_eq hmn (qStep p.2) (hq_orth p.2) k hk p.1 hpos (ih_eq p hpos)⟩

private lemma wishartAdaptiveResidual_inductive {Ω : Type*} [MeasurableSpace Ω]
    {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω] {m n : ℕ} (hmn : m ≤ n)
    {qStep : Ω → (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : Ω × (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦
        qStep p.1 k p.2.1 p.2.2))
    (hq_orth : ∀ (ω : Ω) (k : Fin m) (qs rs : Fin k → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep ω k qs rs ⬝ᵥ qStep ω k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep ω k qs rs = 0) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let P := (TauCeti.Probability.stdGaussianMatrix n n).prod P_Ω
      let Gk := fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
        wishartAdaptiveResidual (qStep p.2) hmn k hk p.1
      let Xk := fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
        (adaptiveOrthonormalQueryHist (qStep p.2) k hk (p.1 * p.1ᵀ), p.2)
      HasLaw Gk (TauCeti.Probability.stdGaussianMatrix (n - k) (n - k)) P ∧
        IndepFun Xk Gk P ∧
        (∀ p : Matrix (Fin n) (Fin n) ℝ × Ω, (p.1 * p.1ᵀ).PosDef →
          let hist := adaptiveOrthonormalQueryHist (qStep p.2) k hk (p.1 * p.1ᵀ)
          let Qk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.1 j i
          let Rk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.2 j i
          let Vk := wishartComplementFrame (by omega : k ≤ n) Qk
          p.1 * p.1ᵀ = wishartQueryDelta Qk Rk + Vk * (Gk p * (Gk p)ᵀ) * Vkᵀ)
  | 0, hk => by
    intro P Gk Xk
    let Q0 : Matrix (Fin n) (Fin 0) ℝ := Matrix.of fun _ j ↦ Fin.elim0 j
    let V0 : Matrix (Fin n) (Fin (n - 0)) ℝ := wishartComplementFrame (Nat.zero_le n) Q0
    have hQ0 : Q0.IsUnitaryCols := by rw [Matrix.isUnitaryCols_iff]; ext i; exact Fin.elim0 i
    have hV0_proj : V0 * V0ᵀ = 1 := by
      have h := wishartComplementFrame_mul_transpose_eq_one_sub (Nat.zero_le n) hQ0
      have hQ00 : Q0 * Q0ᵀ = 0 := by ext i j; simp [Q0, Matrix.mul_apply]
      rwa [hQ00, sub_zero] at h
    have hG_law : HasLaw (fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦ p.1)
        (TauCeti.Probability.stdGaussianMatrix n n) P :=
      ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
    have hInd_base : IndepFun (Prod.snd : Matrix (Fin n) (Fin n) ℝ × Ω → Ω) Prod.fst P :=
      IndepFun.symm <| by
        rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod,
          measure_univ, one_smul, measure_univ, one_smul]
        exact Measure.map_id
    have hmp : MeasurePreserving (fun M : Matrix (Fin n) (Fin n) ℝ ↦ V0ᵀ * M)
        (TauCeti.Probability.stdGaussianMatrix n n)
        (TauCeti.Probability.stdGaussianMatrix (n - 0) (n - 0)) := by
      simpa using TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix
        (Q := V0ᵀ) (by simpa using hV0_proj)
    have hGk_law : HasLaw Gk (TauCeti.Probability.stdGaussianMatrix (n - 0) (n - 0)) P :=
      hmp.comp_hasLaw hG_law
    have hXk_ind : IndepFun Xk Gk P :=
      hInd_base.comp (measurable_const.prodMk measurable_id) hmp.measurable
    refine ⟨hGk_law, hXk_ind, fun p _ ↦ ?_⟩
    dsimp only [Gk]
    have hQ_eq : (Matrix.of fun (i : Fin n) (j : Fin 0) ↦
        (adaptiveOrthonormalQueryHist (qStep p.2) 0 hk (p.1 * p.1ᵀ)).1 j i) = Q0 :=
      Matrix.ext fun _ j ↦ Fin.elim0 j
    have hR_eq : (Matrix.of fun (i : Fin n) (j : Fin 0) ↦
        (adaptiveOrthonormalQueryHist (qStep p.2) 0 hk (p.1 * p.1ᵀ)).2 j i) = Q0 :=
      Matrix.ext fun _ j ↦ Fin.elim0 j
    rw [hQ_eq, hR_eq, wishartQueryDelta_zero_cols, zero_add]
    change p.1 * p.1ᵀ = V0 * ((V0ᵀ * p.1) * (V0ᵀ * p.1)ᵀ) * V0ᵀ
    calc p.1 * p.1ᵀ = (V0 * V0ᵀ) * (p.1 * p.1ᵀ) * (V0 * V0ᵀ) := by rw [hV0_proj]; simp
      _ = V0 * ((V0ᵀ * p.1) * (V0ᵀ * p.1)ᵀ) * V0ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
  | k + 1, hk => by
    obtain ⟨ih_law, ih_ind, ih_eq⟩ := wishartAdaptiveResidual_inductive (P_Ω := P_Ω)
      hmn hq_meas hq_orth k (Nat.le_of_succ_le hk)
    exact wishartAdaptiveResidual_step hmn hq_meas hq_orth k hk ih_law ih_ind ih_eq

/-- **Randomized adaptive Wishart query decomposition**: for any auxiliary probability space
`(Ω, P_Ω)`, `m ≤ n`, and jointly measurable orthonormal-preserving adaptive query rule `qStep`,
under the product measure `(stdGaussianMatrix n n).prod P_Ω`, the explicit residual matrix
`G_hat_rand (G, ω) = wishartAdaptiveResidual (qStep ω) hmn m (le_refl m) G` has law
`stdGaussianMatrix (n - m) (n - m)`, is independent of `(Q(G Gᵀ, ω), R(G Gᵀ, ω), ω)`, and
almost surely decomposes `G * Gᵀ = Δ(Q, R) + V(Q) * (G_hat_rand * G_hat_randᵀ) * V(Q)ᵀ`. -/
theorem wishart_adaptive_query_decomp_randomized {Ω : Type*} [MeasurableSpace Ω]
    {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω] {m n : ℕ} (hmn : m ≤ n)
    {qStep : Ω → (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : Ω × (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦
        qStep p.1 k p.2.1 p.2.2))
    (hq_orth : ∀ (ω : Ω) (k : Fin m) (qs rs : Fin k → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep ω k qs rs ⬝ᵥ qStep ω k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep ω k qs rs = 0) :
    let P := (TauCeti.Probability.stdGaussianMatrix n n).prod P_Ω
    let G_hat_rand := fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
      wishartAdaptiveResidual (qStep p.2) hmn m (le_refl m) p.1
    Measurable G_hat_rand ∧
      (∀ Q : Matrix (Fin n) (Fin m) ℝ, (wishartComplementFrame hmn Q).IsUnitaryCols) ∧
      HasLaw G_hat_rand (TauCeti.Probability.stdGaussianMatrix (n - m) (n - m)) P ∧
      IndepFun (fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
        (adaptiveOrthonormalQ (qStep p.2) (p.1 * p.1ᵀ),
          adaptiveOrthonormalR (qStep p.2) (p.1 * p.1ᵀ), p.2))
        G_hat_rand P ∧
      ∀ᵐ p ∂P,
        let Q := adaptiveOrthonormalQ (qStep p.2) (p.1 * p.1ᵀ)
        let R := adaptiveOrthonormalR (qStep p.2) (p.1 * p.1ᵀ)
        let V := wishartComplementFrame hmn Q
        p.1 * p.1ᵀ = wishartQueryDelta Q R + V * (G_hat_rand p * (G_hat_rand p)ᵀ) * Vᵀ := by
  intro P G_hat_rand
  obtain ⟨hG_law, hInd_hist, h_pos⟩ :=
    wishartAdaptiveResidual_inductive (P_Ω := P_Ω) hmn hq_meas hq_orth m (le_refl m)
  have hG_meas : Measurable G_hat_rand :=
    (measurable_wishartAdaptiveResidual hmn hq_meas (le_refl m)).comp measurable_swap
  let proj : ((Fin m → Fin n → ℝ) × (Fin m → Fin n → ℝ)) × Ω →
      Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Ω :=
    fun z ↦ (Matrix.of (fun i j ↦ z.1.1 j i), Matrix.of (fun i j ↦ z.1.2 j i), z.2)
  have hproj_meas : Measurable proj :=
    (measurable_colsToMatrix (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_colsToMatrix (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hInd : IndepFun (fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
      (adaptiveOrthonormalQ (qStep p.2) (p.1 * p.1ᵀ),
        adaptiveOrthonormalR (qStep p.2) (p.1 * p.1ᵀ), p.2)) G_hat_rand P :=
    hInd_hist.comp hproj_meas measurable_id
  have hae_pos : ∀ᵐ p ∂P, (p.1 * p.1ᵀ).PosDef :=
    Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (le_refl n))
  have hae_eq : ∀ᵐ p ∂P,
      let Q := adaptiveOrthonormalQ (qStep p.2) (p.1 * p.1ᵀ)
      let R := adaptiveOrthonormalR (qStep p.2) (p.1 * p.1ᵀ)
      let V := wishartComplementFrame hmn Q
      p.1 * p.1ᵀ = wishartQueryDelta Q R + V * (G_hat_rand p * (G_hat_rand p)ᵀ) * Vᵀ :=
    hae_pos.mono fun p hp ↦ h_pos p hp
  exact ⟨hG_meas, fun Q ↦ isUnitaryCols_wishartComplementFrame hmn Q, hG_law, hInd, hae_eq⟩

/-- **Adaptive Wishart query decomposition (Braverman–Hazan–Simchowitz, Lemma 13)**: for `m ≤ n`
and any measurable orthonormal-preserving adaptive query rule `qStep`, under
`G ~ stdGaussianMatrix n n`, `G_hat := wishartAdaptiveResidual qStep hmn m (le_refl m)` has law
`stdGaussianMatrix (n - m) (n - m)`, is independent of `(Q(G Gᵀ), R(G Gᵀ))`, and satisfies
`G * Gᵀ = Δ(Q, R) + V(Q) * (G_hat * G_hatᵀ) * V(Q)ᵀ` almost surely. -/
theorem wishart_adaptive_query_decomp {m n : ℕ} (hmn : m ≤ n)
    {qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦ qStep k p.1 p.2))
    (hq_orth : ∀ (k : Fin m) (qs rs : Fin k → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep k qs rs ⬝ᵥ qStep k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep k qs rs = 0) :
    let G_hat := wishartAdaptiveResidual qStep hmn m (le_refl m)
    Measurable G_hat ∧
      (∀ Q, (wishartComplementFrame hmn Q).IsUnitaryCols) ∧
      HasLaw G_hat (TauCeti.Probability.stdGaussianMatrix (n - m) (n - m))
        (TauCeti.Probability.stdGaussianMatrix n n) ∧
      IndepFun (fun G ↦ (adaptiveOrthonormalQ qStep (G * Gᵀ),
        adaptiveOrthonormalR qStep (G * Gᵀ))) G_hat
        (TauCeti.Probability.stdGaussianMatrix n n) ∧
      ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n n),
        let Q := adaptiveOrthonormalQ qStep (G * Gᵀ)
        let R := adaptiveOrthonormalR qStep (G * Gᵀ)
        let V := wishartComplementFrame hmn Q
        G * Gᵀ = wishartQueryDelta Q R + V * (G_hat G * (G_hat G)ᵀ) * Vᵀ := by
  intro G_hat
  let qStepU : Unit → (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ :=
    fun _ ↦ qStep
  have hqU_meas : ∀ k : Fin m,
      Measurable (fun p : Unit × (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦
        qStepU p.1 k p.2.1 p.2.2) := fun k ↦ (hq_meas k).comp measurable_snd
  obtain ⟨hGrand_meas, hV_orth, hGrand_law, hGrand_ind, hGrand_ae⟩ :=
    wishart_adaptive_query_decomp_randomized (P_Ω := Measure.dirac ()) hmn hqU_meas
      (fun _ ↦ hq_orth)
  let ι : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ × Unit := fun G ↦ (G, ())
  have hι_mp : MeasurePreserving ι (TauCeti.Probability.stdGaussianMatrix n n)
      ((TauCeti.Probability.stdGaussianMatrix n n).prod (Measure.dirac ())) := by
    refine ⟨measurable_id.prodMk measurable_const, ?_⟩
    rw [Measure.prod_dirac]
  have hG_meas : Measurable G_hat :=
    hGrand_meas.comp (measurable_id.prodMk (measurable_const (a := ())))
  have hG_law : HasLaw G_hat (TauCeti.Probability.stdGaussianMatrix (n - m) (n - m))
      (TauCeti.Probability.stdGaussianMatrix n n) :=
    hGrand_law.comp hι_mp.hasLaw
  have hInd : IndepFun (fun G ↦ (adaptiveOrthonormalQ qStep (G * Gᵀ),
      adaptiveOrthonormalR qStep (G * Gᵀ))) G_hat
      (TauCeti.Probability.stdGaussianMatrix n n) := by
    let projU : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Unit →
        Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ := fun z ↦ (z.1, z.2.1)
    have hprojU_meas : Measurable projU :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hInd1 := hGrand_ind.comp hprojU_meas measurable_id
    let QR : Matrix (Fin n) (Fin n) ℝ →
        Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ :=
      fun G ↦ (adaptiveOrthonormalQ qStep (G * Gᵀ), adaptiveOrthonormalR qStep (G * Gᵀ))
    have hQR_meas : Measurable QR := by
      have hA : Measurable (fun G : Matrix (Fin n) (Fin n) ℝ ↦ G * Gᵀ) :=
        TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_transpose)
      exact ((measurable_adaptiveOrthonormalQ hq_meas).comp hA).prodMk
        ((measurable_adaptiveOrthonormalR hq_meas).comp hA)
    rw [indepFun_iff_map_prod_eq_prod_map_map hQR_meas.aemeasurable hG_meas.aemeasurable]
    have hpair_fst : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Unit ↦
        (QR p.1, G_hat p.1)) :=
      (hQR_meas.comp measurable_fst).prodMk (hG_meas.comp measurable_fst)
    have hcomp1 : (fun G ↦ (QR G, G_hat G)) =
        (fun p : Matrix (Fin n) (Fin n) ℝ × Unit ↦ (QR p.1, G_hat p.1)) ∘ ι := rfl
    rw [hcomp1, ← Measure.map_map hpair_fst hι_mp.measurable, hι_mp.map_eq]
    have hjoint := hInd1.map_prod_eq_prod_map_map
      ((hQR_meas.comp measurable_fst).aemeasurable) hGrand_meas.aemeasurable
    change ((TauCeti.Probability.stdGaussianMatrix n n).prod (Measure.dirac ())).map
        (fun p : Matrix (Fin n) (Fin n) ℝ × Unit ↦ (QR p.1, G_hat p.1)) =
      (((TauCeti.Probability.stdGaussianMatrix n n).prod (Measure.dirac ())).map
          (QR ∘ Prod.fst)).prod
        (((TauCeti.Probability.stdGaussianMatrix n n).prod (Measure.dirac ())).map
          (G_hat ∘ Prod.fst)) at hjoint
    rw [hjoint]
    congr 1
    · rw [← Measure.map_map hQR_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    · rw [← Measure.map_map hG_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hae : ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n n),
      let Q := adaptiveOrthonormalQ qStep (G * Gᵀ)
      let R := adaptiveOrthonormalR qStep (G * Gᵀ)
      let V := wishartComplementFrame hmn Q
      G * Gᵀ = wishartQueryDelta Q R + V * (G_hat G * (G_hat G)ᵀ) * Vᵀ :=
    hι_mp.quasiMeasurePreserving.ae hGrand_ae
  exact ⟨hG_meas, hV_orth, hG_law, hInd, hae⟩

/-- **General `HasLaw` adaptive Wishart query decomposition**: transfers
`wishart_adaptive_query_decomp` to any random matrix `G : Ω → Matrix (Fin n) (Fin n) ℝ` with
`HasLaw G (stdGaussianMatrix n n) P`. -/
theorem wishart_adaptive_query_decomp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hmn : m ≤ n)
    {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hG : HasLaw G (TauCeti.Probability.stdGaussianMatrix n n) P)
    {qStep : (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦ qStep k p.1 p.2))
    (hq_orth : ∀ (k : Fin m) (qs rs : Fin k → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep k qs rs ⬝ᵥ qStep k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep k qs rs = 0) :
    let G_hat := fun ω ↦ wishartAdaptiveResidual qStep hmn m (le_refl m) (G ω)
    (∀ Q, (wishartComplementFrame hmn Q).IsUnitaryCols) ∧
      HasLaw G_hat (TauCeti.Probability.stdGaussianMatrix (n - m) (n - m)) P ∧
      IndepFun (fun ω ↦ (adaptiveOrthonormalQ qStep (G ω * (G ω)ᵀ),
        adaptiveOrthonormalR qStep (G ω * (G ω)ᵀ))) G_hat P ∧
      ∀ᵐ ω ∂P,
        let Q := adaptiveOrthonormalQ qStep (G ω * (G ω)ᵀ)
        let R := adaptiveOrthonormalR qStep (G ω * (G ω)ᵀ)
        let V := wishartComplementFrame hmn Q
        G ω * (G ω)ᵀ = wishartQueryDelta Q R + V * (G_hat ω * (G_hat ω)ᵀ) * Vᵀ := by
  intro G_hat
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  obtain ⟨hĜ_meas, hV_orth, hĜ_law, hĜ_ind, hĜ_ae⟩ :=
    wishart_adaptive_query_decomp hmn hq_meas hq_orth
  let QR : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ :=
    fun M ↦ (adaptiveOrthonormalQ qStep (M * Mᵀ), adaptiveOrthonormalR qStep (M * Mᵀ))
  have hQR_meas : Measurable QR := by
    have hA : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M * Mᵀ) :=
      TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_transpose)
    exact ((measurable_adaptiveOrthonormalQ hq_meas).comp hA).prodMk
      ((measurable_adaptiveOrthonormalR hq_meas).comp hA)
  have hInd : IndepFun (fun ω ↦ QR (G ω)) G_hat P := by
    let ĝ := wishartAdaptiveResidual qStep hmn m (le_refl m)
    have hĝ_meas : Measurable ĝ := hĜ_meas
    change IndepFun (QR ∘ G) (ĝ ∘ G) P
    have hmap {γ : Type} [MeasurableSpace γ] (f : Matrix (Fin n) (Fin n) ℝ → γ)
        (hf : Measurable f) :
        P.map (f ∘ G) = (TauCeti.Probability.stdGaussianMatrix n n).map f :=
      (AEMeasurable.map_map_of_aemeasurable (hG.map_eq ▸ hf.aemeasurable)
        hG.aemeasurable).symm.trans (by rw [hG.map_eq])
    have h1 : P.map (fun ω ↦ ((QR ∘ G) ω, (ĝ ∘ G) ω)) =
        (TauCeti.Probability.stdGaussianMatrix n n).map (fun M ↦ (QR M, ĝ M)) :=
      hmap (fun M ↦ (QR M, ĝ M)) (hQR_meas.prodMk hĝ_meas)
    rw [indepFun_iff_map_prod_eq_prod_map_map (hQR_meas.comp_aemeasurable hG.aemeasurable)
      (hĝ_meas.comp_aemeasurable hG.aemeasurable), h1, hmap QR hQR_meas, hmap ĝ hĝ_meas]
    exact hĜ_ind.map_prod_eq_prod_map_map hQR_meas.aemeasurable hĝ_meas.aemeasurable
  exact ⟨hV_orth, hĜ_law.comp hG, hInd,
    ae_of_ae_map hG.aemeasurable (by rw [hG.map_eq]; exact hĜ_ae)⟩

/-- Non-vacuity witness at `n = 2, m = 1` with constant query `e₀ = ![1, 0]`: instantiates the
hypotheses and conclusions of `wishart_adaptive_query_decomp`. -/
theorem exists_wishart_adaptive_query_decomp_fin_two_witness :
    ∃ (qStep : (k : Fin 1) → (Fin k → Fin 2 → ℝ) → (Fin k → Fin 2 → ℝ) → Fin 2 → ℝ),
      (∀ k : Fin 1,
        Measurable (fun p : (Fin k → Fin 2 → ℝ) × (Fin k → Fin 2 → ℝ) ↦ qStep k p.1 p.2)) ∧
      (∀ (k : Fin 1) (qs rs : Fin k → Fin 2 → ℝ),
        (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
        qStep k qs rs ⬝ᵥ qStep k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep k qs rs = 0) ∧
      (let G_hat := wishartAdaptiveResidual qStep (by decide : 1 ≤ 2) 1 (le_refl 1)
       HasLaw G_hat (TauCeti.Probability.stdGaussianMatrix (2 - 1) (2 - 1))
         (TauCeti.Probability.stdGaussianMatrix 2 2) ∧
       IndepFun (fun G ↦ (adaptiveOrthonormalQ qStep (G * Gᵀ),
         adaptiveOrthonormalR qStep (G * Gᵀ))) G_hat
         (TauCeti.Probability.stdGaussianMatrix 2 2) ∧
       ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix 2 2),
         let Q := adaptiveOrthonormalQ qStep (G * Gᵀ)
         let R := adaptiveOrthonormalR qStep (G * Gᵀ)
         let V := wishartComplementFrame (by decide : 1 ≤ 2) Q
         G * Gᵀ = wishartQueryDelta Q R + V * (G_hat G * (G_hat G)ᵀ) * Vᵀ) := by
  let qStep : (k : Fin 1) → (Fin k → Fin 2 → ℝ) → (Fin k → Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun _ _ _ ↦ ![1, 0]
  have hq_meas : ∀ k : Fin 1,
      Measurable (fun p : (Fin k → Fin 2 → ℝ) × (Fin k → Fin 2 → ℝ) ↦ qStep k p.1 p.2) :=
    fun _ ↦ measurable_const
  have hq_orth : ∀ (k : Fin 1) (qs rs : Fin k → Fin 2 → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep k qs rs ⬝ᵥ qStep k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep k qs rs = 0 := fun k qs _ _ _ ↦ by
    fin_cases k; refine ⟨?_, fun j ↦ Fin.elim0 j⟩; simp [qStep, dotProduct]
  obtain ⟨_, _, hlaw, hInd, hae⟩ :=
    wishart_adaptive_query_decomp (by decide : 1 ≤ 2) hq_meas hq_orth
  exact ⟨qStep, hq_meas, hq_orth, hlaw, hInd, hae⟩

/-- Boundary counterexample at `n = 2, m = 1`: when the query rule fails orthonormality
(`q₀ = 0`), no residual matrix `G_hat` can satisfy the adaptive Wishart decomposition at any `G`
with `(G * Gᵀ).PosDef` (e.g. `G = 1`). -/
theorem exists_wishart_adaptive_query_counterexample_zero_query :
    let qStep_bad : (k : Fin 1) → (Fin k → Fin 2 → ℝ) → (Fin k → Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun _ _ _ ↦ 0
    ∀ (G : Matrix (Fin 2) (Fin 2) ℝ), (G * Gᵀ).PosDef →
      ∀ (G_hat : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin (2 - 1)) (Fin (2 - 1)) ℝ),
        let Q := adaptiveOrthonormalQ qStep_bad (G * Gᵀ)
        let R := adaptiveOrthonormalR qStep_bad (G * Gᵀ)
        let V := wishartComplementFrame (by decide : 1 ≤ 2) Q
        G * Gᵀ ≠ wishartQueryDelta Q R + V * (G_hat G * (G_hat G)ᵀ) * Vᵀ := by
  intro qStep_bad G hpos G_hat Q R V h_eq
  have hR0 : R = 0 := by
    ext i j; fin_cases j
    change (adaptiveOrthonormalQueryHist qStep_bad (0 + 1) (le_refl 1) (G * Gᵀ)).2
      (Fin.last 0) i = 0
    rw [adaptiveOrthonormalQueryHist_succ]; dsimp only; rw [Fin.snoc_last]; simp [qStep_bad]
  have hΔ0 : wishartQueryDelta Q R = 0 := by simp [wishartQueryDelta, hR0]
  have hV_sq : (V 0 0) ^ 2 + (V 1 0) ^ 2 = 1 := by
    have h := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp
      (isUnitaryCols_wishartComplementFrame (by decide : 1 ≤ 2) Q)) 0) 0
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
      ← sq] using h
  let w : Fin 2 → ℝ := ![-V 1 0, V 0 0]
  have hw0 : w ≠ 0 := fun hw ↦ by
    have h0 : -V 1 0 = 0 := by simpa [w] using congrFun hw 0
    have h1 : V 0 0 = 0 := by simpa [w] using congrFun hw 1
    nlinarith [hV_sq]
  have hVw : Vᵀ *ᵥ w = 0 := by
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w]; ring
  have hquad0 : w ⬝ᵥ ((wishartQueryDelta Q R + V * (G_hat G * (G_hat G)ᵀ) * Vᵀ) *ᵥ w) = 0 := by
    rw [hΔ0, zero_add, ← Matrix.mulVec_mulVec, hVw, Matrix.mulVec_zero, dotProduct_zero]
  have hquad_pos : 0 < w ⬝ᵥ ((G * Gᵀ) *ᵥ w) := by
    simpa [star_trivial] using hpos.dotProduct_mulVec_pos hw0
  rw [h_eq, hquad0] at hquad_pos; exact lt_irrefl 0 hquad_pos

end AdaptiveWishartScheme

end ProbabilityTheory
