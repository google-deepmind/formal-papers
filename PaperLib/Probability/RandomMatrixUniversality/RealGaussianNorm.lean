module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.RandomMatrixUniversality.SpectralEdgeBound
import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Macroscopic Operator-Norm Bounds for Real Symmetric Gaussian Variance-Profile Matrices

Under standard Lean axioms, this module establishes superpolynomial macroscopic Euclidean
operator-norm upper tail bounds, Borel--Cantelli almost-sure asymptotic upper bounds, and
second-moment and tail sharpness bounds for real symmetric Gaussian random matrices with general
variance profiles:

1. **Canonical real symmetric Gaussian profile matrices (`realGaussianProfileMatrix`)**:
   built from standard independent real Gaussians under `gaussianMatrixMeasure N`. For symmetric
   nonnegative `a` with `a i j ≤ c₂ / N` and `∑ j, a i j ≤ ρ + c₃ / N`, a `2N × 2N` reservoir
   completion, symmetrization, and `exists_N0_spectral_edge_bound` yield
   `P(2 √ρ + δ < ‖realGaussianProfileMatrix (a N) g‖) ≤ N⁻ᴰ` eventually (`ρ ≥ 0`, `δ > 0`).
2. **General probability-space ensembles**: distributional transfer
   (`map_eq_map_realGaussianProfileMatrix`) gives the tail bound
   (`measure_l2_opNorm_gt_le_inv_pow_of_hasLaw_realSymmGaussian`) and Borel--Cantelli gives the
   almost-sure bound `∀ᵐ ω ∂P, ∀ᶠ N in atTop, ‖H N ω‖ ≤ 2 √ρ + δ`
   (`ae_eventually_l2_opNorm_le_of_hasLaw_realSymmGaussian`).
3. **Base cases and sharpness**: zero variance profile (`realGaussianProfileMatrix_zero`,
   `l2_opNorm_realGaussianProfileMatrix_zero`), `1 × 1` Gaussian upper-tail positivity
   (`exists_pos_measure_l2_opNorm_gt_one_by_one`), and the second-moment Frobenius lower bound
   (`integral_l2_opNorm_sq_realGaussianProfileMatrix_ge`) with anti-concentration below `√ρ`
   (`measure_l2_opNorm_le_lt_one_realGaussianProfileMatrix`).

## Main declarations

* `ProbabilityTheory.realGaussianProfileMatrix`, `realGaussianProfileMatrix_def`,
  `realGaussianProfileMatrix_apply_self`, `realGaussianProfileMatrix_apply_of_lt`,
  `realGaussianProfileMatrix_apply_of_gt`, `isSymm_realGaussianProfileMatrix`,
  `measurable_realGaussianProfileMatrix`, `realGaussianProfileMatrix_zero`,
  `l2_opNorm_realGaussianProfileMatrix_zero`, `map_eq_map_realGaussianProfileMatrix`.
* `ProbabilityTheory.measure_l2_opNorm_gt_le_inv_pow_realGaussianProfileMatrix`,
  `ProbabilityTheory.measure_l2_opNorm_gt_le_inv_pow_of_hasLaw_realSymmGaussian`,
  `ProbabilityTheory.ae_eventually_l2_opNorm_le_of_hasLaw_realSymmGaussian`.
* `ProbabilityTheory.exists_pos_measure_l2_opNorm_gt_one_by_one`,
  `ProbabilityTheory.integral_l2_opNorm_sq_realGaussianProfileMatrix_ge`,
  `ProbabilityTheory.measure_l2_opNorm_le_lt_one_realGaussianProfileMatrix`.

## References

* Maxime Clenet, François Massol, Jamal Najim, *Impact of a block structure on the
  Lotka-Volterra model*, arXiv:2311.09470 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Real symmetric Gaussian profile matrices -/

section RealGaussianProfileMatrix

/-- Real symmetric Gaussian matrix with variance profile `a : Fin N → Fin N → ℝ` built from a
real array `g : Fin N × Fin N → ℝ`. -/
def realGaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ) (g : Fin N × Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.sqrt (a i i) * g (i, i)
    else if i < j then Real.sqrt (a i j) * g (i, j)
    else Real.sqrt (a j i) * g (j, i)

/-- Definitional expansion of `ProbabilityTheory.realGaussianProfileMatrix`. -/
theorem realGaussianProfileMatrix_def {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) :
    realGaussianProfileMatrix a g = Matrix.of fun i j ↦
      if i = j then Real.sqrt (a i i) * g (i, i)
      else if i < j then Real.sqrt (a i j) * g (i, j)
      else Real.sqrt (a j i) * g (j, i) := (rfl)

@[simp] theorem realGaussianProfileMatrix_apply_self {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) (i : Fin N) :
    realGaussianProfileMatrix a g i i = Real.sqrt (a i i) * g (i, i) := by
  simp [realGaussianProfileMatrix_def]

@[simp] theorem realGaussianProfileMatrix_apply_of_lt {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) {i j : Fin N} (h : i < j) :
    realGaussianProfileMatrix a g i j = Real.sqrt (a i j) * g (i, j) := by
  simp [realGaussianProfileMatrix_def, h.ne, h]

@[simp] theorem realGaussianProfileMatrix_apply_of_gt {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) {i j : Fin N} (h : j < i) :
    realGaussianProfileMatrix a g i j = Real.sqrt (a j i) * g (j, i) := by
  simp [realGaussianProfileMatrix_def, h.ne', h.not_gt]

/-- `realGaussianProfileMatrix a g` is symmetric for every variance profile `a` and array `g`. -/
theorem isSymm_realGaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) : (realGaussianProfileMatrix a g).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h <;> [simp [h]; simp; simp [h]]

/-- `realGaussianProfileMatrix a` is measurable as a function into real `N × N` matrices. -/
@[fun_prop] theorem measurable_realGaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ) :
    Measurable (realGaussianProfileMatrix a) :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp_rw [realGaussianProfileMatrix_apply_of_lt a _ h]; fun_prop
    · simp_rw [realGaussianProfileMatrix_apply_self]; fun_prop
    · simp_rw [realGaussianProfileMatrix_apply_of_gt a _ h]; fun_prop

/-- With the zero variance profile, `realGaussianProfileMatrix` is identically zero. -/
@[simp] theorem realGaussianProfileMatrix_zero {N : ℕ} (g : Fin N × Fin N → ℝ) :
    realGaussianProfileMatrix (fun _ _ : Fin N ↦ (0 : ℝ)) g = 0 := by
  ext i j; rcases lt_trichotomy i j with h | rfl | h <;> [simp [h]; simp; simp [h]]

/-- With the zero variance profile, the Euclidean operator norm vanishes identically. -/
theorem l2_opNorm_realGaussianProfileMatrix_zero {N : ℕ} (g : Fin N × Fin N → ℝ) :
    ‖realGaussianProfileMatrix (fun _ _ : Fin N ↦ (0 : ℝ)) g‖ = 0 := by simp

end RealGaussianProfileMatrix
/-! ### Section 2: Deterministic operator-norm, block-embedding, and symmetrization helpers -/
section DeterministicHelpers

private def finTwoMulEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  (finSumFinEquiv (m := N) (n := N)).trans (finCongr (Nat.two_mul N).symm)

private lemma finTwoMulEquiv_inl {N : ℕ} (i : Fin N) :
    finTwoMulEquiv N (Sum.inl i) = ⟨i.val, by omega⟩ :=
  Fin.ext (by simp [finTwoMulEquiv, finSumFinEquiv_apply_left])

private lemma finTwoMulEquiv_inr {N : ℕ} (j : Fin N) :
    finTwoMulEquiv N (Sum.inr j) = ⟨N + j.val, by omega⟩ :=
  Fin.ext (by simp [finTwoMulEquiv, finSumFinEquiv_apply_right]; omega)

private lemma measurable_matrix_add {α m n : Type*} [MeasurableSpace α]
    {f g : α → Matrix m n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x + g x) :=
  Matrix.measurable_iff.mpr fun _ _ ↦
    (Matrix.measurable_apply.comp hf).add (Matrix.measurable_apply.comp hg)

private lemma aemeasurable_matrix_of_entry {α m n β : Type*} [MeasurableSpace α]
    [Countable m] [Countable n] [MeasurableSpace β] {μ : Measure α} {f : α → Matrix m n β}
    (hf : ∀ i j, AEMeasurable (fun x ↦ f x i j) μ) : AEMeasurable f μ :=
  (Matrix.measurable_iff.mpr fun i j ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hf i j)

private lemma l2_opNorm_le_map_ofReal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A‖ ≤ ‖A.map Complex.ofReal‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A.map Complex.ofReal)) fun x ↦ ?_
  let xc : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun j ↦ (x.ofLp j : ℂ))
  have hxc_norm : ‖xc‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [xc]
  have hmul : ‖A.toEuclideanLin x‖ = ‖(A.map Complex.ofReal).toEuclideanLin xc‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((A.map Complex.ofReal).toEuclideanLin xc).ofLp i =
        ((A.toEuclideanLin x).ofLp i : ℂ) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, xc]
    rw [hcoord, Complex.norm_real]
  calc ‖(A.toEuclideanLin.toContinuousLinearMap) x‖
      = ‖(A.map Complex.ofReal).toEuclideanLin xc‖ := hmul
    _ ≤ ‖A.map Complex.ofReal‖ * ‖xc‖ := (A.map Complex.ofReal).l2_opNorm_mulVec xc
    _ = ‖A.map Complex.ofReal‖ * ‖x‖ := by rw [hxc_norm]

private def padTopLeft {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun u v ↦
    if hu : u.val < N then if hv : v.val < N then A ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0 else 0

private lemma padTopLeft_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (padTopLeft A).IsSymm := by
  ext u v; rw [Matrix.transpose_apply]; dsimp only [padTopLeft, Matrix.of_apply]
  split_ifs with hv hu
  · exact congr_fun (congr_fun hA ⟨u.val, hu⟩) ⟨v.val, hv⟩
  all_goals rfl

private lemma l2_opNorm_le_padTopLeft {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A‖ ≤ ‖padTopLeft A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (padTopLeft A)) fun x ↦ ?_
  let xExt : EuclideanSpace ℝ (Fin (2 * N)) :=
    WithLp.toLp 2 (fun u : Fin (2 * N) ↦ if hu : u.val < N then x.ofLp ⟨u.val, hu⟩ else 0)
  have hxExt_norm : ‖xExt‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Fintype.sum_equiv (finTwoMulEquiv N) _ _ fun _ ↦ rfl, Fintype.sum_sum_type]
    have hL : ∑ i : Fin N, ‖xExt.ofLp (finTwoMulEquiv N (Sum.inl i))‖ ^ 2 =
        ∑ i : Fin N, ‖x.ofLp i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
      rw [finTwoMulEquiv_inl]; simp [xExt, i.isLt]
    have hR : ∑ j : Fin N, ‖xExt.ofLp (finTwoMulEquiv N (Sum.inr j))‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [finTwoMulEquiv_inr]; simp [xExt, show ¬ (N + j.val < N) by omega]
    rw [hL, hR, add_zero]
  have hmul : ‖A.toEuclideanLin x‖ ≤ ‖(padTopLeft A).toEuclideanLin xExt‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Fintype.sum_equiv (finTwoMulEquiv N) _ _ fun _ ↦ rfl, Fintype.sum_sum_type]
    have hL : ∑ i : Fin N,
        ‖((padTopLeft A).toEuclideanLin xExt).ofLp (finTwoMulEquiv N (Sum.inl i))‖ ^ 2 =
        ∑ i : Fin N, ‖(A.toEuclideanLin x).ofLp i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [← Fintype.sum_equiv (finTwoMulEquiv N) _ _ fun _ ↦ rfl, Fintype.sum_sum_type]
      have hleft : ∑ j : Fin N,
          padTopLeft A (finTwoMulEquiv N (Sum.inl i)) (finTwoMulEquiv N (Sum.inl j)) *
            xExt.ofLp (finTwoMulEquiv N (Sum.inl j)) =
          ∑ j : Fin N, A i j * x.ofLp j := Finset.sum_congr rfl fun j _ ↦ by
        rw [finTwoMulEquiv_inl, finTwoMulEquiv_inl]; simp [padTopLeft, xExt, i.isLt, j.isLt]
      have hright : ∑ j : Fin N,
          padTopLeft A (finTwoMulEquiv N (Sum.inl i)) (finTwoMulEquiv N (Sum.inr j)) *
            xExt.ofLp (finTwoMulEquiv N (Sum.inr j)) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rw [finTwoMulEquiv_inr]; simp [xExt, show ¬ (N + j.val < N) by omega]
      rw [hleft, hright, add_zero]
    rw [hL]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ‖(A.toEuclideanLin.toContinuousLinearMap) x‖
      ≤ ‖(padTopLeft A).toEuclideanLin xExt‖ := hmul
    _ ≤ ‖padTopLeft A‖ * ‖xExt‖ := (padTopLeft A).l2_opNorm_mulVec xExt
    _ = ‖padTopLeft A‖ * ‖x‖ := by rw [hxExt_norm]

private lemma exists_abs_eigenvalues₀_gt_of_l2_opNorm_gt {M : ℕ} (hM : 0 < M)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) {R : ℝ} (hR : R < ‖A‖) :
    ∃ k : Fin (Fintype.card (Fin M)), R < |hA.eigenvalues₀ k| := by
  by_contra hno; push Not at hno
  have hR_nn : 0 ≤ R :=
    (abs_nonneg _).trans (hno ⟨0, by rw [Fintype.card_fin]; exact hM⟩)
  have hnorm_le : ‖A‖ ≤ R := by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg hR_nn).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
    have he : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [he]; exact hno (e.symm i)
  linarith

private lemma measurePreserving_neg_gaussianMatrixMeasure (M : ℕ) :
    MeasurePreserving (fun g : Fin M × Fin M → ℝ ↦ -g)
      (gaussianMatrixMeasure M) (gaussianMatrixMeasure M) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianMatrixMeasure_def]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin M × Fin M ↦ gaussianReal 0 1)
    (f := fun _ (x : ℝ) ↦ -x) (fun _ ↦ by fun_prop)
  simpa [gaussianReal_map_neg, Pi.neg_def] using hpi

private lemma realGaussianProfileMatrix_neg {M : ℕ} (b : Fin M → Fin M → ℝ)
    (g : Fin M × Fin M → ℝ) :
    realGaussianProfileMatrix b (-g) = -realGaussianProfileMatrix b g := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

private lemma measure_l2_opNorm_gt_le_two_mul_add_gaussian {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hX : Measurable X)
    (b : Fin (2 * N) → Fin (2 * N) → ℝ) (R : ℝ) :
    P {ω | R < ‖X ω‖} ≤
      2 * (P.prod (gaussianMatrixMeasure (2 * N)))
        {q | R < ‖X q.1 + realGaussianProfileMatrix b q.2‖} := by
  let μ := gaussianMatrixMeasure (2 * N)
  let Y := realGaussianProfileMatrix b
  have hY : Measurable Y := measurable_realGaussianProfileMatrix b
  let Eplus : Set (Ω × (Fin (2 * N) × Fin (2 * N) → ℝ)) := {q | R < ‖X q.1 + Y q.2‖}
  let Eminus : Set (Ω × (Fin (2 * N) × Fin (2 * N) → ℝ)) := {q | R < ‖X q.1 - Y q.2‖}
  have hsub : {ω | R < ‖X ω‖} ×ˢ (univ : Set (Fin (2 * N) × Fin (2 * N) → ℝ)) ⊆
      Eplus ∪ Eminus := by
    rintro ⟨ω, g⟩ ⟨hω, _⟩
    change R < ‖X ω‖ at hω
    by_contra hnot; rw [mem_union, not_or] at hnot
    change ¬ R < ‖X ω + Y g‖ ∧ ¬ R < ‖X ω - Y g‖ at hnot
    have htri : 2 * ‖X ω‖ ≤ ‖X ω + Y g‖ + ‖X ω - Y g‖ := by
      have h2X : (2 : ℝ) • X ω = (X ω + Y g) + (X ω - Y g) := by rw [two_smul]; abel
      have hle := norm_add_le (X ω + Y g) (X ω - Y g)
      rwa [← h2X, norm_smul, Real.norm_of_nonneg zero_le_two] at hle
    linarith [not_lt.mp hnot.1, not_lt.mp hnot.2]
  have hneg_eq : (P.prod μ) Eminus = (P.prod μ) Eplus := by
    have hmp : MeasurePreserving (Prod.map id (fun g : Fin (2 * N) × Fin (2 * N) → ℝ ↦ -g))
        (P.prod μ) (P.prod μ) :=
      (MeasurePreserving.id P).prod (measurePreserving_neg_gaussianMatrixMeasure (2 * N))
    have hmeas_Eplus : MeasurableSet Eplus :=
      measurableSet_lt measurable_const (continuous_norm.measurable.comp
        (measurable_matrix_add (hX.comp measurable_fst) (hY.comp measurable_snd)))
    have hpre : (Prod.map id (fun g : Fin (2 * N) × Fin (2 * N) → ℝ ↦ -g)) ⁻¹' Eplus = Eminus := by
      ext ⟨ω, g⟩
      change R < ‖X ω + realGaussianProfileMatrix b (-g)‖ ↔
        R < ‖X ω - realGaussianProfileMatrix b g‖
      rw [realGaussianProfileMatrix_neg, sub_eq_add_neg]
    rw [← hpre, hmp.measure_preimage hmeas_Eplus.nullMeasurableSet]
  calc P {ω | R < ‖X ω‖}
      = (P.prod μ) ({ω | R < ‖X ω‖} ×ˢ (univ : Set (Fin (2 * N) × Fin (2 * N) → ℝ))) := by
          rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ (P.prod μ) (Eplus ∪ Eminus) := measure_mono hsub
    _ ≤ (P.prod μ) Eplus + (P.prod μ) Eminus := measure_union_le _ _
    _ = 2 * (P.prod μ) Eplus := by rw [hneg_eq, ← two_mul]

end DeterministicHelpers

/-! ### Section 3: Distributional transfer, reservoir completion, and Wigner verification -/

section ReservoirCompletion

/-- Entrywise Gaussian law for `realGaussianProfileMatrix` under `gaussianMatrixMeasure`. -/
private lemma hasLaw_realGaussianProfileMatrix_entry {M : ℕ} {w : Fin M → Fin M → ℝ}
    (hsym : ∀ u v, w u v = w v u) (hnn : ∀ u v, 0 ≤ w u v) (u v : Fin M) :
    HasLaw (fun g ↦ realGaussianProfileMatrix w g u v)
      (gaussianReal 0 (w u v).toNNReal) (gaussianMatrixMeasure M) := by
  have hmul (p : Fin M × Fin M) (x : ℝ) (hx : 0 ≤ x) :
      HasLaw (fun g ↦ Real.sqrt x * g p) (gaussianReal 0 x.toNNReal) (gaussianMatrixMeasure M) := by
    have hlaw := hasLaw_eval_gaussianMatrixMeasure M p
    refine ⟨(measurable_const.mul (measurable_pi_apply p)).aemeasurable, ?_⟩
    have hcomp : (gaussianMatrixMeasure M).map (fun g ↦ Real.sqrt x * g p) =
        ((gaussianMatrixMeasure M).map (fun g ↦ g p)).map (fun t : ℝ ↦ Real.sqrt x * t) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hcomp, hlaw.map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hx, Real.coe_toNNReal x hx]
  rcases lt_trichotomy u v with h | rfl | h
  · simp_rw [realGaussianProfileMatrix_apply_of_lt w _ h]; exact hmul (u, v) (w u v) (hnn u v)
  · simp_rw [realGaussianProfileMatrix_apply_self]; exact hmul (u, u) (w u u) (hnn u u)
  · simp_rw [realGaussianProfileMatrix_apply_of_gt w _ h]
    rw [hsym u v]; exact hmul (v, u) (w v u) (hnn v u)

/-- Distributional equality between any real symmetric Gaussian matrix `H` on `(Ω, P)` with
independent upper-triangular `gaussianReal 0 (a i j).toNNReal` entries and
`realGaussianProfileMatrix a` under `gaussianMatrixMeasure N`. -/
theorem map_eq_map_realGaussianProfileMatrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {a : Fin N → Fin N → ℝ} (hsym : ∀ i j, a i j = a j i) (hnn : ∀ i j, 0 ≤ a i j)
    {H : Ω → Matrix (Fin N) (Fin N) ℝ} (hH_symm : ∀ ω, (H ω).IsSymm)
    (hind : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.val.1 p.val.2) P)
    (hlaw : ∀ i j : Fin N, i ≤ j →
      HasLaw (fun ω ↦ H ω i j) (gaussianReal 0 (a i j).toNNReal) P) :
    P.map H = (gaussianMatrixMeasure N).map (realGaussianProfileMatrix a) := by
  let U := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  let symOf : (U → ℝ) → Matrix (Fin N) (Fin N) ℝ := fun x ↦
    Matrix.of fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), le_of_not_ge h⟩
  have hmeasSym : Measurable symOf := Matrix.measurable_iff.mpr fun i j ↦ by
    dsimp only [symOf, Matrix.of_apply]; split_ifs <;> fun_prop
  let X₁ : Ω → (U → ℝ) := fun ω p ↦ H ω p.val.1 p.val.2
  let X₂ : (Fin N × Fin N → ℝ) → (U → ℝ) := fun g p ↦ realGaussianProfileMatrix a g p.val.1 p.val.2
  have hX₁_ae (p : U) : AEMeasurable (fun ω ↦ X₁ ω p) P :=
      (hlaw p.val.1 p.val.2 p.property).aemeasurable
  have hX₂_meas (p : U) : Measurable (fun g ↦ X₂ g p) :=
    Matrix.measurable_apply.comp (measurable_realGaussianProfileMatrix a)
  have hind₂ : iIndepFun (fun p : U ↦ fun g ↦ X₂ g p) (gaussianMatrixMeasure N) := by
    let ψ : U → ℝ → ℝ := fun p x ↦ Real.sqrt (a p.val.1 p.val.2) * x
    refine (((iIndepFun_eval_gaussianMatrixMeasure N).precomp
      (g := Subtype.val (p := fun ij : Fin N × Fin N ↦ ij.1 ≤ ij.2))
      Subtype.val_injective).comp ψ (fun _ ↦ by fun_prop)).congr fun p ↦
        Filter.Eventually.of_forall fun g ↦ ?_
    rcases p with ⟨⟨i, j⟩, hij⟩; change i ≤ j at hij
    dsimp only [Function.comp_def, ψ, X₂]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact (realGaussianProfileMatrix_apply_self _ g i).symm
    · exact (realGaussianProfileMatrix_apply_of_lt _ g hlt).symm
  have hX_map : P.map X₁ = (gaussianMatrixMeasure N).map X₂ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hX₁_ae).mp hind,
      (iIndepFun_iff_map_fun_eq_pi_map (fun p ↦ (hX₂_meas p).aemeasurable)).mp hind₂]
    congr 1; funext p
    rw [(hlaw p.val.1 p.val.2 p.property).map_eq,
      (hasLaw_realGaussianProfileMatrix_entry hsym hnn p.val.1 p.val.2).map_eq]
  have hc₁ : H = symOf ∘ X₁ := by
    funext ω; ext i j; dsimp only [Function.comp_def, symOf, X₁, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact congr_fun (congr_fun (hH_symm ω) j) i
  have hc₂ : realGaussianProfileMatrix a = symOf ∘ X₂ := by
    funext g; ext i j; dsimp only [Function.comp_def, symOf, X₂, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact congr_fun (congr_fun (isSymm_realGaussianProfileMatrix a g) j) i
  rw [hc₁, hc₂, ← hmeasSym.aemeasurable.map_map_of_aemeasurable (aemeasurable_pi_iff.mpr hX₁_ae),
    ← Measure.map_map hmeasSym (measurable_pi_iff.mpr hX₂_meas), hX_map]

private def padVar {N : ℕ} (a : Fin N → Fin N → ℝ) (u v : Fin (2 * N)) : ℝ :=
  if hu : u.val < N then if hv : v.val < N then a ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0 else 0

private def reservoirVar {N : ℕ} (a : Fin N → Fin N → ℝ) (ρ_top ε₀ : ℝ)
    (u v : Fin (2 * N)) : ℝ :=
  let r : Fin N → ℝ := fun i ↦ ∑ j : Fin N, a i j
  let rBar : ℝ := (∑ i : Fin N, r i) / (N : ℝ)
  if hu : u.val < N then
    if v.val < N then ε₀ / (2 * (N : ℝ))
    else (ρ_top - r ⟨u.val, hu⟩) / (N : ℝ) + ε₀ / (2 * (N : ℝ))
  else
    if hv : v.val < N then (ρ_top - r ⟨v.val, hv⟩) / (N : ℝ) + ε₀ / (2 * (N : ℝ))
    else rBar / (N : ℝ) + ε₀ / (2 * (N : ℝ))

private lemma padVar_symm {N : ℕ} {a : Fin N → Fin N → ℝ} (hsym : ∀ i j, a i j = a j i)
    (u v : Fin (2 * N)) : padVar a u v = padVar a v u := by
  dsimp only [padVar]; split_ifs with hu hv
  · exact hsym _ _
  all_goals rfl

private lemma padVar_nonneg {N : ℕ} {a : Fin N → Fin N → ℝ} (hnn : ∀ i j, 0 ≤ a i j)
    (u v : Fin (2 * N)) : 0 ≤ padVar a u v := by
  dsimp only [padVar]; split_ifs
  · exact hnn _ _
  all_goals exact le_rfl

private lemma reservoirVar_symm {N : ℕ} (a : Fin N → Fin N → ℝ) (ρ_top ε₀ : ℝ)
    (u v : Fin (2 * N)) : reservoirVar a ρ_top ε₀ u v = reservoirVar a ρ_top ε₀ v u := by
  dsimp only [reservoirVar]; split_ifs <;> rfl

private lemma reservoirVar_nonneg {N : ℕ} {a : Fin N → Fin N → ℝ} {ρ_top ε₀ : ℝ}
    (hnn : ∀ i j, 0 ≤ a i j) (hrow : ∀ i, ∑ j : Fin N, a i j ≤ ρ_top) (hε₀ : 0 ≤ ε₀)
    (u v : Fin (2 * N)) : 0 ≤ reservoirVar a ρ_top ε₀ u v := by
  dsimp only [reservoirVar]
  have hr_nn (i : Fin N) : 0 ≤ ∑ j : Fin N, a i j := Finset.sum_nonneg fun j _ ↦ hnn i j
  have hrBar_nn : 0 ≤ (∑ i : Fin N, ∑ j : Fin N, a i j) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ hr_nn i) (Nat.cast_nonneg N)
  split_ifs with hu hv hv'
  · positivity
  · have := sub_nonneg.mpr (hrow ⟨u.val, hu⟩); positivity
  · have := sub_nonneg.mpr (hrow ⟨v.val, hv'⟩); positivity
  · positivity

private lemma totalVar_ge {N : ℕ} {a : Fin N → Fin N → ℝ} {ρ_top ε₀ : ℝ}
    (hnn : ∀ i j, 0 ≤ a i j) (hrow : ∀ i, ∑ j : Fin N, a i j ≤ ρ_top)
    (u v : Fin (2 * N)) :
    ε₀ / (2 * (N : ℝ)) ≤ padVar a u v + reservoirVar a ρ_top ε₀ u v := by
  have hr_nn (i : Fin N) : 0 ≤ ∑ j : Fin N, a i j := Finset.sum_nonneg fun j _ ↦ hnn i j
  have hrBar_nn : 0 ≤ (∑ i : Fin N, ∑ j : Fin N, a i j) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ hr_nn i) (Nat.cast_nonneg N)
  dsimp only [padVar, reservoirVar]
  split_ifs with hu hv hv'
  · linarith [hnn ⟨u.val, hu⟩ ⟨v.val, hv⟩]
  · have hsub := sub_nonneg.mpr (hrow ⟨u.val, hu⟩)
    have : 0 ≤ (ρ_top - ∑ j : Fin N, a ⟨u.val, hu⟩ j) / (N : ℝ) := by positivity
    linarith
  · have hsub := sub_nonneg.mpr (hrow ⟨v.val, hv'⟩)
    have : 0 ≤ (ρ_top - ∑ j : Fin N, a ⟨v.val, hv'⟩ j) / (N : ℝ) := by positivity
    linarith
  · have : 0 ≤ (∑ i : Fin N, ∑ j : Fin N, a i j) / (N : ℝ) / (N : ℝ) := by positivity
    linarith

private lemma totalVar_le {N : ℕ} (hN : 0 < N) {a : Fin N → Fin N → ℝ} {ρ_top ε₀ c₂ : ℝ}
    (hnn : ∀ i j, 0 ≤ a i j) (hrow : ∀ i, ∑ j : Fin N, a i j ≤ ρ_top)
    (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hρ_top : 0 ≤ ρ_top) (hc₂ : 0 ≤ c₂)
    (u v : Fin (2 * N)) :
    padVar a u v + reservoirVar a ρ_top ε₀ u v ≤ (2 * c₂ + 2 * ρ_top + ε₀) / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr_nn (i : Fin N) : 0 ≤ ∑ j : Fin N, a i j := Finset.sum_nonneg fun j _ ↦ hnn i j
  have hrBar_le : (∑ i : Fin N, ∑ j : Fin N, a i j) / (N : ℝ) ≤ ρ_top := by
    rw [div_le_iff₀ hNpos]
    calc ∑ i : Fin N, ∑ j : Fin N, a i j ≤ ∑ _i : Fin N, ρ_top := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ρ_top * (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hc_bd : c₂ / (N : ℝ) + ε₀ / (2 * (N : ℝ)) ≤
      (2 * c₂ + 2 * ρ_top + ε₀) / (2 * (N : ℝ)) := by
    have : (2 * c₂ + 2 * ρ_top + ε₀) / (2 * (N : ℝ)) -
        (c₂ / (N : ℝ) + ε₀ / (2 * (N : ℝ))) = ρ_top / (N : ℝ) := by field_simp [hNpos.ne']; ring
    linarith [div_nonneg hρ_top hNpos.le]
  have hr_bd : ρ_top / (N : ℝ) + ε₀ / (2 * (N : ℝ)) ≤
      (2 * c₂ + 2 * ρ_top + ε₀) / (2 * (N : ℝ)) := by
    have : (2 * c₂ + 2 * ρ_top + ε₀) / (2 * (N : ℝ)) -
        (ρ_top / (N : ℝ) + ε₀ / (2 * (N : ℝ))) = c₂ / (N : ℝ) := by field_simp [hNpos.ne']; ring
    linarith [div_nonneg hc₂ hNpos.le]
  dsimp only [padVar, reservoirVar]
  split_ifs with hu hv hv'
  · linarith [hmax ⟨u.val, hu⟩ ⟨v.val, hv⟩]
  · linarith [div_le_div_of_nonneg_right
      (show ρ_top - ∑ j, a ⟨u.val, hu⟩ j ≤ ρ_top by linarith [hr_nn ⟨u.val, hu⟩]) hNpos.le]
  · linarith [div_le_div_of_nonneg_right
      (show ρ_top - ∑ j, a ⟨v.val, hv'⟩ j ≤ ρ_top by linarith [hr_nn ⟨v.val, hv'⟩]) hNpos.le]
  · linarith [div_le_div_of_nonneg_right hrBar_le hNpos.le]

private lemma totalVar_row_sum {N : ℕ} (hN : 0 < N) (a : Fin N → Fin N → ℝ) (ρ_top ε₀ : ℝ)
    (u : Fin (2 * N)) :
    ∑ v : Fin (2 * N), (padVar a u v + reservoirVar a ρ_top ε₀ u v) = ρ_top + ε₀ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← Fintype.sum_equiv (finTwoMulEquiv N) _ _ fun _ ↦ rfl, Fintype.sum_sum_type]
  by_cases hu : u.val < N
  · have hL : ∑ j : Fin N,
        (padVar a u (finTwoMulEquiv N (Sum.inl j)) +
          reservoirVar a ρ_top ε₀ u (finTwoMulEquiv N (Sum.inl j))) =
        (∑ j : Fin N, a ⟨u.val, hu⟩ j) + ε₀ / 2 := by
      have hterm (j : Fin N) :
          padVar a u (finTwoMulEquiv N (Sum.inl j)) +
            reservoirVar a ρ_top ε₀ u (finTwoMulEquiv N (Sum.inl j)) =
          a ⟨u.val, hu⟩ j + ε₀ / (2 * (N : ℝ)) := by
        rw [finTwoMulEquiv_inl]; simp [padVar, reservoirVar, hu, j.isLt]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; congr 1; field_simp [hNpos.ne']
    have hR : ∑ j : Fin N,
        (padVar a u (finTwoMulEquiv N (Sum.inr j)) +
          reservoirVar a ρ_top ε₀ u (finTwoMulEquiv N (Sum.inr j))) =
        (ρ_top - ∑ j : Fin N, a ⟨u.val, hu⟩ j) + ε₀ / 2 := by
      have hterm (j : Fin N) :
          padVar a u (finTwoMulEquiv N (Sum.inr j)) +
            reservoirVar a ρ_top ε₀ u (finTwoMulEquiv N (Sum.inr j)) =
          (ρ_top - ∑ k : Fin N, a ⟨u.val, hu⟩ k) / (N : ℝ) + ε₀ / (2 * (N : ℝ)) := by
        rw [finTwoMulEquiv_inr]
        simp [padVar, reservoirVar, hu, show ¬ (N + j.val < N) by omega]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hNpos.ne']
    rw [hL, hR]; ring
  · let rBar : ℝ := (∑ i : Fin N, ∑ k : Fin N, a i k) / (N : ℝ)
    have hL : ∑ j : Fin N,
        (padVar a u (finTwoMulEquiv N (Sum.inl j)) +
          reservoirVar a ρ_top ε₀ u (finTwoMulEquiv N (Sum.inl j))) =
        (ρ_top - rBar) + ε₀ / 2 := by
      have hterm (j : Fin N) :
          padVar a u (finTwoMulEquiv N (Sum.inl j)) +
            reservoirVar a ρ_top ε₀ u (finTwoMulEquiv N (Sum.inl j)) =
          (ρ_top - ∑ k : Fin N, a j k) / (N : ℝ) + ε₀ / (2 * (N : ℝ)) := by
        rw [finTwoMulEquiv_inl]; simp [padVar, reservoirVar, hu, j.isLt]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [rBar]; field_simp [hNpos.ne']
    have hR : ∑ j : Fin N,
        (padVar a u (finTwoMulEquiv N (Sum.inr j)) +
          reservoirVar a ρ_top ε₀ u (finTwoMulEquiv N (Sum.inr j))) =
        rBar + ε₀ / 2 := by
      have hterm (j : Fin N) :
          padVar a u (finTwoMulEquiv N (Sum.inr j)) +
            reservoirVar a ρ_top ε₀ u (finTwoMulEquiv N (Sum.inr j)) =
          rBar / (N : ℝ) + ε₀ / (2 * (N : ℝ)) := by
        rw [finTwoMulEquiv_inr]
        simp [padVar, reservoirVar, hu, show ¬ (N + j.val < N) by omega, rBar]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hNpos.ne']
    rw [hL, hR]; ring

private lemma map_add_realGaussianProfileMatrix {M : ℕ} {a b : Fin M → Fin M → ℝ}
    (ha : ∀ u v, 0 ≤ a u v) (hb : ∀ u v, 0 ≤ b u v) :
    ((gaussianMatrixMeasure M).prod (gaussianMatrixMeasure M)).map
        (fun q ↦ realGaussianProfileMatrix a q.1 + realGaussianProfileMatrix b q.2) =
      (gaussianMatrixMeasure M).map (realGaussianProfileMatrix (fun u v ↦ a u v + b u v)) := by
  let symOf : (Fin M × Fin M → ℝ) → Matrix (Fin M) (Fin M) ℝ := fun x ↦
    Matrix.of fun u v ↦ if u = v then x (u, u) else if u < v then x (u, v) else x (v, u)
  let cvar (c : Fin M → Fin M → ℝ) (p : Fin M × Fin M) : ℝ :=
    if p.1 = p.2 then c p.1 p.1 else if p.1 < p.2 then c p.1 p.2 else c p.2 p.1
  have hmeasSym : Measurable symOf := Matrix.measurable_iff.mpr fun u v ↦ by
    dsimp only [symOf, Matrix.of_apply]; split_ifs <;> fun_prop
  have hrep (c : Fin M → Fin M → ℝ) (g : Fin M × Fin M → ℝ) :
      realGaussianProfileMatrix c g = symOf (fun p ↦ Real.sqrt (cvar c p) * g p) := by
    ext u v; dsimp only [symOf, cvar, Matrix.of_apply]
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, h.ne]
    · simp
    · simp [h, h.ne, h.ne', h.not_gt]
  let f₁ : (Fin M × Fin M → ℝ) × (Fin M × Fin M → ℝ) → (Fin M × Fin M → ℝ) :=
    fun q p ↦ Real.sqrt (cvar a p) * q.1 p + Real.sqrt (cvar b p) * q.2 p
  let f₂ : (Fin M × Fin M → ℝ) → (Fin M × Fin M → ℝ) :=
    fun g p ↦ Real.sqrt (cvar (fun u v ↦ a u v + b u v) p) * g p
  have hf₁ : Measurable f₁ := measurable_pi_iff.mpr fun p ↦
    (measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply p).comp measurable_snd))
  have hf₂ : Measurable f₂ :=
    measurable_pi_iff.mpr fun p ↦ measurable_const.mul (measurable_pi_apply p)
  have h1d (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun q : ℝ × ℝ ↦ Real.sqrt u * q.1 + Real.sqrt v * q.2) =
        (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (u + v) * x) := by
    have hmul (w : ℝ) (hw : 0 ≤ w) :
        (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt w * x) = gaussianReal 0 w.toNNReal := by
      rw [gaussianReal_map_const_mul]; congr 1
      · simp
      · ext; simp [Real.sq_sqrt hw, Real.coe_toNNReal w hw]
    have hprod : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ ↦ Real.sqrt u * q.1 + Real.sqrt v * q.2) =
        ((gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt u * x)) ∗
          ((gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt v * x)) := by
      rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hprod, hmul u hu, hmul v hv, hmul (u + v) (add_nonneg hu hv),
      gaussianReal_conv_gaussianReal, zero_add, Real.toNNReal_add hu hv]
  have harray : ((gaussianMatrixMeasure M).prod (gaussianMatrixMeasure M)).map f₁ =
      (gaussianMatrixMeasure M).map f₂ := by
    rw [gaussianMatrixMeasure_def]
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin M × Fin M)
    have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin M × Fin M)
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)
    rw [← hmp.map_eq, Measure.map_map hf₁ e.measurable,
      show f₁ ∘ e = fun w p ↦ Real.sqrt (cvar a p) * (w p).1 +
        Real.sqrt (cvar b p) * (w p).2 from rfl,
      Measure.pi_map_pi (f := fun p (q : ℝ × ℝ) ↦
        Real.sqrt (cvar a p) * q.1 + Real.sqrt (cvar b p) * q.2) (fun _ ↦ by fun_prop),
      Measure.pi_map_pi (f := fun p (x : ℝ) ↦
        Real.sqrt (cvar (fun u v ↦ a u v + b u v) p) * x) (fun _ ↦ by fun_prop)]
    congr 1; funext p
    have hadd : cvar (fun u v ↦ a u v + b u v) p = cvar a p + cvar b p := by
      dsimp only [cvar]; split_ifs <;> rfl
    have hnn (c : Fin M → Fin M → ℝ) (hc : ∀ u v, 0 ≤ c u v) : 0 ≤ cvar c p := by
      dsimp only [cvar]; split_ifs <;> exact hc _ _
    rw [hadd]; exact h1d (cvar a p) (cvar b p) (hnn a ha) (hnn b hb)
  have hcomp₁ : (fun q : (Fin M × Fin M → ℝ) × (Fin M × Fin M → ℝ) ↦
      realGaussianProfileMatrix a q.1 + realGaussianProfileMatrix b q.2) = symOf ∘ f₁ := by
    funext q; ext u v; rw [Matrix.add_apply, hrep a q.1, hrep b q.2]
    dsimp only [Function.comp_def, symOf, f₁, Matrix.of_apply]; split_ifs <;> rfl
  have hcomp₂ : realGaussianProfileMatrix (fun u v ↦ a u v + b u v) = symOf ∘ f₂ :=
    funext fun g ↦ hrep _ g
  rw [hcomp₁, hcomp₂, ← Measure.map_map hmeasSym hf₁, ← Measure.map_map hmeasSym hf₂, harray]

private lemma map_padTopLeft_realGaussianProfileMatrix {N : ℕ} {a : Fin N → Fin N → ℝ}
    (hsym : ∀ i j, a i j = a j i) (hnn : ∀ i j, 0 ≤ a i j) :
    (gaussianMatrixMeasure N).map (fun g ↦ padTopLeft (realGaussianProfileMatrix a g)) =
      (gaussianMatrixMeasure (2 * N)).map (realGaussianProfileMatrix (padVar a)) := by
  let U := {uv : Fin (2 * N) × Fin (2 * N) // uv.1 ≤ uv.2}
  refine map_eq_map_realGaussianProfileMatrix (padVar_symm hsym) (padVar_nonneg hnn)
    (fun g ↦ padTopLeft_isSymm (isSymm_realGaussianProfileMatrix a g)) ?_ fun u v _ ↦ ?_
  · let ι₁ := {p : U // p.val.1.val < N ∧ p.val.2.val < N}
    let emb : ι₁ → Fin N × Fin N :=
        fun q ↦ (⟨q.val.val.1.val, q.property.1⟩, ⟨q.val.val.2.val, q.property.2⟩)
    have hemb : Function.Injective emb := by
      rintro ⟨⟨⟨u₁, v₁⟩, _⟩, hu₁, hv₁⟩ ⟨⟨⟨u₂, v₂⟩, _⟩, hu₂, hv₂⟩ h
      simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
    have hind_inner : iIndepFun
        (fun q : ι₁ ↦ fun g ↦ padTopLeft (realGaussianProfileMatrix a g) q.val.val.1 q.val.val.2)
        (gaussianMatrixMeasure N) := by
      let ψ : ι₁ → ℝ → ℝ := fun q x ↦
        Real.sqrt (a ⟨q.val.val.1.val, q.property.1⟩ ⟨q.val.val.2.val, q.property.2⟩) * x
      refine (((iIndepFun_eval_gaussianMatrixMeasure N).precomp hemb).comp ψ
        (fun _ ↦ by fun_prop)).congr fun q ↦ Filter.Eventually.of_forall fun g ↦ ?_
      rcases q with ⟨⟨⟨u, v⟩, huv⟩, hu, hv⟩
      dsimp only [Function.comp_def, ψ, emb, padTopLeft, Matrix.of_apply]
      simp only [hu, hv, ↓reduceDIte]
      rcases eq_or_lt_of_le (show (⟨u.val, hu⟩ : Fin N) ≤ ⟨v.val, hv⟩ from huv) with heq | hlt
      · rw [heq, realGaussianProfileMatrix_apply_self]
      · rw [realGaussianProfileMatrix_apply_of_lt _ g hlt]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_inner ⊢
    intro S sets hsets
    classical
    let S₁ : Finset ι₁ := Finset.univ.filter fun q : ι₁ ↦ q.val ∈ S
    have h_out : ∀ p ∈ S, ¬ (p.val.1.val < N ∧ p.val.2.val < N) →
        (fun g ↦ padTopLeft (realGaussianProfileMatrix a g) p.val.1 p.val.2) ⁻¹' sets p =
          if (0 : ℝ) ∈ sets p then univ else ∅ := fun p _ hnot ↦ by
      have hz (g : Fin N × Fin N → ℝ) :
          padTopLeft (realGaussianProfileMatrix a g) p.val.1 p.val.2 = 0 := by
        dsimp only [padTopLeft, Matrix.of_apply]; split_ifs with hu hv
        · exact absurd ⟨hu, hv⟩ hnot
        all_goals rfl
      ext g; simp [hz g]
    by_cases h0 : ∀ p ∈ S, ¬ (p.val.1.val < N ∧ p.val.2.val < N) → (0 : ℝ) ∈ sets p
    · have hinter :
          (⋂ p ∈ S, (fun g ↦ padTopLeft
              (realGaussianProfileMatrix a g) p.val.1 p.val.2) ⁻¹' sets p) =
          ⋂ q ∈ S₁,
            (fun g ↦ padTopLeft (realGaussianProfileMatrix a g) q.val.val.1 q.val.val.2) ⁻¹' sets
                q.val := by
        ext g; simp only [mem_iInter, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h q hq ↦ h q.val hq, fun h p hp ↦ ?_⟩
        by_cases hlt : p.val.1.val < N ∧ p.val.2.val < N
        · exact h ⟨p, hlt⟩ hp
        · rw [h_out p hp hlt]; simp [h0 p hp hlt]
      rw [hinter, hind_inner S₁ (fun q hq ↦ hsets q.val (Finset.mem_filter.mp hq).2),
        ← Finset.prod_filter_mul_prod_filter_not S (fun p ↦ p.val.1.val < N ∧ p.val.2.val < N)]
      have h1 : ∏ p ∈ S.filter (fun p ↦ ¬ (p.val.1.val < N ∧ p.val.2.val < N)),
          gaussianMatrixMeasure N
            ((fun g ↦ padTopLeft (realGaussianProfileMatrix a g) p.val.1 p.val.2) ⁻¹' sets p) = 1 :=
        Finset.prod_eq_one fun p hp ↦ by
          rw [Finset.mem_filter] at hp; rw [h_out p hp.1 hp.2]; simp [h0 p hp.1 hp.2]
      rw [h1, mul_one]
      refine Finset.prod_bij (fun q _ ↦ q.val)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, q.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      rw [Finset.mem_filter] at hp
      exact ⟨⟨p, hp.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, rfl⟩
    · obtain ⟨p₀, h0⟩ := Classical.not_forall.mp h0
      obtain ⟨hp₀, h0⟩ := Classical.not_forall.mp h0
      obtain ⟨hnot₀, hzero_not⟩ := not_imp.mp h0
      have hemp : (fun g ↦ padTopLeft
          (realGaussianProfileMatrix a g) p₀.val.1 p₀.val.2) ⁻¹' sets p₀ =
          ∅ := by rw [h_out p₀ hp₀ hnot₀]; simp [hzero_not]
      have hinter : (⋂ i ∈ S,
          (fun ω ↦ padTopLeft (realGaussianProfileMatrix a ω) i.val.1 i.val.2) ⁻¹' sets i) = ∅ :=
        Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hp₀).trans hemp.subset)
      rw [hinter, measure_empty]
      exact (Finset.prod_eq_zero hp₀ (by rw [hemp, measure_empty])).symm
  · dsimp only [padTopLeft, padVar, Matrix.of_apply]
    split_ifs with hu hv
    · exact hasLaw_realGaussianProfileMatrix_entry hsym hnn ⟨u.val, hu⟩ ⟨v.val, hv⟩
    all_goals exact ⟨aemeasurable_const, by simp [Measure.map_const, gaussianReal_zero_var]⟩

private lemma isAsymptoticWignerMatrix_realGaussianProfile {M : ℕ}
    {w : Fin M → Fin M → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hsym : ∀ u v, w u v = w v u) (hnn : ∀ u v, 0 ≤ w u v)
    (hrow : ∀ u, ∑ v : Fin M, w u v = 1)
    (hlow : ∀ u v, c₁ / (M : ℝ) ≤ w u v)
    (hhigh : ∀ u v, w u v ≤ c₂ / (M : ℝ)) :
    IsAsymptoticWignerMatrix
      (fun g ↦ (realGaussianProfileMatrix w g).map Complex.ofReal)
      (gaussianMatrixMeasure M) c₁ c₂ 0 := by
  have hHerm : ∀ g, ((realGaussianProfileMatrix w g).map Complex.ofReal).IsHermitian := fun g ↦ by
    ext u v
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal
      (congr_fun (congr_fun (isSymm_realGaussianProfileMatrix w g) u) v)
  have hmeas (u v : Fin M) : Measurable fun g ↦
      ((realGaussianProfileMatrix w g).map Complex.ofReal) u v := by
    simp only [Matrix.map_apply]
    exact Complex.continuous_ofReal.measurable.comp
      (Matrix.measurable_apply.comp (measurable_realGaussianProfileMatrix w))
  have hind : iIndepFun (fun p : {uv : Fin M × Fin M // uv.1 ≤ uv.2} ↦ fun g ↦
      ((realGaussianProfileMatrix w g).map Complex.ofReal) p.val.1 p.val.2)
      (gaussianMatrixMeasure M) := by
    let ψ : {uv : Fin M × Fin M // uv.1 ≤ uv.2} → ℝ → ℂ := fun p x ↦
      ((Real.sqrt (w p.val.1 p.val.2) * x : ℝ) : ℂ)
    refine (((iIndepFun_eval_gaussianMatrixMeasure M).precomp
      (g := Subtype.val (p := fun uv : Fin M × Fin M ↦ uv.1 ≤ uv.2))
      Subtype.val_injective).comp ψ (fun _ ↦ by fun_prop)).congr fun p ↦
        Filter.Eventually.of_forall fun g ↦ ?_
    rcases p with ⟨⟨u, v⟩, huv⟩; change u ≤ v at huv
    dsimp only [Function.comp_def, ψ]; rw [Matrix.map_apply]
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rw [realGaussianProfileMatrix_apply_self]
    · rw [realGaussianProfileMatrix_apply_of_lt _ g hlt]
  have hmem (u v : Fin M) :
      MemLp (fun g ↦ ((realGaussianProfileMatrix w g).map Complex.ofReal) u v) 2
        (gaussianMatrixMeasure M) := by
    change MemLp (Complex.ofRealCLM ∘ fun g ↦ realGaussianProfileMatrix w g u v) 2
      (gaussianMatrixMeasure M)
    exact Complex.ofRealCLM.comp_memLp'
      ((hasLaw_realGaussianProfileMatrix_entry hsym hnn u v).memLp (memLp_id_gaussianReal 2))
  have hmean (u v : Fin M) :
      ∫ g, ((realGaussianProfileMatrix w g).map Complex.ofReal) u v
        ∂gaussianMatrixMeasure M = 0 := by
    simp only [Matrix.map_apply]
    rw [integral_complex_ofReal, (hasLaw_realGaussianProfileMatrix_entry hsym hnn u v).integral_eq,
      integral_id_gaussianReal, Complex.ofReal_zero]
  have hvar (u v : Fin M) :
      ∫ g, ‖((realGaussianProfileMatrix w g).map Complex.ofReal) u v‖ ^ 2
        ∂gaussianMatrixMeasure M = w u v := by
    have hlaw := hasLaw_realGaussianProfileMatrix_entry hsym hnn u v
    simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    change ∫ g, ((fun x : ℝ ↦ x ^ 2) ∘ fun g ↦ realGaussianProfileMatrix w g u v) g
      ∂gaussianMatrixMeasure M = w u v
    rw [hlaw.integral_comp (continuous_pow 2).aestronglyMeasurable,
      integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, Real.coe_toNNReal _ (hnn u v)]
  refine (isGeneralizedWignerMatrix_def _ _ c₁ c₂).mpr ?_ |>.isAsymptoticWignerMatrix
  refine ⟨hc₁, hc₁₂, hHerm, hmeas, hind, hmem, hmean, ?_, ?_, ?_⟩
  · intro u; simp_rw [hvar u]; exact hrow u
  · intro u v _; rw [hvar u v]; exact hlow u v
  · intro u v; rw [hvar u v]; exact hhigh u v

private lemma hasSubexpTail_realGaussianProfile {M : ℕ} (hM : 0 < M)
    {w : Fin M → Fin M → ℝ} {C : ℝ}
    (hsym : ∀ u v, w u v = w v u) (hnn : ∀ u v, 0 ≤ w u v)
    (hhigh : ∀ u v, w u v ≤ C / (M : ℝ)) (u v : Fin M) :
    HasSubexpTail
      (fun g ↦ ((Real.sqrt M : ℝ) : ℂ) * ((realGaussianProfileMatrix w g).map Complex.ofReal) u v)
      (gaussianMatrixMeasure M) 1 (2 * Real.exp (C / 2)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlaw := hasLaw_realGaussianProfileMatrix_entry hsym hnn u v
  have hlaw_sc : HasLaw (fun g ↦ Real.sqrt M * realGaussianProfileMatrix w g u v)
      (gaussianReal 0 ((M : ℝ) * w u v).toNNReal) (gaussianMatrixMeasure M) := by
    refine ⟨(measurable_const.mul (Matrix.measurable_apply.comp
      (measurable_realGaussianProfileMatrix w))).aemeasurable, ?_⟩
    have hcomp : (gaussianMatrixMeasure M).map
        (fun g ↦ Real.sqrt M * realGaussianProfileMatrix w g u v) =
        ((gaussianMatrixMeasure M).map (fun g ↦ realGaussianProfileMatrix w g u v)).map
          (fun x : ℝ ↦ Real.sqrt M * x) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hcomp, hlaw.map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hMpos.le, Real.coe_toNNReal _ (hnn u v),
        Real.coe_toNNReal _ (mul_nonneg hMpos.le (hnn u v))]
  have hrew : (fun g ↦ ((Real.sqrt M : ℝ) : ℂ) *
      ((realGaussianProfileMatrix w g).map Complex.ofReal) u v) =
      fun g ↦ ((Real.sqrt M * realGaussianProfileMatrix w g u v : ℝ) : ℂ) := by
    funext g; simp [Matrix.map_apply]
  rw [hrew]
  refine (hasSubexpTail_ofReal_of_hasLaw_gaussianReal hlaw_sc).of_le_const ?_
  have hle : (((M : ℝ) * w u v).toNNReal : ℝ) ≤ C := by
    rw [Real.coe_toNNReal _ (mul_nonneg hMpos.le (hnn u v))]
    exact (mul_le_mul_of_nonneg_left (hhigh u v) hMpos.le).trans_eq (mul_div_cancel₀ C hMpos.ne')
  gcongr

private lemma wEven_congr {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (wEven : (N : ℕ) → Fin (2 * N) → Fin (2 * N) → ℝ) (u v : Fin (2 * N₁)) :
    wEven N₂ (finCongr (by rw [h]) u) (finCongr (by rw [h]) v) = wEven N₁ u v := by
  subst h; rfl

end ReservoirCompletion

/-! ### Section 4: Main superpolynomial operator-norm upper tail and Borel--Cantelli theorems -/

section MainTheorems

/-- **Superpolynomial macroscopic operator-norm tail bound** for canonical real symmetric Gaussian
variance-profile matrices: for `ρ ≥ 0`, `c₂ ≥ 0`, `δ > 0`, and any sequence of nonnegative
symmetric variance profiles `a N` with `a N i j ≤ c₂ / N` and row variance sums
`∑ j, a N i j ≤ ρ + c₃ / N`, every `D : ℕ` satisfies
`P(2 √ρ + δ < ‖realGaussianProfileMatrix (a N) g‖) ≤ N⁻ᴰ` for all sufficiently large `N`. -/
theorem measure_l2_opNorm_gt_le_inv_pow_realGaussianProfileMatrix
    {ρ c₂ c₃ δ : ℝ} (hρ : 0 ≤ ρ) (hc₂ : 0 ≤ c₂) (hδ : 0 < δ)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N i j, a N i j = a N j i) (hnn : ∀ N i j, 0 ≤ a N i j)
    (hrow : ∀ N i, ∑ j : Fin N, a N i j ≤ ρ + c₃ / (N : ℝ))
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ)) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      gaussianMatrixMeasure N
        {g | 2 * Real.sqrt ρ + δ < ‖realGaussianProfileMatrix (a N) g‖} ≤
          ENNReal.ofReal ((N : ℝ)⁻¹ ^ D) := by
  let η : ℝ := δ ^ 2 / 32
  have hη_pos : 0 < η := by positivity
  let ρ_top : ℝ := ρ + η
  let ρ_full : ℝ := ρ_top + η
  have hρ_top_pos : 0 < ρ_top := by dsimp only [ρ_top]; linarith
  have hρ_full_pos : 0 < ρ_full := by dsimp only [ρ_full]; linarith
  have hsqrt_le : 2 * Real.sqrt ρ_full ≤ 2 * Real.sqrt ρ + δ / 2 := by
    have hsq : 4 * ρ_full ≤ (2 * Real.sqrt ρ + δ / 2) ^ 2 := by
      have hsr : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ
      have hdiff : (2 * Real.sqrt ρ + δ / 2) ^ 2 - 4 * (ρ + η + η) =
          4 * (Real.sqrt ρ ^ 2 - ρ) + 2 * δ * Real.sqrt ρ := by dsimp only [η]; ring
      have : 0 ≤ 2 * δ * Real.sqrt ρ := by positivity
      linarith [ρ_full, ρ_top]
    have h1 : Real.sqrt (4 * ρ_full) ≤ 2 * Real.sqrt ρ + δ / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4] at h1
  obtain ⟨N_start, hN_start⟩ : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → c₃ / (N : ℝ) ≤ η := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (Iic_mem_nhds hη_pos)))
    exact ⟨N₁, (hN₁ N₁ le_rfl).1, fun N hN ↦ (hN₁ N hN).2⟩
  let c₁_res : ℝ := η / ρ_full
  let c₂_res : ℝ := (2 * c₂ + 2 * ρ_top + η) / ρ_full
  let c₁_all : ℝ := min 1 c₁_res
  let c₂_all : ℝ := max 2 c₂_res
  have hc₁_all_pos : 0 < c₁_all := lt_min zero_lt_one (div_pos hη_pos hρ_full_pos)
  have hc₁₂_all : c₁_all ≤ c₂_all :=
    (min_le_left 1 c₁_res).trans (by linarith [le_max_left 2 c₂_res])
  let wEven (N : ℕ) : Fin (2 * N) → Fin (2 * N) → ℝ :=
    fun u v ↦ (padVar (a N) u v + reservoirVar (a N) ρ_top η u v) / ρ_full
  let wM : (M : ℕ) → Fin M → Fin M → ℝ := fun M ↦
    if h : Even M ∧ N_start ≤ M / 2 then
      let hcast : M = 2 * (M / 2) := by rcases h.1 with ⟨k, hk⟩; omega
      fun u v ↦ wEven (M / 2) (finCongr hcast u) (finCongr hcast v)
    else fun _ _ ↦ 0
  let Hseq : ∀ M : ℕ, (Fin M × Fin M → ℝ) → Matrix (Fin M) (Fin M) ℂ := fun M g ↦
    if Even M ∧ N_start ≤ M / 2 then (realGaussianProfileMatrix (wM M) g).map Complex.ofReal
    else gaussianEnsemble 1 M g
  have hwM_props (M : ℕ) (hcond : Even M ∧ N_start ≤ M / 2) :
      (∀ u v, wM M u v = wM M v u) ∧ (∀ u v, 0 ≤ wM M u v) ∧
      (∀ u, ∑ v : Fin M, wM M u v = 1) ∧
      (∀ u v, c₁_all / (M : ℝ) ≤ wM M u v) ∧ (∀ u v, wM M u v ≤ c₂_all / (M : ℝ)) := by
    have hNpos : 0 < M / 2 := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hcond.2
    have hcast : M = 2 * (M / 2) := by rcases hcond.1 with ⟨k, hk⟩; omega
    have hrow_top (i : Fin (M / 2)) : ∑ j : Fin (M / 2), a (M / 2) i j ≤ ρ_top :=
      (hrow (M / 2) i).trans (by dsimp only [ρ_top]; linarith [hN_start.2 (M / 2) hcond.2])
    have hwM_eq (u v : Fin M) :
        wM M u v = wEven (M / 2) (finCongr hcast u) (finCongr hcast v) := by simp [wM, hcond]
    have hMcast : (2 * ((M / 2 : ℕ) : ℝ)) = (M : ℝ) := by exact_mod_cast hcast.symm
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
    · rw [hwM_eq u v, hwM_eq v u]; dsimp only [wEven]
      rw [padVar_symm (hsym (M / 2)), reservoirVar_symm]
    · rw [hwM_eq u v]
      exact div_nonneg (add_nonneg (padVar_nonneg (hnn (M / 2)) _ _)
        (reservoirVar_nonneg (hnn (M / 2)) hrow_top hη_pos.le _ _)) hρ_full_pos.le
    · simp_rw [hwM_eq u, wEven, ← Finset.sum_div]
      rw [Fintype.sum_equiv (finCongr hcast) _
        (fun v : Fin (2 * (M / 2)) ↦ padVar (a (M / 2)) (finCongr hcast u) v +
          reservoirVar (a (M / 2)) ρ_top η (finCongr hcast u) v) (fun _ ↦ rfl),
        totalVar_row_sum hNpos, div_self hρ_full_pos.ne']
    · rw [hwM_eq u v]
      calc c₁_all / (M : ℝ) ≤ c₁_res / (M : ℝ) :=
            div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg M)
        _ = (η / (2 * ((M / 2 : ℕ) : ℝ))) / ρ_full := by rw [hMcast]; dsimp only [c₁_res]; ring
        _ ≤ wEven (M / 2) _ _ :=
            div_le_div_of_nonneg_right (totalVar_ge (hnn (M / 2)) hrow_top _ _) hρ_full_pos.le
    · rw [hwM_eq u v]
      calc wEven (M / 2) _ _
          ≤ ((2 * c₂ + 2 * ρ_top + η) / (2 * ((M / 2 : ℕ) : ℝ))) / ρ_full :=
            div_le_div_of_nonneg_right
              (totalVar_le hNpos (hnn (M / 2)) hrow_top (hmax (M / 2)) hρ_top_pos.le hc₂ _ _)
              hρ_full_pos.le
        _ = c₂_res / (M : ℝ) := by rw [hMcast]; dsimp only [c₂_res]; ring
        _ ≤ c₂_all / (M : ℝ) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg M)
  have hW_seq : ∀ M : ℕ, 1 ≤ M →
      IsAsymptoticWignerMatrix (Hseq M) (gaussianMatrixMeasure M) c₁_all c₂_all 1 := by
    intro M hM1; by_cases hcond : Even M ∧ N_start ≤ M / 2
    · obtain ⟨hs, hn, hr, hl, hh⟩ := hwM_props M hcond
      have hW0 := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
        (isAsymptoticWignerMatrix_realGaussianProfile hc₁_all_pos hc₁₂_all hs hn hr hl hh)
      rw [show Hseq M = fun g ↦ (realGaussianProfileMatrix (wM M) g).map Complex.ofReal from
        funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hcond h, isAsymptoticWignerMatrix_def]
      exact ⟨hW0.1, hW0.2.1, zero_le_one, hW0.2.2.2.1, hW0.2.2.2.2.1, hW0.2.2.2.2.2.1,
        hW0.2.2.2.2.2.2.1, hW0.2.2.2.2.2.2.2.1, fun u ↦ (hW0.2.2.2.2.2.2.2.2.1 u).trans
          (by simp only [zero_div]; positivity),
        hW0.2.2.2.2.2.2.2.2.2.1, hW0.2.2.2.2.2.2.2.2.2.2⟩
    · rw [show Hseq M = gaussianEnsemble 1 M from
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hcond, isAsymptoticWignerMatrix_def]
      have hgoe := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
        (isAsymptoticWignerMatrix_gaussianEnsemble_one M hM1)
      exact ⟨hc₁_all_pos, hc₁₂_all, zero_le_one, hgoe.2.2.2.1, hgoe.2.2.2.2.1, hgoe.2.2.2.2.2.1,
        hgoe.2.2.2.2.2.2.1, hgoe.2.2.2.2.2.2.2.1, hgoe.2.2.2.2.2.2.2.2.1, fun u v huv ↦
          (div_le_div_of_nonneg_right (min_le_left 1 c₁_res) (Nat.cast_nonneg M)).trans
            (hgoe.2.2.2.2.2.2.2.2.2.1 u v huv),
        fun u v ↦ (hgoe.2.2.2.2.2.2.2.2.2.2 u v).trans
          (div_le_div_of_nonneg_right (le_max_left 2 c₂_res) (Nat.cast_nonneg M))⟩
  have hmom_seq : HasUniformMoments Hseq gaussianMatrixMeasure
      (fun p ↦ (2 * Real.exp (c₂_all / 2)) * Real.Gamma ((p : ℝ) / 1 + 1)) := by
    refine hasUniformMoments_of_hasSubexpTail (ϑ := 1) (B := 2 * Real.exp (c₂_all / 2))
      (fun M hM1 u v ↦ (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
        (hW_seq M hM1)).2.2.2.2.1 u v).aemeasurable) (fun M hM1 u v ↦ ?_)
    by_cases hcond : Even M ∧ N_start ≤ M / 2
    · obtain ⟨hs, hn, _, _, hh⟩ := hwM_props M hcond
      rw [show Hseq M = fun g ↦ (realGaussianProfileMatrix (wM M) g).map Complex.ofReal from
        funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      exact hasSubexpTail_realGaussianProfile hM1 hs hn hh u v
    · rw [show Hseq M = gaussianEnsemble 1 M from
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      refine (hasSubexpTail_gaussianEnsemble_one M hM1 u v).of_le_const ?_
      have : (1 : ℝ) ≤ c₂_all / 2 := by linarith [le_max_left 2 c₂_res]
      gcongr
  obtain ⟨N₀, hN₀⟩ := exists_N0_spectral_edge_bound hW_seq hmom_seq
    (ε := (1 : ℝ) / 3) (D := (D : ℝ) + 1) (by norm_num) (by positivity)
  have hsmall_edge : ∀ᶠ N : ℕ in atTop,
      Real.sqrt ρ_full * ((2 * N : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) ≤ δ / 2 := by
    have ht2N : Tendsto (fun N : ℕ ↦ (2 : ℝ) * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    have ht : Tendsto (fun N : ℕ ↦ ((2 * N : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      have hfun : (fun N : ℕ ↦ ((2 * N : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) =
          (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) ∘ (fun N : ℕ ↦ (2 : ℝ) * (N : ℝ)) := by
        funext N; simp [neg_div]
      rw [hfun]
      simpa only [neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp ht2N
    have ht2 := ht.const_mul (Real.sqrt ρ_full)
    rw [mul_zero] at ht2
    exact ht2.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (max (max N_start N₀) 2), hsmall_edge] with N hN hedge
  have hN_start_le : N_start ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₀_le : N₀ ≤ 2 * N := by
    have : N₀ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN); omega
  have hNpos : 0 < N := by have := (le_max_right _ _).trans hN; omega
  have h2N1 : 1 ≤ 2 * N := by omega
  have hNreal_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hrow_top : ∀ i : Fin N, ∑ j : Fin N, a N i j ≤ ρ_top := fun i ↦
    (hrow N i).trans (by dsimp only [ρ_top]; linarith [hN_start.2 N hN_start_le])
  let R : ℝ := 2 * Real.sqrt ρ + δ
  have hpad_sub : {g | R < ‖realGaussianProfileMatrix (a N) g‖} ⊆
      {g | R < ‖padTopLeft (realGaussianProfileMatrix (a N) g)‖} := fun g hg ↦
    hg.trans_le (l2_opNorm_le_padTopLeft _)
  have hpad_meas : Measurable (fun g ↦ padTopLeft (realGaussianProfileMatrix (a N) g)) :=
    Matrix.measurable_iff.mpr fun u v ↦ by
      dsimp only [padTopLeft, Matrix.of_apply]; split_ifs
      · exact Matrix.measurable_apply.comp (measurable_realGaussianProfileMatrix (a N))
      all_goals exact measurable_const
  have hsymm := measure_l2_opNorm_gt_le_two_mul_add_gaussian
    (P := gaussianMatrixMeasure N) hpad_meas (reservoirVar (a N) ρ_top η) R
  let b := reservoirVar (a N) ρ_top η
  let tot := fun u v : Fin (2 * N) ↦ padVar (a N) u v + b u v
  have hpush : (gaussianMatrixMeasure N |>.prod (gaussianMatrixMeasure (2 * N)))
      {q | R < ‖padTopLeft (realGaussianProfileMatrix (a N) q.1) +
        realGaussianProfileMatrix b q.2‖} =
      gaussianMatrixMeasure (2 * N) {g | R < ‖realGaussianProfileMatrix tot g‖} := by
    let S_mat : Set (Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) := {A | R < ‖A‖}
    have hS_meas : MeasurableSet S_mat :=
      measurableSet_lt measurable_const continuous_norm.measurable
    have hY_meas : Measurable (realGaussianProfileMatrix b) :=
      measurable_realGaussianProfileMatrix b
    have hadd_meas : Measurable (fun p : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ ×
        Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ ↦ p.1 + p.2) :=
      measurable_matrix_add measurable_fst measurable_snd
    have hprod_map :
        ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure (2 * N))).map
          (fun q ↦ padTopLeft (realGaussianProfileMatrix (a N) q.1) +
            realGaussianProfileMatrix b q.2) =
        ((gaussianMatrixMeasure (2 * N)).prod (gaussianMatrixMeasure (2 * N))).map
          (fun q ↦ realGaussianProfileMatrix (padVar (a N)) q.1 +
            realGaussianProfileMatrix b q.2) := by
      change Measure.map ((fun p ↦ p.1 + p.2) ∘
          Prod.map (fun g ↦ padTopLeft (realGaussianProfileMatrix (a N) g))
            (realGaussianProfileMatrix b)) _ =
        Measure.map ((fun p ↦ p.1 + p.2) ∘
          Prod.map (realGaussianProfileMatrix (padVar (a N))) (realGaussianProfileMatrix b)) _
      rw [← Measure.map_map hadd_meas (hpad_meas.prodMap hY_meas),
        ← Measure.map_map hadd_meas
          ((measurable_realGaussianProfileMatrix (padVar (a N))).prodMap hY_meas),
        ← Measure.map_prod_map _ _ hpad_meas hY_meas,
        ← Measure.map_prod_map _ _ (measurable_realGaussianProfileMatrix (padVar (a N))) hY_meas,
        map_padTopLeft_realGaussianProfileMatrix (hsym N) (hnn N)]
    have htot_map := hprod_map.trans (map_add_realGaussianProfileMatrix
      (padVar_nonneg (hnn N)) (reservoirVar_nonneg (hnn N) hrow_top hη_pos.le))
    have h1 := congrArg (fun ν : Measure (Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) ↦ ν S_mat) htot_map
    have hq_meas : Measurable
        (fun q : (Fin N × Fin N → ℝ) × (Fin (2 * N) × Fin (2 * N) → ℝ) ↦
          padTopLeft (realGaussianProfileMatrix (a N) q.1) + realGaussianProfileMatrix b q.2) :=
      measurable_matrix_add (hpad_meas.comp measurable_fst) (hY_meas.comp measurable_snd)
    rw [Measure.map_apply hq_meas hS_meas,
      Measure.map_apply (measurable_realGaussianProfileMatrix tot) hS_meas] at h1
    exact h1
  have hcond : Even (2 * N) ∧ N_start ≤ (2 * N) / 2 :=
    ⟨even_two_mul N, by simpa [Nat.mul_div_cancel_left N zero_lt_two] using hN_start_le⟩
  have hscale (g : Fin (2 * N) × Fin (2 * N) → ℝ) :
      realGaussianProfileMatrix tot g =
        Real.sqrt ρ_full • realGaussianProfileMatrix (wM (2 * N)) g := by
    ext u v
    have hw_uv (u' v' : Fin (2 * N)) : wM (2 * N) u' v' = tot u' v' / ρ_full := by
      simp only [wM, hcond]
      exact wEven_congr (Nat.mul_div_cancel_left N zero_lt_two).symm wEven u' v'
    have hsqrt_div (x : ℝ) (hx : 0 ≤ x) :
        Real.sqrt x = Real.sqrt ρ_full * Real.sqrt (x / ρ_full) := by
      rw [Real.sqrt_div hx, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hρ_full_pos).ne']
    have htot_nn (u' v' : Fin (2 * N)) : 0 ≤ tot u' v' :=
      add_nonneg (padVar_nonneg (hnn N) u' v')
        (reservoirVar_nonneg (hnn N) hrow_top hη_pos.le u' v')
    rw [Matrix.smul_apply, smul_eq_mul]
    rcases lt_trichotomy u v with h | rfl | h
    · rw [realGaussianProfileMatrix_apply_of_lt _ g h,
        realGaussianProfileMatrix_apply_of_lt _ g h, hw_uv,
        hsqrt_div (tot u v) (htot_nn u v)]; ring
    · rw [realGaussianProfileMatrix_apply_self, realGaussianProfileMatrix_apply_self, hw_uv,
        hsqrt_div (tot u u) (htot_nn u u)]; ring
    · rw [realGaussianProfileMatrix_apply_of_gt _ g h,
        realGaussianProfileMatrix_apply_of_gt _ g h, hw_uv,
        hsqrt_div (tot v u) (htot_nn v u)]; ring
  have hedge_sub : {g | R < ‖realGaussianProfileMatrix tot g‖} ⊆
      {g | ∃ k : Fin (Fintype.card (Fin (2 * N))),
        2 + ((2 * N : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 3) <
          |((hW_seq (2 * N) h2N1).isHermitian g).eigenvalues₀ k|} := by
    intro g hg; change R < ‖realGaussianProfileMatrix tot g‖ at hg
    change ∃ k : Fin (Fintype.card (Fin (2 * N))), _
    rw [hscale g, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ρ_full)] at hg
    have hR_ge : Real.sqrt ρ_full *
        (2 + ((2 * N : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 3)) ≤ R := by
      rw [show -(2 : ℝ) / 3 + (1 : ℝ) / 3 = -(1 : ℝ) / 3 by norm_num, mul_add,
        mul_comm (Real.sqrt ρ_full) 2]; dsimp only [R]; linarith
    have hlt_real : 2 + ((2 * N : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 3) <
        ‖realGaussianProfileMatrix (wM (2 * N)) g‖ :=
      lt_of_mul_lt_mul_left (hR_ge.trans_lt hg) (Real.sqrt_nonneg ρ_full)
    have hlt_C : 2 + ((2 * N : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 3) < ‖Hseq (2 * N) g‖ := by
      rw [show Hseq (2 * N) g = (realGaussianProfileMatrix (wM (2 * N)) g).map Complex.ofReal from
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      exact hlt_real.trans_le (l2_opNorm_le_map_ofReal _)
    exact exists_abs_eigenvalues₀_gt_of_l2_opNorm_gt h2N1
      ((hW_seq (2 * N) h2N1).isHermitian g) hlt_C
  have htail_enn : gaussianMatrixMeasure (2 * N)
      {g | ∃ k : Fin (Fintype.card (Fin (2 * N))),
        2 + ((2 * N : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 3) <
          |((hW_seq (2 * N) h2N1).isHermitian g).eigenvalues₀ k|} ≤
      ENNReal.ofReal (((2 * N : ℕ) : ℝ) ^ (-((D : ℝ) + 1))) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
      (hN₀ (2 * N) hN₀_le h2N1)
  have hnum : 2 * (((2 * N : ℕ) : ℝ) ^ (-((D : ℝ) + 1))) ≤ (N : ℝ)⁻¹ ^ D := by
    have hpow : ((2 * N : ℕ) : ℝ) ^ (-((D : ℝ) + 1)) = ((2 * (N : ℝ)) ^ (D + 1))⁻¹ := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.rpow_neg (by positivity),
        show ((D : ℝ) + 1) = ((D + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hpow, inv_pow, mul_pow, pow_succ, pow_succ]
    have h1 : (2 : ℝ) ≤ 2 ^ D * 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      nlinarith
    have hpos_lhs : (0 : ℝ) < (2 ^ D * 2) * ((N : ℝ) ^ D * (N : ℝ)) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos_lhs, inv_mul_eq_div,
      le_div_iff₀ (pow_pos hNreal_pos D)]
    nlinarith [pow_pos hNreal_pos D]
  calc gaussianMatrixMeasure N {g | R < ‖realGaussianProfileMatrix (a N) g‖}
      ≤ gaussianMatrixMeasure N {g | R < ‖padTopLeft (realGaussianProfileMatrix (a N) g)‖} :=
        measure_mono hpad_sub
    _ ≤ 2 * (gaussianMatrixMeasure N |>.prod (gaussianMatrixMeasure (2 * N)))
          {q | R < ‖padTopLeft (realGaussianProfileMatrix (a N) q.1) +
            realGaussianProfileMatrix b q.2‖} := hsymm
    _ = 2 * gaussianMatrixMeasure (2 * N) {g | R < ‖realGaussianProfileMatrix tot g‖} := by
        rw [hpush]
    _ ≤ 2 * gaussianMatrixMeasure (2 * N)
          {g | ∃ k : Fin (Fintype.card (Fin (2 * N))),
            2 + ((2 * N : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 3) <
              |((hW_seq (2 * N) h2N1).isHermitian g).eigenvalues₀ k|} :=
        by gcongr
    _ ≤ 2 * ENNReal.ofReal (((2 * N : ℕ) : ℝ) ^ (-((D : ℝ) + 1))) := by gcongr
    _ = ENNReal.ofReal (2 * ((2 * N : ℕ) : ℝ) ^ (-((D : ℝ) + 1))) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal ((N : ℝ)⁻¹ ^ D) := ENNReal.ofReal_le_ofReal hnum

/-- **Superpolynomial macroscopic operator-norm tail bound** for general real symmetric Gaussian
ensembles on arbitrary probability spaces `(Ω N, P N)` with independent upper-triangular Gaussian
entries of variance profile `a N`. -/
theorem measure_l2_opNorm_gt_le_inv_pow_of_hasLaw_realSymmGaussian
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ρ c₂ c₃ δ : ℝ} (hρ : 0 ≤ ρ) (hc₂ : 0 ≤ c₂) (hδ : 0 < δ)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N i j, a N i j = a N j i) (hnn : ∀ N i j, 0 ≤ a N i j)
    (hrow : ∀ N i, ∑ j : Fin N, a N i j ≤ ρ + c₃ / (N : ℝ))
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ))
    (H : (N : ℕ) → Ω N → Matrix (Fin N) (Fin N) ℝ)
    (hH_symm : ∀ N ω, (H N ω).IsSymm)
    (hind : ∀ N, iIndepFun
      (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H N ω p.val.1 p.val.2) (P N))
    (hlaw : ∀ N (i j : Fin N), i ≤ j →
      HasLaw (fun ω ↦ H N ω i j) (gaussianReal 0 (a N i j).toNNReal) (P N))
    (D : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      P N {ω | 2 * Real.sqrt ρ + δ < ‖H N ω‖} ≤ ENNReal.ofReal ((N : ℝ)⁻¹ ^ D) := by
  filter_upwards [measure_l2_opNorm_gt_le_inv_pow_realGaussianProfileMatrix hρ hc₂ hδ a hsym hnn
    hrow hmax D] with N hN
  have hmap := map_eq_map_realGaussianProfileMatrix (hsym N) (hnn N)
    (hH_symm N) (hind N) (hlaw N)
  let S : Set (Matrix (Fin N) (Fin N) ℝ) := {A | 2 * Real.sqrt ρ + δ < ‖A‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  have hH_ae : AEMeasurable (H N) (P N) :=
    aemeasurable_matrix_of_entry fun i j ↦ by
      rcases le_total i j with hij | hji
      · exact (hlaw N i j hij).aemeasurable
      · have heq : (fun ω ↦ H N ω i j) = fun ω ↦ H N ω j i := funext fun ω ↦
          congr_fun (congr_fun (hH_symm N ω) j) i
        rw [heq]; exact (hlaw N j i hji).aemeasurable
  have h1 := congrArg (fun ν : Measure (Matrix (Fin N) (Fin N) ℝ) ↦ ν S) hmap
  rw [Measure.map_apply_of_aemeasurable hH_ae hS,
    Measure.map_apply (measurable_realGaussianProfileMatrix (a N)) hS] at h1
  exact h1.trans_le hN

/-- **Almost-sure macroscopic operator-norm upper bound** for a sequence of real symmetric Gaussian
variance-profile matrices on a common probability space `(Ω, P)`, via Borel--Cantelli. -/
theorem ae_eventually_l2_opNorm_le_of_hasLaw_realSymmGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ c₂ c₃ δ : ℝ} (hρ : 0 ≤ ρ) (hc₂ : 0 ≤ c₂) (hδ : 0 < δ)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N i j, a N i j = a N j i) (hnn : ∀ N i j, 0 ≤ a N i j)
    (hrow : ∀ N i, ∑ j : Fin N, a N i j ≤ ρ + c₃ / (N : ℝ))
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ))
    (H : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℝ)
    (hH_symm : ∀ N ω, (H N ω).IsSymm)
    (hind : ∀ N, iIndepFun
      (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H N ω p.val.1 p.val.2) P)
    (hlaw : ∀ N (i j : Fin N), i ≤ j →
      HasLaw (fun ω ↦ H N ω i j) (gaussianReal 0 (a N i j).toNNReal) P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ‖H N ω‖ ≤ 2 * Real.sqrt ρ + δ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (measure_l2_opNorm_gt_le_inv_pow_of_hasLaw_realSymmGaussian
      (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) hρ hc₂ hδ a hsym hnn hrow hmax H hH_symm hind hlaw 2)
  let s : ℕ → Set Ω := fun N ↦ {ω | 2 * Real.sqrt ρ + δ < ‖H N ω‖}
  let f : ℕ → ℝ := fun N ↦ if N < N₀ then 1 else (N : ℝ)⁻¹ ^ 2
  have hf_sum : Summable f := by
    rw [← summable_nat_add_iff N₀]
    have hpow : Summable (fun N : ℕ ↦ (N : ℝ)⁻¹ ^ 2) := by simp [inv_pow]
    exact ((summable_nat_add_iff N₀).mpr hpow).congr fun k ↦ by simp [f]
  have hle_f : (fun N ↦ P (s N)) ≤ fun N ↦ ENNReal.ofReal (f N) := fun N ↦ by
    dsimp only [f]; split_ifs with hlt
    · rw [ENNReal.ofReal_one]; exact prob_le_one
    · exact hN₀ N (not_lt.mp hlt)
  have hsum_enn : (∑' N : ℕ, P (s N)) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle_f) hf_sum.tsum_ofReal_lt_top)
  filter_upwards [ae_eventually_notMem hsum_enn] with ω hω
  filter_upwards [hω] with N hN
  exact not_lt.mp hN

end MainTheorems

/-! ### Section 5: Non-degeneracy and second-moment sharpness -/

section SharpnessWitnesses

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- **Non-degeneracy witness (`1 × 1` Gaussian upper tail)**: for `ρ > 0` and any threshold
`t : ℝ`, the `1 × 1` real Gaussian matrix of variance `ρ` exceeds `t` with strictly positive
probability. -/
theorem exists_pos_measure_l2_opNorm_gt_one_by_one {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    0 < gaussianMatrixMeasure 1
      {g | t < ‖realGaussianProfileMatrix (fun _ _ : Fin 1 ↦ ρ) g‖} := by
  have hsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hnorm_eq (g : Fin 1 × Fin 1 → ℝ) :
      ‖realGaussianProfileMatrix (fun _ _ : Fin 1 ↦ ρ) g‖ = |Real.sqrt ρ * g (0, 0)| := by
    have hdiag : realGaussianProfileMatrix (fun _ _ : Fin 1 ↦ ρ) g =
        Matrix.diagonal (fun _ : Fin 1 ↦ Real.sqrt ρ * g (0, 0)) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs]
  simp_rw [hnorm_eq]
  let u : ℝ := max t 0 / Real.sqrt ρ
  have hsub : (fun g : Fin 1 × Fin 1 → ℝ ↦ g (0, 0)) ⁻¹' Ioi u ⊆
      {g | t < |Real.sqrt ρ * g (0, 0)|} := fun g hg ↦ by
    change u < g (0, 0) at hg
    have hm := mul_lt_mul_of_pos_left hg hsqrt
    rw [mul_div_cancel₀ _ hsqrt.ne'] at hm
    exact (le_max_left t 0).trans_lt (hm.trans_le (le_abs_self _))
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [← Measure.map_apply (measurable_pi_apply (0, 0)) measurableSet_Ioi,
    (hasLaw_eval_gaussianMatrixMeasure 1 (0, 0)).map_eq]
  have hq : 0 < (gaussianReal 0 1).real (Ioi u) := by
    rw [← gaussianQ_eq_measureReal_Ioi]; exact gaussianQ_pos u
  exact pos_iff_ne_zero.mpr fun hzero ↦ by
    rw [Measure.real_def, hzero, ENNReal.toReal_zero] at hq; exact lt_irrefl 0 hq

private lemma l2_opNorm_sq_le_sum_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, A i j ^ 2 := by
  let S : ℝ := ∑ i : Fin N, ∑ j : Fin N, A i j ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖A‖ ≤ Real.sqrt S := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg x))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hS_nn, EuclideanSpace.norm_sq_eq]
    have hcoord (i : Fin N) : ‖(A.toEuclideanLin x).ofLp i‖ ^ 2 ≤
        (∑ j : Fin N, A i j ^ 2) * ∑ j : Fin N, ‖x.ofLp j‖ ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (Finset.sum_mul _ _ _).symm
  exact (pow_le_pow_left₀ (norm_nonneg A) hop 2).trans_eq (Real.sq_sqrt hS_nn)

private lemma sum_sq_div_le_l2_opNorm_sq {N : ℕ} (hN : 1 ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, A i j ^ 2) / (N : ℝ) ≤ ‖A‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hNpos, Finset.sum_comm]
  have hcol (j : Fin N) : ∑ i : Fin N, A i j ^ 2 ≤ ‖A‖ ^ 2 := by
    let ej : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun k ↦ if k = j then 1 else 0)
    have hej_sq : ‖ej‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [ej]
    have hmul_sq : ‖A.toEuclideanLin ej‖ ^ 2 = ∑ i : Fin N, A i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; congr 1
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ej]
    calc ∑ i : Fin N, A i j ^ 2 = ‖A.toEuclideanLin ej‖ ^ 2 := hmul_sq.symm
      _ ≤ (‖A‖ * ‖ej‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec ej) 2
      _ = ‖A‖ ^ 2 := by rw [mul_pow, hej_sq, mul_one]
  calc ∑ j : Fin N, ∑ i : Fin N, A i j ^ 2
      ≤ ∑ _j : Fin N, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ‖A‖ ^ 2 * (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma integrable_l2_opNorm_sq_realGaussianProfileMatrix {N : ℕ}
    {a : Fin N → Fin N → ℝ} (hsym : ∀ i j, a i j = a j i) (hnn : ∀ i j, 0 ≤ a i j) :
    Integrable (fun g ↦ ‖realGaussianProfileMatrix a g‖ ^ 2) (gaussianMatrixMeasure N) := by
  have hdom : Integrable
      (fun g ↦ ∑ i : Fin N, ∑ j : Fin N, realGaussianProfileMatrix a g i j ^ 2)
      (gaussianMatrixMeasure N) :=
    integrable_finset_sum_real _ fun i _ ↦ integrable_finset_sum_real _ fun j _ ↦
      ((hasLaw_realGaussianProfileMatrix_entry hsym hnn i j).memLp
        (memLp_id_gaussianReal 2)).integrable_sq
  refine hdom.mono'
    (((continuous_norm.measurable.comp
      (measurable_realGaussianProfileMatrix a)).pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact l2_opNorm_sq_le_sum_sq (realGaussianProfileMatrix a g)

/-- **Second-moment Frobenius lower bound**: for `1 ≤ N` and any symmetric nonnegative variance
profile `a` on `Fin N` whose row variance sums are all at least `ρ`, the expected squared Euclidean
operator norm of `realGaussianProfileMatrix a` is at least `ρ`. -/
theorem integral_l2_opNorm_sq_realGaussianProfileMatrix_ge {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → Fin N → ℝ} {ρ : ℝ}
    (hsym : ∀ i j, a i j = a j i) (hnn : ∀ i j, 0 ≤ a i j)
    (hrow_ge : ∀ i : Fin N, ρ ≤ ∑ j : Fin N, a i j) :
    ρ ≤ ∫ g, ‖realGaussianProfileMatrix a g‖ ^ 2 ∂gaussianMatrixMeasure N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hentry_int (i j : Fin N) :
      Integrable (fun g ↦ realGaussianProfileMatrix a g i j ^ 2) (gaussianMatrixMeasure N) :=
    ((hasLaw_realGaussianProfileMatrix_entry hsym hnn i j).memLp
      (memLp_id_gaussianReal 2)).integrable_sq
  have hentry_eq (i j : Fin N) :
      ∫ g, realGaussianProfileMatrix a g i j ^ 2 ∂gaussianMatrixMeasure N = a i j := by
    have hlaw := hasLaw_realGaussianProfileMatrix_entry hsym hnn i j
    change ∫ g, ((fun x : ℝ ↦ x ^ 2) ∘ fun g ↦ realGaussianProfileMatrix a g i j) g
      ∂gaussianMatrixMeasure N = a i j
    rw [hlaw.integral_comp (continuous_pow 2).aestronglyMeasurable,
      integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, Real.coe_toNNReal _ (hnn i j)]
  have hsum_int : Integrable
      (fun g ↦ (∑ i : Fin N, ∑ j : Fin N, realGaussianProfileMatrix a g i j ^ 2) / (N : ℝ))
      (gaussianMatrixMeasure N) :=
    (integrable_finset_sum_real _ fun i _ ↦
      integrable_finset_sum_real _ fun j _ ↦ hentry_int i j).div_const _
  have hmono := integral_mono hsum_int
    (integrable_l2_opNorm_sq_realGaussianProfileMatrix hsym hnn)
    (fun g ↦ sum_sq_div_le_l2_opNorm_sq hN (realGaussianProfileMatrix a g))
  have hlhs : ∫ g, (∑ i : Fin N, ∑ j : Fin N, realGaussianProfileMatrix a g i j ^ 2) / (N : ℝ)
      ∂gaussianMatrixMeasure N = (∑ i : Fin N, ∑ j : Fin N, a i j) / (N : ℝ) := by
    rw [integral_div, integral_finset_sum_real _ fun i _ ↦
      integrable_finset_sum_real _ fun j _ ↦ hentry_int i j]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_real _ fun j _ ↦ hentry_int i j]
    exact Finset.sum_congr rfl fun j _ ↦ hentry_eq i j
  rw [hlhs] at hmono; refine le_trans ?_ hmono; rw [le_div_iff₀ hNpos]
  calc ρ * (N : ℝ) = ∑ _i : Fin N, ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, a i j := Finset.sum_le_sum fun i _ ↦ hrow_ge i

/-- **Anti-concentration below `√ρ`**: for `1 ≤ N`, `ρ > 0`, any symmetric nonnegative variance
profile `a` whose row variance sums are all at least `ρ`, and any threshold `r < √ρ`, the event
`‖realGaussianProfileMatrix a g‖ ≤ r` has probability strictly less than `1`. -/
theorem measure_l2_opNorm_le_lt_one_realGaussianProfileMatrix {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → Fin N → ℝ} {ρ r : ℝ} (hρ : 0 < ρ) (hr : r < Real.sqrt ρ)
    (hsym : ∀ i j, a i j = a j i) (hnn : ∀ i j, 0 ≤ a i j)
    (hrow_ge : ∀ i : Fin N, ρ ≤ ∑ j : Fin N, a i j) :
    gaussianMatrixMeasure N {g | ‖realGaussianProfileMatrix a g‖ ≤ r} < 1 := by
  refine lt_of_le_of_ne prob_le_one fun heq ↦ ?_
  have hcompl : gaussianMatrixMeasure N {g | ‖realGaussianProfileMatrix a g‖ ≤ r}ᶜ = 0 := by
    have hm : MeasurableSet {g | ‖realGaussianProfileMatrix a g‖ ≤ r} :=
      measurableSet_le (continuous_norm.measurable.comp
        (measurable_realGaussianProfileMatrix a)) measurable_const
    rw [measure_compl hm (measure_ne_top _ _), measure_univ, heq, tsub_self]
  have hae : ∀ᵐ g ∂gaussianMatrixMeasure N, ‖realGaussianProfileMatrix a g‖ ≤ r := ae_iff.mpr hcompl
  obtain ⟨g₀, hg₀⟩ := hae.exists
  have hr_sq : r ^ 2 < ρ :=
    (pow_lt_pow_left₀ hr ((norm_nonneg _).trans hg₀) two_ne_zero).trans_eq (Real.sq_sqrt hρ.le)
  have hint_le : ∫ g, ‖realGaussianProfileMatrix a g‖ ^ 2 ∂gaussianMatrixMeasure N ≤ r ^ 2 :=
    (integral_mono_ae (integrable_l2_opNorm_sq_realGaussianProfileMatrix hsym hnn)
      (integrable_const _) (hae.mono fun _ hg ↦ pow_le_pow_left₀ (norm_nonneg _) hg 2)).trans_eq
      (by simp)
  linarith [integral_l2_opNorm_sq_realGaussianProfileMatrix_ge hN hsym hnn hrow_ge]
end SharpnessWitnesses
end ProbabilityTheory
