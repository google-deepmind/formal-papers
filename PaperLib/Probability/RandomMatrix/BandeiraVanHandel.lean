module

public import PaperLib.Probability.RandomMatrix.EvenWalkComparison
public import PaperLib.Probability.RandomMatrix.GoeMoments

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bandeira–van Handel Sharp Nonasymptotic Norm Bounds for Structured Random Matrices

Sharp nonasymptotic even trace-power moment bounds, exponential operator-norm tail bounds, and
expected operator-norm bounds for real symmetric `n × n` random matrices with independent bounded
entries (Bandeira–van Handel, *Ann. Probab.* 2016, Theorem 3.1, Corollary 3.12, and Remark 3.13):

1. **Symmetric-entry even trace-power moment bound**:
   Combining the closed-walk moment comparison (`EvenWalkComparison`) with the GOE `L^{2p}`
   operator-norm moment bound (`GoeMoments`), any symmetric random matrix `X` with mutually
   independent unordered-pair entries, vanishing odd moments, uniform entry bound `|X i j| ≤ K`,
   and row-variance bound `∑ j, E[(X i j)²] ≤ σ²` satisfies
   `E[Tr(X ^ (2 * p))] ≤ n * (2 * σ + 8 * K * √p) ^ (2 * p)` for every `p ≥ 1`.
   We also prove that symmetric entry laws (`μ.map (-f) = μ.map f`) force all odd moments to vanish.
2. **Symmetrization for centered bounded matrices**:
   For general centered bounded symmetric matrices (requiring only `E[X i j] = 0` rather than
   symmetric entry laws), passing to the independent copy difference `D (ω₁, ω₂) = X ω₁ - X ω₂` on
   `μ.prod μ` via even trace-power Jensen convexity yields
   `E[Tr(X ^ (2 * p))] ≤ n * (2 * √2 * σ + 16 * K * √p) ^ (2 * p)`.
3. **Sharp exponential operator-norm tail bounds**:
   Optimizing Markov's inequality over the moment order `p` gives, for `1 ≤ n`, `0 < ε ≤ 1 / 2`,
   and `0 ≤ t`,
   `ℙ((1 + ε) * 2 * σ + t ≤ ‖X‖) ≤ n * exp (-t² / (bandeiraTailConstSymm ε * K²))` in the
   symmetric-law case and
   `ℙ((1 + ε) * (2 * √2 * σ) + t ≤ ‖X‖) ≤ n * exp (-t² / (bandeiraTailConstCentered ε * K²))`
   in the general centered case, together with existential universal-constant corollaries.
4. **Sharp expectation bounds**:
   Choosing `p = ⌈log n⌉₊` for `2 ≤ n` yields
   `E[‖X‖] ≤ 4 * σ + 32 * K * √(log n)` (symmetric entries) and
   `E[‖X‖] ≤ 6 * σ + 64 * K * √(log n)` (centered entries), plus existential universal-constant
   corollaries.
5. **Non-vacuity witness**:
   A concrete `2 × 2` symmetric Rademacher random matrix (`σ = √2`, `K = 1`) jointly satisfies all
   hypotheses of the moment, tail, and expectation bounds with `0 < σ` and `0 < K`.

## Main declarations

* `ProbabilityTheory.integral_pow_odd_eq_zero_of_map_neg_eq`: vanishing of odd moments under a
  symmetric distribution.
* `ProbabilityTheory.integral_trace_pow_two_mul_le_of_symm_bounded` and
  `ProbabilityTheory.integral_trace_pow_two_mul_le_of_map_neg_eq`: Bandeira–van Handel even
  trace-power moment bound for symmetric-law bounded matrices.
* `ProbabilityTheory.integral_trace_pow_two_mul_le_of_centered_bounded`: symmetrized even
  trace-power moment bound for general centered bounded matrices.
* `ProbabilityTheory.bandeiraTailConstSymm`, `ProbabilityTheory.bandeiraTailConstCentered`,
  `ProbabilityTheory.bandeiraTailConstSymm_def`, `ProbabilityTheory.bandeiraTailConstCentered_def`,
  `ProbabilityTheory.bandeiraTailConstSymm_pos`, `ProbabilityTheory.bandeiraTailConstCentered_pos`:
  explicit tail-scale constants as functions of `ε`.
* `ProbabilityTheory.measureReal_opNorm_ge_le_of_symm_bounded`,
  `ProbabilityTheory.measureReal_opNorm_ge_le_of_centered_bounded`,
  `ProbabilityTheory.exists_tail_const_opNorm_of_symm_bounded`,
  `ProbabilityTheory.exists_tail_const_opNorm_of_centered_bounded`: sharp exponential tail bounds.
* `ProbabilityTheory.integral_opNorm_le_of_symm_bounded`,
  `ProbabilityTheory.integral_opNorm_le_of_centered_bounded`,
  `ProbabilityTheory.exists_const_integral_opNorm_of_symm_bounded`,
  `ProbabilityTheory.exists_const_integral_opNorm_of_centered_bounded`: sharp expectation bounds.
* `ProbabilityTheory.exists_bandeiraVanHandel_rademacher_witness`: concrete `2 × 2` symmetric
  Rademacher non-vacuity witness.

## References

* Alessio Catanzaro, Rajat Subhra Hazra, Diego Garlaschelli, *Spectra of random graphs with
  discrete scale invariance*, arXiv:2509.12407 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Auxiliary Measurability, Integrability, and Symmetric-Law Lemmas -/

section Helpers

/-- **Vanishing of odd moments for symmetric real random variables**: if `μ.map (-f) = μ.map f`
and `f` is a.e.-measurable, then every odd moment `∫ ω, (f ω) ^ (2 * k + 1) ∂μ` vanishes. -/
theorem integral_pow_odd_eq_zero_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f μ) (hsym : μ.map (fun ω ↦ -f ω) = μ.map f) (k : ℕ) :
    ∫ ω, (f ω) ^ (2 * k + 1) ∂μ = 0 := by
  have h1 : ∫ ω, (-f ω) ^ (2 * k + 1) ∂μ = ∫ ω, (f ω) ^ (2 * k + 1) ∂μ := by
    have hg : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (2 * k + 1)) (μ.map f) :=
      (continuous_pow (2 * k + 1)).aestronglyMeasurable
    have hmap₁ := integral_map (μ := μ) (φ := fun ω ↦ -f ω) hf.neg
      (f := fun x : ℝ ↦ x ^ (2 * k + 1)) (hsym.symm ▸ hg)
    have hmap₂ := integral_map (μ := μ) (φ := f) hf (f := fun x : ℝ ↦ x ^ (2 * k + 1)) hg
    exact hmap₁.symm.trans ((congrArg (fun m ↦ ∫ x, x ^ (2 * k + 1) ∂m) hsym).trans hmap₂)
  have h2 : ∫ ω, (-f ω) ^ (2 * k + 1) ∂μ = -∫ ω, (f ω) ^ (2 * k + 1) ∂μ := by
    simp_rw [Odd.neg_pow ⟨k, rfl⟩, integral_neg]
  linarith

private lemma aemeasurable_entry_of_sym2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    (i j : Fin n) : AEMeasurable (fun ω ↦ X ω i j) μ := by
  have heq : (fun ω ↦ (hX_symm ω).sym2Lift s(i, j)) = fun ω ↦ X ω i j :=
    funext fun ω ↦ (hX_symm ω).sym2Lift_mk i j
  exact heq ▸ hmeas s(i, j)

private lemma aemeasurable_matrix_of_sym2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ) :
    AEMeasurable X μ := by
  change AEMeasurable (fun ω (i : Fin n) (j : Fin n) ↦ X ω i j) μ
  rw [aemeasurable_pi_iff]; intro i; rw [aemeasurable_pi_iff]
  exact fun j ↦ aemeasurable_entry_of_sym2 hX_symm hmeas i j

private lemma ae_abs_sym2Lift_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    {K : ℝ} (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K) (e : Sym2 (Fin n)) :
    ∀ᵐ ω ∂μ, |(hX_symm ω).sym2Lift e| ≤ K :=
  Sym2.ind (fun i j ↦ by
    filter_upwards [hK_bdd i j] with ω hω
    rwa [(hX_symm ω).sym2Lift_mk i j]) e

private lemma integrable_entry_pow_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) {K : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, |f ω| ≤ K) (k : ℕ) : Integrable (fun ω ↦ (f ω) ^ k) μ := by
  refine Integrable.of_bound (hf.pow_const k).aestronglyMeasurable (K ^ k) ?_
  filter_upwards [hbdd] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hω k

private lemma opNorm_le_card_mul_of_abs_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hA : ∀ i j, |A i j| ≤ K) : ‖A‖ ≤ (n : ℝ) * K := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg n) hK) fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A) x‖ ^ 2 ≤ ((n : ℝ) * K * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow (i : Fin n) : ‖((Matrix.toEuclideanCLM (𝕜 := ℝ) A) x).ofLp i‖ ^ 2 ≤
        (n : ℝ) * K ^ 2 * ‖x‖ ^ 2 := by
      have hval : ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) x).ofLp i = ∑ j : Fin n, A i j * x.ofLp j :=
        rfl
      rw [hval, Real.norm_eq_abs]
      have habs : |∑ j : Fin n, A i j * x.ofLp j| ≤ K * ∑ j : Fin n, |x.ofLp j| := by
        calc |∑ j : Fin n, A i j * x.ofLp j|
            ≤ ∑ j : Fin n, |A i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n, K * |x.ofLp j| := Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
          _ = K * ∑ j : Fin n, |x.ofLp j| := by rw [← Finset.mul_sum]
      have hcs : (∑ j : Fin n, |x.ofLp j|) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, |x.ofLp j| ^ 2 := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n ↦ |x.ofLp j|)
      have hxsq : ∑ j : Fin n, |x.ofLp j| ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
      calc |∑ j : Fin n, A i j * x.ofLp j| ^ 2
          ≤ (K * ∑ j : Fin n, |x.ofLp j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = K ^ 2 * (∑ j : Fin n, |x.ofLp j|) ^ 2 := mul_pow _ _ _
        _ ≤ K ^ 2 * ((n : ℝ) * ‖x‖ ^ 2) := by
            rw [← hxsq]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg K)
        _ = (n : ℝ) * K ^ 2 * ‖x‖ ^ 2 := by ring
    calc ∑ i : Fin n, ‖((Matrix.toEuclideanCLM (𝕜 := ℝ) A) x).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, ((n : ℝ) * K ^ 2 * ‖x‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((n : ℝ) * K * ‖x‖) ^ 2 := by simp; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma ae_opNorm_le_card_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Ω → Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K) :
    ∀ᵐ ω ∂μ, ‖X ω‖ ≤ (n : ℝ) * K := by
  have hall : ∀ᵐ ω ∂μ, ∀ i j : Fin n, |X ω i j| ≤ K := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact fun j ↦ hK_bdd i j
  filter_upwards [hall] with ω hω
  exact opNorm_le_card_mul_of_abs_le hK hω

private lemma integrable_opNorm_pow_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_symm : ∀ ω, (X ω).IsSymm)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    {K : ℝ} (hK : 0 ≤ K) (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K) (r : ℕ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ r) μ := by
  have hXm := aemeasurable_matrix_of_sym2 hX_symm hmeas
  have hm := ((continuous_pow r).comp continuous_norm).measurable.comp_aemeasurable hXm
  refine Integrable.of_bound hm.aestronglyMeasurable (((n : ℝ) * K) ^ r) ?_
  filter_upwards [ae_opNorm_le_card_mul hK hK_bdd] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hω r

private lemma integrable_trace_pow_two_mul_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_symm : ∀ ω, (X ω).IsSymm)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    {K : ℝ} (hK : 0 ≤ K) (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K) (p : ℕ) :
    Integrable (fun ω ↦ ((X ω) ^ (2 * p)).trace) μ := by
  have hXm := aemeasurable_matrix_of_sym2 hX_symm hmeas
  have htr_cont : Continuous (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
    change Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin n, A i i; fun_prop
  have hg_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (A ^ (2 * p)).trace) :=
    htr_cont.comp (continuous_pow (2 * p))
  refine Integrable.of_bound (hg_cont.measurable.comp_aemeasurable hXm).aestronglyMeasurable
    ((n : ℝ) * ((n : ℝ) * K) ^ (2 * p)) ?_
  filter_upwards [ae_opNorm_le_card_mul hK hK_bdd] with ω hω
  have htr_nn : 0 ≤ ((X ω) ^ (2 * p)).trace := by
    have hH := Matrix.isHermitian_iff_isSymm.mpr (hX_symm ω)
    rw [hH.trace_pow_eq_sum_eigenvalues_pow (2 * p)]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.sum_nonneg fun j _ ↦ (even_two_mul p).pow_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg htr_nn]
  exact (Matrix.trace_pow_two_mul_le_card_mul_opNorm_pow (hX_symm ω) p).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω (2 * p)) (Nat.cast_nonneg n))

private lemma iIndepFun_symmetrizedGaussianMatrix_sym2Lift (M : ℕ) :
    iIndepFun
      (fun (e : Sym2 (Fin M)) W ↦ (isSymm_symmetrizedGaussianMatrix W).sym2Lift e)
      (stdGaussianMatrix M M) := by
  refine (iIndepFun_symmetrizedGaussianMatrix_sym2 M).congr fun e ↦ ae_of_all _ fun W ↦ ?_
  simp [Matrix.IsSymm.sym2Lift_def]

private lemma integrable_symmetrizedGaussianMatrix_entry_pow (M : ℕ) (e : Sym2 (Fin M)) (k : ℕ) :
    Integrable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
      ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ k)
      (stdGaussianMatrix M M) := by
  refine Sym2.ind (fun a b ↦ ?_) e
  have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
      ((isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) ^ k) =
      (fun x : ℝ ↦ x ^ k) ∘ (fun W ↦ symmetrizedGaussianMatrix W a b) :=
    funext fun W ↦ by rw [(isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b]; rfl
  rw [heq]
  have hm : Measurable (fun W : Matrix (Fin M) (Fin M) ℝ ↦ symmetrizedGaussianMatrix W a b) :=
    Matrix.measurable_apply.comp measurable_symmetrizedGaussianMatrix
  have hcont : Continuous (fun x : ℝ ↦ x ^ k) := continuous_pow k
  rw [← integrable_map_measure hcont.aestronglyMeasurable hm.aemeasurable,
    map_symmetrizedGaussianMatrix_apply M a b]
  exact ((memLp_id_gaussianReal (μ := 0) (v := if a = b then 2 else 1)
    k).integrable_norm_pow').mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp [norm_pow])

private lemma integral_symmetrizedGaussianMatrix_trace_pow_two_mul_le (M p : ℕ) (hp : 1 ≤ p) :
    ∫ W, ((symmetrizedGaussianMatrix W) ^ (2 * p)).trace ∂(stdGaussianMatrix M M) ≤
      (M : ℝ) * (2 * Real.sqrt M + 4 * Real.sqrt p) ^ (2 * p) := by
  have htr_int : Integrable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
      ((symmetrizedGaussianMatrix W) ^ (2 * p)).trace) (stdGaussianMatrix M M) := by
    have hr : 1 ≤ 2 * p := by omega
    simp_rw [Matrix.trace_pow_eq_sum_walks_prod_edgeMult hr (isSymm_symmetrizedGaussianMatrix _)]
    refine integrable_finsetSum Finset.univ fun u _ ↦ ?_
    have hind' : iIndepFun
        (fun (e : Sym2 (Fin M)) W ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ Matrix.walkEdgeMult u e)
        (stdGaussianMatrix M M) :=
      (iIndepFun_symmetrizedGaussianMatrix_sym2Lift M).comp
        (fun e x ↦ x ^ Matrix.walkEdgeMult u e) fun _ ↦ (continuous_pow _).measurable
    have hmeas' (e : Sym2 (Fin M)) :
        AEMeasurable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ Matrix.walkEdgeMult u e)
          (stdGaussianMatrix M M) := by
      refine Sym2.ind (fun a b ↦ ?_) e
      have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) ^
            Matrix.walkEdgeMult u s(a, b)) =
          fun W ↦ (symmetrizedGaussianMatrix W a b) ^ Matrix.walkEdgeMult u s(a, b) :=
        funext fun W ↦ by rw [(isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b]
      rw [heq]
      exact ((continuous_pow _).measurable.comp
        (Matrix.measurable_apply.comp measurable_symmetrizedGaussianMatrix)).aemeasurable
    let S := Matrix.walkEdgeFinset u
    suffices Integrable (∏ e ∈ S, fun W : Matrix (Fin M) (Fin M) ℝ ↦
        ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ Matrix.walkEdgeMult u e)
        (stdGaussianMatrix M M) by
      simpa only [Finset.prod_fn] using this
    induction S using Finset.cons_induction with
    | empty => simpa only [Finset.prod_empty, Pi.one_def] using integrable_const (1 : ℝ)
    | cons e s he ih =>
      rw [Finset.prod_cons]
      exact (hind'.indepFun_finsetProd_of_notMem₀ hmeas' he).symm.integrable_mul
        (integrable_symmetrizedGaussianMatrix_entry_pow M e (Matrix.walkEdgeMult u e)) ih
  have hnorm_int : Integrable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
      ‖symmetrizedGaussianMatrix W‖ ^ (2 * p)) (stdGaussianMatrix M M) :=
    htr_int.mono'
      (((continuous_pow (2 * p)).comp (continuous_norm.comp
        continuous_symmetrizedGaussianMatrix)).aestronglyMeasurable)
      (ae_of_all _ fun W ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact Matrix.opNorm_pow_two_mul_le_trace (isSymm_symmetrizedGaussianMatrix W) hp)
  calc ∫ W, ((symmetrizedGaussianMatrix W) ^ (2 * p)).trace ∂(stdGaussianMatrix M M)
      ≤ ∫ W, (M : ℝ) * ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂(stdGaussianMatrix M M) :=
        integral_mono htr_int (hnorm_int.const_mul (M : ℝ)) fun W ↦
          Matrix.trace_pow_two_mul_le_card_mul_opNorm_pow (isSymm_symmetrizedGaussianMatrix W) p
    _ = (M : ℝ) * ∫ W, ‖symmetrizedGaussianMatrix W‖ ^ (2 * p) ∂(stdGaussianMatrix M M) :=
        integral_const_mul _ _
    _ ≤ (M : ℝ) * (2 * Real.sqrt M + 4 * Real.sqrt p) ^ (2 * p) :=
        mul_le_mul_of_nonneg_left
          (integral_opNorm_symmetrizedGaussianMatrix_pow_le M p hp) (Nat.cast_nonneg M)

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hlt : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  exact (sq_le_sq₀ hpos.le zero_le_two).mp (by rw [hsq]; linarith)

end Helpers

/-! ### 2. Bandeira–van Handel Even Trace-Power Moment Bound (Symmetric Entries) -/

section SymmetricMomentBound

/-- **Bandeira–van Handel even trace-power moment bound for symmetric-entry bounded matrices**:
let `X : Ω → Matrix (Fin n) (Fin n) ℝ` be a symmetric random matrix on a probability space `(Ω, μ)`
whose unordered-pair entries are mutually independent and a.e.-measurable, have vanishing odd
moments, satisfy `|X ω i j| ≤ K` a.s. (`0 < K`), and have row-variance sums bounded by `σ ^ 2`
(`0 ≤ σ`). Then for every `1 ≤ p`,
`∫ ω, ((X ω) ^ (2 * p)).trace ∂μ ≤ n * (2 * σ + 8 * K * √p) ^ (2 * p)`. -/
theorem integral_trace_pow_two_mul_le_of_symm_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p : ℕ} (hp : 1 ≤ p)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hind : iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hodd : ∀ (e : Sym2 (Fin n)) (k : ℕ),
      ∫ ω, ((hX_symm ω).sym2Lift e) ^ (2 * k + 1) ∂μ = 0)
    {K σ : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ ≤ (n : ℝ) * (2 * σ + 8 * K * Real.sqrt p) ^ (2 * p) := by
  let M : ℕ := ⌈σ ^ 2 / K ^ 2⌉₊ + p + 1
  have hpM : p + 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMcast : (M : ℝ) = (⌈σ ^ 2 / K ^ 2⌉₊ : ℝ) + (p : ℝ) + 1 := by
    simp only [M]; push_cast; ring
  have hM_lower : σ ^ 2 / K ^ 2 ≤ (M : ℝ) - (p : ℝ) := by
    linarith [Nat.le_ceil (σ ^ 2 / K ^ 2)]
  have hM_upper : (M : ℝ) ≤ σ ^ 2 / K ^ 2 + (p : ℝ) + 2 := by
    linarith [Nat.ceil_lt_add_one (div_nonneg (sq_nonneg σ) (sq_nonneg K))]
  have hr : 1 ≤ 2 * p := by omega
  have hint_X (e : Sym2 (Fin n)) (k : ℕ) (_ : k ≤ 2 * p) :
      Integrable (fun ω ↦ ((hX_symm ω).sym2Lift e) ^ k) μ :=
    integrable_entry_pow_of_ae_abs_le (hmeas e) (ae_abs_sym2Lift_le hX_symm hK_bdd e) k
  have hX_walk := integral_trace_pow_eq_sum_walks hr hX_symm hind hmeas hint_X
  have hG_meas (e : Sym2 (Fin M)) :
      AEMeasurable (fun W : Matrix (Fin M) (Fin M) ℝ ↦
        (isSymm_symmetrizedGaussianMatrix W).sym2Lift e) (stdGaussianMatrix M M) := by
    refine Sym2.ind (fun a b ↦ ?_) e
    have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
        (isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) =
        fun W ↦ symmetrizedGaussianMatrix W a b :=
      funext fun W ↦ (isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b
    rw [heq]
    exact (Matrix.measurable_apply.comp measurable_symmetrizedGaussianMatrix).aemeasurable
  have hG_walk := integral_trace_pow_eq_sum_walks hr isSymm_symmetrizedGaussianMatrix
    (iIndepFun_symmetrizedGaussianMatrix_sym2Lift M) hG_meas
    (fun e k _ ↦ integrable_symmetrizedGaussianMatrix_entry_pow M e k)
  let v : Fin n → Fin n → ℝ := fun i j ↦ ∫ ω, (X ω i j) ^ 2 ∂μ
  have hv_nn (i j : Fin n) : 0 ≤ v i j := integral_nonneg fun _ ↦ sq_nonneg _
  have hv_symm (i j : Fin n) : v i j = v j i :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by
      change (X ω i j) ^ 2 = (X ω j i) ^ 2
      rw [(hX_symm ω).apply j i])
  have hv_le (i j : Fin n) : v i j ≤ K ^ 2 := by
    have hpt : (fun ω ↦ (X ω i j) ^ 2) ≤ᵐ[μ] fun _ ↦ K ^ 2 := by
      filter_upwards [hK_bdd i j] with ω hω
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
    have h2 : Integrable (fun ω ↦ (X ω i j) ^ 2) μ :=
      integrable_entry_pow_of_ae_abs_le (aemeasurable_entry_of_sym2 hX_symm hmeas i j)
        (hK_bdd i j) 2
    exact (integral_mono_ae h2 (integrable_const _) hpt).trans_eq (by simp)
  have hm_even (e : Sym2 (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
      0 ≤ ∫ ω, ((hX_symm ω).sym2Lift e) ^ (2 * k) ∂μ ∧
      ∫ ω, ((hX_symm ω).sym2Lift e) ^ (2 * k) ∂μ ≤
        (1 : ℝ) * Sym2.lift ⟨v, hv_symm⟩ e * K ^ (2 * k - 2) := by
    refine ⟨integral_nonneg fun _ ↦ (even_two_mul k).pow_nonneg _, ?_⟩
    refine Sym2.ind (fun i j ↦ ?_) e
    have heq_X : (fun ω ↦ ((hX_symm ω).sym2Lift s(i, j)) ^ (2 * k)) =
        fun ω ↦ (X ω i j) ^ (2 * k) :=
      funext fun ω ↦ by rw [(hX_symm ω).sym2Lift_mk i j]
    rw [heq_X, Sym2.lift_mk, one_mul]
    have hpt : (fun ω ↦ (X ω i j) ^ (2 * k)) ≤ᵐ[μ] fun ω ↦ (X ω i j) ^ 2 * K ^ (2 * k - 2) := by
      filter_upwards [hK_bdd i j] with ω hω
      have hexp : (X ω i j) ^ (2 * k) = (X ω i j) ^ 2 * (X ω i j) ^ (2 * k - 2) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ 2 * k)]
      have hpow_le : (X ω i j) ^ (2 * k - 2) ≤ K ^ (2 * k - 2) := by
        have h1 : (X ω i j) ^ (2 * k - 2) = |X ω i j| ^ (2 * k - 2) := by
          obtain ⟨m, hm⟩ : Even (2 * k - 2) := ⟨k - 1, by omega⟩
          rw [hm, ← two_mul, pow_mul, pow_mul, sq_abs]
        rw [h1]
        exact pow_le_pow_left₀ (abs_nonneg _) hω _
      rw [hexp]; exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
    have hXm_ij := aemeasurable_entry_of_sym2 hX_symm hmeas i j
    exact (integral_mono_ae (integrable_entry_pow_of_ae_abs_le hXm_ij (hK_bdd i j) (2 * k))
      ((integrable_entry_pow_of_ae_abs_le hXm_ij (hK_bdd i j) 2).mul_const _) hpt).trans_eq
      (integral_mul_const _ _)
  let mKernel : Sym2 (Fin n) → ℕ → ℝ := fun e r ↦
    ∫ ω, ((hX_symm ω).sym2Lift e) ^ r ∂μ
  let gKernel : Sym2 (Fin M) → ℕ → ℝ := fun e r ↦
    ∫ W, ((isSymm_symmetrizedGaussianMatrix W).sym2Lift e) ^ r ∂(stdGaussianMatrix M M)
  have hg_odd (e : Sym2 (Fin M)) (k : ℕ) : gKernel e (2 * k + 1) = 0 :=
    Sym2.ind (fun a b ↦ by
      have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) ^ (2 * k + 1)) =
          fun W ↦ (symmetrizedGaussianMatrix W a b) ^ (2 * k + 1) :=
        funext fun W ↦ by rw [(isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b]
      change ∫ W, _ ∂(stdGaussianMatrix M M) = 0
      rw [heq]; exact integral_symmetrizedGaussianMatrix_pow_odd_eq_zero M a b k) e
  have hg_even (e : Sym2 (Fin M)) (k : ℕ) (_ : 1 ≤ k) : (1 : ℝ) ≤ gKernel e (2 * k) :=
    Sym2.ind (fun a b ↦ by
      have heq : (fun W : Matrix (Fin M) (Fin M) ℝ ↦
          ((isSymm_symmetrizedGaussianMatrix W).sym2Lift s(a, b)) ^ (2 * k)) =
          fun W ↦ (symmetrizedGaussianMatrix W a b) ^ (2 * k) :=
        funext fun W ↦ by rw [(isSymm_symmetrizedGaussianMatrix W).sym2Lift_mk a b]
      change (1 : ℝ) ≤ ∫ W, _ ∂(stdGaussianMatrix M M)
      rw [heq]; exact one_le_integral_symmetrizedGaussianMatrix_pow_two_mul M a b k) e
  have hcomp := sum_walk_prod_le_div_card_mul_sum_walk_prod (n := n) (M := M) (p := p)
    (m := mKernel) (g := gKernel) hp hpM hv_nn hv_symm (sq_nonneg σ) hK hrow hv_le hM_lower
    (c := fun _ ↦ 1) (fun _ ↦ zero_le_one) hodd hg_odd hm_even hg_even
  have hsqrt_M : Real.sqrt (M : ℝ) ≤ σ / K + Real.sqrt 3 * Real.sqrt (p : ℝ) := by
    have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : (σ / K + Real.sqrt 3 * Real.sqrt (p : ℝ)) ^ 2 =
        σ ^ 2 / K ^ 2 + 2 * (σ / K) * (Real.sqrt 3 * Real.sqrt (p : ℝ)) + 3 * (p : ℝ) := by
      rw [add_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (Nat.cast_nonneg p)]
    have hcross : 0 ≤ 2 * (σ / K) * (Real.sqrt 3 * Real.sqrt (p : ℝ)) := by positivity
    linarith
  have hscale : K * (2 * Real.sqrt (M : ℝ) + 4 * Real.sqrt (p : ℝ)) ≤
      2 * σ + 8 * K * Real.sqrt (p : ℝ) := by
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h1 : 2 * Real.sqrt (M : ℝ) + 4 * Real.sqrt (p : ℝ) ≤
        2 * (σ / K) + 8 * Real.sqrt (p : ℝ) := by
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    calc K * (2 * Real.sqrt (M : ℝ) + 4 * Real.sqrt (p : ℝ))
        ≤ K * (2 * (σ / K) + 8 * Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = 2 * σ + 8 * K * Real.sqrt (p : ℝ) := by field_simp [hK.ne']
  calc ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ
      ≤ (n : ℝ) * K ^ (2 * p) / (M : ℝ) *
          ∫ W, ((symmetrizedGaussianMatrix W) ^ (2 * p)).trace ∂(stdGaussianMatrix M M) := by
        rw [hX_walk, hG_walk]; exact hcomp
    _ ≤ (n : ℝ) * K ^ (2 * p) / (M : ℝ) *
          ((M : ℝ) * (2 * Real.sqrt (M : ℝ) + 4 * Real.sqrt (p : ℝ)) ^ (2 * p)) :=
        mul_le_mul_of_nonneg_left
          (integral_symmetrizedGaussianMatrix_trace_pow_two_mul_le M p hp) (by positivity)
    _ = (n : ℝ) * (K * (2 * Real.sqrt (M : ℝ) + 4 * Real.sqrt (p : ℝ))) ^ (2 * p) := by
        rw [mul_pow]; field_simp [hM_pos.ne']
    _ ≤ (n : ℝ) * (2 * σ + 8 * K * Real.sqrt (p : ℝ)) ^ (2 * p) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale (2 * p))
          (Nat.cast_nonneg n)

/-- **Symmetric-law corollary of `integral_trace_pow_two_mul_le_of_symm_bounded`**: replaces the
explicit odd-moment vanishing hypothesis with distributional symmetry
`μ.map (-E_X e) = μ.map (E_X e)` of each unordered-pair entry. -/
theorem integral_trace_pow_two_mul_le_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p : ℕ} (hp : 1 ≤ p)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hind : iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hsym : ∀ e : Sym2 (Fin n),
      μ.map (fun ω ↦ -(hX_symm ω).sym2Lift e) = μ.map (fun ω ↦ (hX_symm ω).sym2Lift e))
    {K σ : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ ≤ (n : ℝ) * (2 * σ + 8 * K * Real.sqrt p) ^ (2 * p) :=
  integral_trace_pow_two_mul_le_of_symm_bounded hp hX_symm hind hmeas
    (fun e k ↦ integral_pow_odd_eq_zero_of_map_neg_eq (hmeas e) (hsym e) k)
    hK hσ hK_bdd hrow

end SymmetricMomentBound

/-! ### 3. Symmetrization for General Centered Bounded Random Matrices (Remark 3.13) -/

section CenteredSymmetrization

private lemma iIndepFun_prod_diff {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ι → Ω → ℝ} (hind : iIndepFun f μ)
    (hmeas : ∀ i, AEMeasurable (f i) μ) :
    iIndepFun (fun i (z : Ω × Ω) ↦ f i z.1 - f i z.2) (μ.prod μ) := by
  classical
  let g : ι ⊕ ι → Ω × Ω → ℝ := fun s z ↦
    match s with
    | Sum.inl i => f i z.1
    | Sum.inr i => f i z.2
  have hg_ind : iIndepFun g (μ.prod μ) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let S₁ : Finset ι := S.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    let S₂ : Finset ι := S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    have hS_eq : S = S₁.image Sum.inl ∪ S₂.image Sum.inr := by
      ext s; cases s <;> simp [S₁, S₂]
    have hdisj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rcases Finset.mem_image.mp hs₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hs₂ with ⟨_, _, h⟩
      cases h
    have hinter : (⋂ s ∈ S, g s ⁻¹' sets s) =
        (⋂ i ∈ S₁, f i ⁻¹' sets (Sum.inl i)) ×ˢ (⋂ j ∈ S₂, f j ⁻¹' sets (Sum.inr j)) := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod]
      constructor
      · intro h
        exact ⟨fun i hi ↦ h (Sum.inl i) (Finset.mem_preimage.mp hi),
          fun j hj ↦ h (Sum.inr j) (Finset.mem_preimage.mp hj)⟩
      · rintro ⟨h₁, h₂⟩ s hs
        cases s with
        | inl i => exact h₁ i (Finset.mem_preimage.mpr hs)
        | inr j => exact h₂ j (Finset.mem_preimage.mpr hs)
    have hprod_eq : ∏ s ∈ S, (μ.prod μ) (g s ⁻¹' sets s) =
        (∏ i ∈ S₁, μ (f i ⁻¹' sets (Sum.inl i))) * (∏ j ∈ S₂, μ (f j ⁻¹' sets (Sum.inr j))) := by
      conv_lhs => rw [hS_eq, Finset.prod_union hdisj]
      rw [Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hpre : g (Sum.inl i) ⁻¹' sets (Sum.inl i) = (f i ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ :=
          by ext ⟨_, _⟩; simp [g]
        rw [hpre, Measure.prod_prod, measure_univ, mul_one]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hpre : g (Sum.inr j) ⁻¹' sets (Sum.inr j) = Set.univ ×ˢ (f j ⁻¹' sets (Sum.inr j)) :=
          by ext ⟨_, _⟩; simp [g]
        rw [hpre, Measure.prod_prod, measure_univ, one_mul]
    rw [hinter, Measure.prod_prod, hprod_eq,
      hind.measure_inter_preimage_eq_mul S₁
        (fun i hi ↦ hsets (Sum.inl i) (Finset.mem_preimage.mp hi)),
      hind.measure_inter_preimage_eq_mul S₂
        (fun j hj ↦ hsets (Sum.inr j) (Finset.mem_preimage.mp hj))]
  have hg_meas : ∀ s : ι ⊕ ι, AEMeasurable (g s) (μ.prod μ) := fun s ↦ by
    cases s with
    | inl i => exact (hmeas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    | inr i => exact (hmeas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  let B : ι → Finset (ι ⊕ ι) := fun i ↦ {Sum.inl i, Sum.inr i}
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
    change Disjoint (B i) (B j); rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with h | h
    · exact hij (Sum.inl_injective h)
    · cases h
    · cases h
    · exact hij (Sum.inr_injective h)
  have hblocks := hg_ind.finsets_comp hg_meas B hB_disj
  have hmem₁ (i : ι) : Sum.inl i ∈ B i := by simp [B]
  have hmem₂ (i : ι) : Sum.inr i ∈ B i := by simp [B]
  let subOp (i : ι) (u : B i → ℝ) : ℝ := u ⟨Sum.inl i, hmem₁ i⟩ - u ⟨Sum.inr i, hmem₂ i⟩
  exact hblocks.comp subOp fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- **Symmetrized Bandeira–van Handel even trace-power moment bound for centered bounded matrices**
(Bandeira–van Handel Remark 3.13): if `X : Ω → Matrix (Fin n) (Fin n) ℝ` is symmetric with
mutually independent a.e.-measurable unordered-pair entries, centered entries
(`∫ ω, X ω i j ∂μ = 0`), uniform entry bound `|X ω i j| ≤ K` a.s. (`0 < K`), and row-variance
bound `∑ j, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2` (`0 ≤ σ`), then for every `1 ≤ p`,
`∫ ω, ((X ω) ^ (2 * p)).trace ∂μ ≤ n * (2 * √2 * σ + 16 * K * √p) ^ (2 * p)`. -/
theorem integral_trace_pow_two_mul_le_of_centered_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p : ℕ} (hp : 1 ≤ p)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hind : iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hcenter : ∀ i j : Fin n, ∫ ω, X ω i j ∂μ = 0)
    {K σ : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ ≤
      (n : ℝ) * (2 * Real.sqrt 2 * σ + 16 * K * Real.sqrt p) ^ (2 * p) := by
  let D : Ω × Ω → Matrix (Fin n) (Fin n) ℝ := fun z ↦ X z.1 - X z.2
  have hD_symm (z : Ω × Ω) : (D z).IsSymm := (hX_symm z.1).sub (hX_symm z.2)
  have hX_meas : AEMeasurable X μ := aemeasurable_matrix_of_sym2 hX_symm hmeas
  have hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ (n : ℝ) * K := ae_opNorm_le_card_mul hK.le hK_bdd
  have hX_int : Integrable X μ :=
    Integrable.of_bound hX_meas.aestronglyMeasurable ((n : ℝ) * K) hX_bdd
  have hX_int_zero : ∫ ω, X ω ∂μ = 0 := by
    ext i j
    let evalCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun A ↦ A i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := (continuous_apply j).comp (continuous_apply i) }
    have hev : evalCLM (∫ ω, X ω ∂μ) = ∫ ω, evalCLM (X ω) ∂μ :=
      (ContinuousLinearMap.integral_comp_comm evalCLM hX_int).symm
    exact hev.trans (hcenter i j)
  have hD_meas (e : Sym2 (Fin n)) :
      AEMeasurable (fun z : Ω × Ω ↦ (hD_symm z).sym2Lift e) (μ.prod μ) := by
    refine Sym2.ind (fun i j ↦ ?_) e
    have heq : (fun z : Ω × Ω ↦ (hD_symm z).sym2Lift s(i, j)) =
        ((fun ω ↦ X ω i j) ∘ Prod.fst) - ((fun ω ↦ X ω i j) ∘ Prod.snd) :=
      funext fun z ↦ (hD_symm z).sym2Lift_mk i j
    rw [heq]
    have hmi := aemeasurable_entry_of_sym2 hX_symm hmeas i j
    exact (hmi.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hmi.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hD_ind : iIndepFun
      (fun (e : Sym2 (Fin n)) z ↦ (hD_symm z).sym2Lift e) (μ.prod μ) := by
    refine (iIndepFun_prod_diff hind hmeas).congr fun e ↦ ae_of_all _ fun z ↦ ?_
    dsimp only
    refine Sym2.ind (fun i j ↦ ?_) e
    rw [(hX_symm z.1).sym2Lift_mk i j, (hX_symm z.2).sym2Lift_mk i j,
      (hD_symm z).sym2Lift_mk i j]; rfl
  have hD_sym_law (e : Sym2 (Fin n)) :
      (μ.prod μ).map (fun z : Ω × Ω ↦ -(hD_symm z).sym2Lift e) =
      (μ.prod μ).map (fun z : Ω × Ω ↦ (hD_symm z).sym2Lift e) := by
    refine Sym2.ind (fun i j ↦ ?_) e
    let f : Ω × Ω → ℝ := fun z ↦ X z.1 i j - X z.2 i j
    have hf_eq : (fun z : Ω × Ω ↦ (hD_symm z).sym2Lift s(i, j)) = f :=
      funext fun z ↦ (hD_symm z).sym2Lift_mk i j
    have hf_neg_eq : (fun z : Ω × Ω ↦ -(hD_symm z).sym2Lift s(i, j)) = f ∘ Prod.swap :=
      funext fun z ↦ by rw [(hD_symm z).sym2Lift_mk i j]; simp [f, D]
    have hf_meas : AEMeasurable f (μ.prod μ) := by simpa only [hf_eq] using hD_meas s(i, j)
    rw [hf_eq, hf_neg_eq, ← AEMeasurable.map_map_of_aemeasurable
      (by rwa [Measure.measurePreserving_swap.map_eq]) measurable_swap.aemeasurable,
      Measure.measurePreserving_swap.map_eq]
  have hD_bdd (i j : Fin n) : ∀ᵐ z ∂(μ.prod μ), |D z i j| ≤ 2 * K := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hK_bdd i j),
      Measure.quasiMeasurePreserving_snd.ae (hK_bdd i j)] with z hz₁ hz₂
    calc |D z i j| = |X z.1 i j - X z.2 i j| := rfl
      _ ≤ |X z.1 i j| + |X z.2 i j| := abs_sub _ _
      _ ≤ K + K := add_le_add hz₁ hz₂
      _ = 2 * K := by ring
  have hD_var (i j : Fin n) :
      ∫ z, (D z i j) ^ 2 ∂(μ.prod μ) = 2 * ∫ ω, (X ω i j) ^ 2 ∂μ := by
    let g₁ : Ω → ℝ := fun ω ↦ X ω i j
    have hXm_ij : AEMeasurable g₁ μ := aemeasurable_entry_of_sym2 hX_symm hmeas i j
    have hint1 : Integrable g₁ μ := by
      simpa only [pow_one] using integrable_entry_pow_of_ae_abs_le hXm_ij (hK_bdd i j) 1
    have hint2 : Integrable (fun ω ↦ g₁ ω ^ 2) μ :=
      integrable_entry_pow_of_ae_abs_le hXm_ij (hK_bdd i j) 2
    have h1_int : Integrable (fun z : Ω × Ω ↦ g₁ z.1 ^ 2) (μ.prod μ) := hint2.comp_fst μ
    have h2_int : Integrable (fun z : Ω × Ω ↦ g₁ z.2 ^ 2) (μ.prod μ) := hint2.comp_snd μ
    have hcross_int : Integrable (fun z : Ω × Ω ↦ 2 * (g₁ z.1 * g₁ z.2)) (μ.prod μ) :=
      (hint1.mul_prod hint1).const_mul 2
    have hcr : ∫ z : Ω × Ω, 2 * (g₁ z.1 * g₁ z.2) ∂(μ.prod μ) = 0 := by
      rw [integral_const_mul, integral_prod_mul g₁ g₁, hcenter i j, mul_zero, mul_zero]
    have hi1 : ∫ z : Ω × Ω, g₁ z.1 ^ 2 ∂(μ.prod μ) = ∫ ω, g₁ ω ^ 2 ∂μ := by
      rw [integral_prod _ h1_int]; simp
    have hi2 : ∫ z : Ω × Ω, g₁ z.2 ^ 2 ∂(μ.prod μ) = ∫ ω, g₁ ω ^ 2 ∂μ := by
      rw [integral_prod _ h2_int]; simp
    calc ∫ z : Ω × Ω, (D z i j) ^ 2 ∂(μ.prod μ)
        = ∫ z : Ω × Ω, ((g₁ z.1 ^ 2 + g₁ z.2 ^ 2) - 2 * (g₁ z.1 * g₁ z.2)) ∂(μ.prod μ) :=
          integral_congr_ae (ae_of_all _ fun z ↦ by simp only [D, g₁, Matrix.sub_apply]; ring)
      _ = (∫ z : Ω × Ω, (g₁ z.1 ^ 2 + g₁ z.2 ^ 2) ∂(μ.prod μ)) -
            ∫ z : Ω × Ω, 2 * (g₁ z.1 * g₁ z.2) ∂(μ.prod μ) :=
          integral_sub (h1_int.add h2_int) hcross_int
      _ = (∫ z : Ω × Ω, g₁ z.1 ^ 2 ∂(μ.prod μ)) + (∫ z : Ω × Ω, g₁ z.2 ^ 2 ∂(μ.prod μ)) - 0 := by
          rw [integral_add h1_int h2_int, hcr]
      _ = 2 * ∫ ω, (X ω i j) ^ 2 ∂μ := by rw [hi1, hi2, sub_zero, two_mul]
  have hD_row (i : Fin n) :
      ∑ j : Fin n, ∫ z, (D z i j) ^ 2 ∂(μ.prod μ) ≤ (Real.sqrt 2 * σ) ^ 2 := by
    simp_rw [hD_var]
    rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt zero_le_two]
    exact mul_le_mul_of_nonneg_left (hrow i) zero_le_two
  have hjensen (ω₁ : Ω) :
      ((X ω₁) ^ (2 * p)).trace ≤ ∫ ω₂, ((X ω₁ - X ω₂) ^ (2 * p)).trace ∂μ := by
    have hmean_eq : ∫ ω₂, (X ω₁ - X ω₂) ∂μ = X ω₁ := by
      rw [integral_sub (integrable_const (X ω₁)) hX_int, integral_const, hX_int_zero,
        probReal_univ, one_smul, sub_zero]
    have hbdd_sub : ∃ B : ℝ, ∀ᵐ ω₂ ∂μ, ‖X ω₁ - X ω₂‖ ≤ B :=
      ⟨‖X ω₁‖ + (n : ℝ) * K, by
        filter_upwards [hX_bdd] with ω₂ hω₂
        have htri := norm_sub_le (X ω₁) (X ω₂)
        linarith⟩
    have hmeas_sub : AEMeasurable (fun ω₂ ↦ X ω₁ - X ω₂) μ := aemeasurable_const.sub hX_meas
    have hjen := Matrix.trace_pow_two_mul_integral_le hp hmeas_sub hbdd_sub
      (ae_of_all _ fun ω₂ ↦ (hX_symm ω₁).sub (hX_symm ω₂))
    rwa [hmean_eq] at hjen
  have htrX_int := integrable_trace_pow_two_mul_of_ae_abs_le hX_symm hmeas hK.le hK_bdd p
  have htrD_int :=
    integrable_trace_pow_two_mul_of_ae_abs_le hD_symm hD_meas (by positivity) hD_bdd p
  have hstep1 : ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ ≤ ∫ z, ((D z) ^ (2 * p)).trace ∂(μ.prod μ) := by
    rw [integral_prod _ htrD_int]
    exact integral_mono htrX_int htrD_int.integral_prod_left hjensen
  have hstep2 := integral_trace_pow_two_mul_le_of_map_neg_eq hp hD_symm hD_ind hD_meas hD_sym_law
    (K := 2 * K) (σ := Real.sqrt 2 * σ) (by positivity) (by positivity) hD_bdd hD_row
  have hconst_eq : 2 * (Real.sqrt 2 * σ) + 8 * (2 * K) * Real.sqrt p =
      2 * Real.sqrt 2 * σ + 16 * K * Real.sqrt p := by ring
  exact hstep1.trans (hstep2.trans_eq (by rw [hconst_eq]))

end CenteredSymmetrization

/-! ### 4. Sharp Exponential Operator-Norm Tail Bounds (Corollary 3.12 & Remark 3.13) -/

section TailBounds

/-- Explicit tail-scale constant `128 * (1 + ε)² / log (1 + ε)` for the symmetric-entry
Bandeira–van Handel exponential operator-norm tail bound. -/
def bandeiraTailConstSymm (ε : ℝ) : ℝ :=
  128 * (1 + ε) ^ 2 / Real.log (1 + ε)

/-- Definitional unfolding of `ProbabilityTheory.bandeiraTailConstSymm`. -/
theorem bandeiraTailConstSymm_def (ε : ℝ) :
    bandeiraTailConstSymm ε = 128 * (1 + ε) ^ 2 / Real.log (1 + ε) := by rfl

/-- Explicit tail-scale constant `512 * (1 + ε)² / log (1 + ε)` for the general centered
Bandeira–van Handel exponential operator-norm tail bound. -/
def bandeiraTailConstCentered (ε : ℝ) : ℝ :=
  512 * (1 + ε) ^ 2 / Real.log (1 + ε)

/-- Definitional unfolding of `ProbabilityTheory.bandeiraTailConstCentered`. -/
theorem bandeiraTailConstCentered_def (ε : ℝ) :
    bandeiraTailConstCentered ε = 512 * (1 + ε) ^ 2 / Real.log (1 + ε) := by rfl

/-- `bandeiraTailConstSymm ε` is strictly positive for every `0 < ε`. -/
theorem bandeiraTailConstSymm_pos {ε : ℝ} (hε : 0 < ε) : 0 < bandeiraTailConstSymm ε := by
  rw [bandeiraTailConstSymm_def]
  exact div_pos (by positivity) (Real.log_pos (by linarith))

/-- `bandeiraTailConstCentered ε` is strictly positive for every `0 < ε`. -/
theorem bandeiraTailConstCentered_pos {ε : ℝ} (hε : 0 < ε) : 0 < bandeiraTailConstCentered ε := by
  rw [bandeiraTailConstCentered_def]
  exact div_pos (by positivity) (Real.log_pos (by linarith))

private lemma measureReal_eq_zero_of_ae_notMem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∉ s) : μ.real s = 0 := by
  have hmeas0 : μ s = 0 := by
    have h' : μ {ω | ¬ ω ∉ s} = 0 := ae_iff.mp h
    have hset : {ω | ¬ ω ∉ s} = s := by ext ω; exact not_not
    rwa [hset] at h'
  simp [Measure.real, hmeas0]

private lemma measureReal_opNorm_ge_le_fin1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix (Fin 1) (Fin 1) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hmeas : ∀ e : Sym2 (Fin 1), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    {K σ a b ε t : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ) (ha : 2 ≤ a) (hb : 8 ≤ b)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (ht : 0 ≤ t)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hrow : ∀ i : Fin 1, ∑ j : Fin 1, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) :
    μ.real {ω | (1 + ε) * (a * σ) + t ≤ ‖X ω‖} ≤
      Real.exp (-(t ^ 2) / ((2 * b ^ 2 * (1 + ε) ^ 2 / Real.log (1 + ε)) * K ^ 2)) := by
  have ha_pos : 0 < a := by linarith
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  set C : ℝ := 2 * b ^ 2 * (1 + ε) ^ 2 / Real.log (1 + ε)
  have hnorm_ae : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ K := by
    simpa only [Nat.cast_one, one_mul] using ae_opNorm_le_card_mul hK.le hK_bdd
  by_cases hgt : K < (1 + ε) * (a * σ) + t
  · rw [measureReal_eq_zero_of_ae_notMem (by
      filter_upwards [hnorm_ae] with ω hω hmem
      exact not_le_of_gt hgt (hmem.trans hω))]
    exact (Real.exp_pos _).le
  · push Not at hgt
    have ht_le_K : t ≤ K := by
      have : 0 ≤ (1 + ε) * (a * σ) := by positivity
      linarith
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(t ^ 2) / (C * K ^ 2)) := by
      have hlog_le : Real.log (1 + ε) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos h1ε_pos]
      have hC_ge : 2 ≤ C := by
        dsimp only [C]
        rw [le_div_iff₀ hlog_pos]
        have h1ε_ge : (1 : ℝ) ≤ (1 + ε) ^ 2 := by nlinarith
        have hb2 : (64 : ℝ) ≤ b ^ 2 := by nlinarith
        nlinarith
      have harg_le : t ^ 2 / (C * K ^ 2) ≤ 1 / 2 := by
        have ht2 : t ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ ht ht_le_K 2
        have hK2 : 0 < K ^ 2 := pow_pos hK 2
        calc t ^ 2 / (C * K ^ 2) ≤ K ^ 2 / (C * K ^ 2) :=
              div_le_div_of_nonneg_right ht2 (by positivity)
          _ = 1 / C := by field_simp [hK2.ne']
          _ ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hC_ge
      have hhalf_exp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) exp_half_le_two
      have hneg : -(1 / 2 : ℝ) ≤ -(t ^ 2) / (C * K ^ 2) := by
        have : -(t ^ 2) / (C * K ^ 2) = -(t ^ 2 / (C * K ^ 2)) := by ring
        linarith
      exact hhalf_exp.trans (Real.exp_le_exp.mpr hneg)
    have hint2 : Integrable (fun ω ↦ (X ω 0 0) ^ 2) μ :=
      integrable_entry_pow_of_ae_abs_le (aemeasurable_entry_of_sym2 hX_symm hmeas 0 0)
        (hK_bdd 0 0) 2
    rcases hσ.eq_or_lt with rfl | hσ_pos
    · have hv0 : ∫ ω, (X ω 0 0) ^ 2 ∂μ = 0 := by
        have hle0 := hrow 0
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          zero_pow (by decide : 2 ≠ 0)] at hle0
        exact le_antisymm hle0 (integral_nonneg fun _ ↦ sq_nonneg _)
      have hX0_ae : ∀ᵐ ω ∂μ, X ω 0 0 = 0 := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint2).mp hv0]
          with ω hω
        exact sq_eq_zero_iff.mp hω
      rcases ht.eq_or_lt with rfl | ht_pos
      · simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
        exact measureReal_le_one
      · rw [measureReal_eq_zero_of_ae_notMem (by
          filter_upwards [hX0_ae] with ω hω hmem
          have hmat0 : X ω = 0 := by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact hω
          have hmem' : t ≤ ‖X ω‖ := by simpa only [Set.mem_ofPred_eq, mul_zero, zero_add] using hmem
          rw [hmat0, norm_zero] at hmem'
          exact not_lt_of_ge hmem' ht_pos)]
        exact (Real.exp_pos _).le
    · have hvar_le : ∫ ω, (X ω 0 0) ^ 2 ∂μ ≤ σ ^ 2 := by
        simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hrow 0
      have hsub : {ω | (1 + ε) * (a * σ) + t ≤ ‖X ω‖} ⊆ {ω | (a * σ) ^ 2 ≤ (X ω 0 0) ^ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hnorm_eq : ‖X ω‖ ≤ |X ω 0 0| := by
          simpa only [Nat.cast_one, one_mul] using opNorm_le_card_mul_of_abs_le (A := X ω)
            (K := |X ω 0 0|) (abs_nonneg _) fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]
        have h1 : a * σ ≤ |X ω 0 0| := by
          have haσ : 0 ≤ a * σ := mul_nonneg ha_pos.le hσ_pos.le
          have h2 : a * σ ≤ (1 + ε) * (a * σ) + t := by nlinarith
          exact h2.trans (hω.trans hnorm_eq)
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h1 2
      have hcheb : μ.real {ω | (a * σ) ^ 2 ≤ (X ω 0 0) ^ 2} ≤ 1 / 4 := by
        have hm := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω ↦ sq_nonneg (X ω 0 0)) hint2 ((a * σ) ^ 2)
        have haσ2 : 0 < (a * σ) ^ 2 := pow_pos (mul_pos ha_pos hσ_pos) 2
        have hle1 : μ.real {ω | (a * σ) ^ 2 ≤ (X ω 0 0) ^ 2} ≤ σ ^ 2 / (a * σ) ^ 2 := by
          rw [le_div_iff₀ haσ2, mul_comm]; exact hm.trans hvar_le
        have hle2 : σ ^ 2 / (a * σ) ^ 2 ≤ 1 / 4 := by
          rw [mul_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          have ha2 : (4 : ℝ) ≤ a ^ 2 := by nlinarith
          nlinarith [sq_nonneg σ]
        exact hle1.trans hle2
      exact ((measureReal_mono hsub).trans hcheb).trans
        ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hexp_ge)

private lemma measureReal_opNorm_ge_le_of_trace_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    {K σ a b ε t : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ) (ha : 2 ≤ a) (hb : 8 ≤ b)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (ht : 0 ≤ t)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2)
    (hmom : ∀ p : ℕ, 1 ≤ p →
      ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ ≤ (n : ℝ) * (a * σ + b * K * Real.sqrt p) ^ (2 * p)) :
    μ.real {ω | (1 + ε) * (a * σ) + t ≤ ‖X ω‖} ≤
      (n : ℝ) * Real.exp (-(t ^ 2) / ((2 * b ^ 2 * (1 + ε) ^ 2 / Real.log (1 + ε)) * K ^ 2)) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  set C : ℝ := 2 * b ^ 2 * (1 + ε) ^ 2 / Real.log (1 + ε)
  have harg_eq :
      t ^ 2 / (C * K ^ 2) = (1 / 2) * (t / (b * (1 + ε) * K)) ^ 2 * Real.log (1 + ε) := by
    dsimp only [C]
    field_simp [hb_pos.ne', h1ε_pos.ne', hK.ne', hlog_pos.ne']
  let p : ℕ := ⌊(t / (b * (1 + ε) * K)) ^ 2⌋₊
  by_cases hp : 1 ≤ p
  · have hp_le : (p : ℝ) ≤ (t / (b * (1 + ε) * K)) ^ 2 := Nat.floor_le (sq_nonneg _)
    have h2p_ge : (t / (b * (1 + ε) * K)) ^ 2 ≤ 2 * (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith [Nat.lt_floor_add_one ((t / (b * (1 + ε) * K)) ^ 2)]
    have hsqrt_p : Real.sqrt (p : ℝ) ≤ t / (b * (1 + ε) * K) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hp_le⟩
    set θ : ℝ := (1 + ε) * (a * σ) + t
    have hnum_le : a * σ + b * K * Real.sqrt (p : ℝ) ≤ θ / (1 + ε) := by
      have hterm : b * K * Real.sqrt (p : ℝ) ≤ t / (1 + ε) := by
        calc b * K * Real.sqrt (p : ℝ)
            ≤ b * K * (t / (b * (1 + ε) * K)) := mul_le_mul_of_nonneg_left hsqrt_p (by positivity)
          _ = t / (1 + ε) := by field_simp [hb_pos.ne', h1ε_pos.ne', hK.ne']
      dsimp only [θ]
      rw [add_div, mul_div_cancel_left₀ _ h1ε_pos.ne']; linarith
    have hθ_pos : 0 < θ := by
      have ht_pos : 0 < t := by
        by_contra hle
        have ht0 : t = 0 := le_antisymm (not_lt.mp hle) ht
        have hp0 : p = 0 := by simp [p, ht0]
        omega
      have : 0 ≤ (1 + ε) * (a * σ) := by positivity
      linarith
    have hnorm_int := integrable_opNorm_pow_of_ae_abs_le hX_symm hmeas hK.le hK_bdd (2 * p)
    have htr_int := integrable_trace_pow_two_mul_of_ae_abs_le hX_symm hmeas hK.le hK_bdd p
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ pow_nonneg (norm_nonneg (X ω)) (2 * p)) hnorm_int (θ ^ (2 * p))
    have hdiv : μ.real {ω | θ ≤ ‖X ω‖} ≤ (∫ ω, ((X ω) ^ (2 * p)).trace ∂μ) / θ ^ (2 * p) := by
      rw [le_div_iff₀ (pow_pos hθ_pos (2 * p)), mul_comm]
      calc θ ^ (2 * p) * μ.real {ω | θ ≤ ‖X ω‖}
          ≤ θ ^ (2 * p) * μ.real {ω | θ ^ (2 * p) ≤ ‖X ω‖ ^ (2 * p)} :=
            mul_le_mul_of_nonneg_left
              (measureReal_mono fun ω hω ↦ pow_le_pow_left₀ hθ_pos.le hω (2 * p))
              (pow_nonneg hθ_pos.le _)
        _ ≤ ∫ ω, ‖X ω‖ ^ (2 * p) ∂μ := hmarkov
        _ ≤ ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ :=
            integral_mono hnorm_int htr_int fun ω ↦
              Matrix.opNorm_pow_two_mul_le_trace (hX_symm ω) hp
    have hprob_le : μ.real {ω | θ ≤ ‖X ω‖} ≤ (n : ℝ) * ((1 + ε) ^ (2 * p))⁻¹ := by
      calc μ.real {ω | θ ≤ ‖X ω‖}
          ≤ (∫ ω, ((X ω) ^ (2 * p)).trace ∂μ) / θ ^ (2 * p) := hdiv
        _ ≤ ((n : ℝ) * (a * σ + b * K * Real.sqrt (p : ℝ)) ^ (2 * p)) / θ ^ (2 * p) :=
            div_le_div_of_nonneg_right (hmom p hp) (pow_nonneg hθ_pos.le _)
        _ ≤ ((n : ℝ) * (θ / (1 + ε)) ^ (2 * p)) / θ ^ (2 * p) := by gcongr
        _ = (n : ℝ) * ((1 + ε) ^ (2 * p))⁻¹ := by
            rw [div_pow]
            field_simp [pow_ne_zero (2 * p) hθ_pos.ne', pow_ne_zero (2 * p) h1ε_pos.ne']
    have hexp_eq : ((1 + ε) ^ (2 * p))⁻¹ = Real.exp (-(2 * (p : ℝ) * Real.log (1 + ε))) := by
      rw [Real.exp_neg, show 2 * (p : ℝ) * Real.log (1 + ε) = ((2 * p : ℕ) : ℝ) * Real.log (1 + ε)
          by push_cast; ring, exp_natCast_mul, Real.exp_log h1ε_pos]
    have hexp_le : Real.exp (-(2 * (p : ℝ) * Real.log (1 + ε))) ≤
        Real.exp (-(t ^ 2) / (C * K ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have harg : t ^ 2 / (C * K ^ 2) ≤ 2 * (p : ℝ) * Real.log (1 + ε) := by
        rw [harg_eq]
        have hhalf : (1 / 2 : ℝ) * (t / (b * (1 + ε) * K)) ^ 2 ≤ 2 * (p : ℝ) := by
          linarith [sq_nonneg (t / (b * (1 + ε) * K))]
        exact mul_le_mul_of_nonneg_right hhalf hlog_pos.le
      have : -(t ^ 2) / (C * K ^ 2) = -(t ^ 2 / (C * K ^ 2)) := by ring
      linarith
    exact hprob_le.trans (by
      rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n))
  · have hp0 : p = 0 := by omega
    have ht_small : (t / (b * (1 + ε) * K)) ^ 2 < 1 := by
      have hlt := Nat.lt_floor_add_one ((t / (b * (1 + ε) * K)) ^ 2)
      have hp0' : (⌊(t / (b * (1 + ε) * K)) ^ 2⌋₊ : ℝ) = 0 := by exact_mod_cast hp0
      linarith
    by_cases hn2 : 2 ≤ n
    · have harg_le : t ^ 2 / (C * K ^ 2) ≤ Real.log 2 := by
        rw [harg_eq]
        have hlog_le : Real.log (1 + ε) ≤ Real.log 2 := Real.log_le_log h1ε_pos (by linarith)
        have hlt1 : (1 / 2 : ℝ) * (t / (b * (1 + ε) * K)) ^ 2 ≤ 1 := by linarith
        exact (mul_le_mul hlt1 hlog_le hlog_pos.le zero_le_one).trans_eq (one_mul _)
      have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(t ^ 2) / (C * K ^ 2)) := by
        have hneg : -Real.log 2 ≤ -(t ^ 2) / (C * K ^ 2) := by
          have : -(t ^ 2) / (C * K ^ 2) = -(t ^ 2 / (C * K ^ 2)) := by ring
          linarith
        calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
          _ ≤ Real.exp (-(t ^ 2) / (C * K ^ 2)) := Real.exp_le_exp.mpr hneg
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      calc μ.real {ω | (1 + ε) * (a * σ) + t ≤ ‖X ω‖}
          ≤ 1 := measureReal_le_one
        _ ≤ (n : ℝ) * (1 / 2) := by linarith
        _ ≤ (n : ℝ) * Real.exp (-(t ^ 2) / (C * K ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_ge (Nat.cast_nonneg n)
    · have hn1 : n = 1 := by omega
      subst hn1
      simpa only [Nat.cast_one, one_mul] using
        measureReal_opNorm_ge_le_fin1 hX_symm hmeas hK hσ ha hb hε0 hε1 ht hK_bdd hrow

/-- **Bandeira–van Handel exponential operator-norm tail bound for symmetric-entry bounded
matrices** (Corollary 3.12): for `1 ≤ n`, `0 < ε ≤ 1 / 2`, and `0 ≤ t`,
`μ.real {ω | (1 + ε) * 2 * σ + t ≤ ‖X ω‖} ≤ n * exp (-t² / (bandeiraTailConstSymm ε * K²))`. -/
theorem measureReal_opNorm_ge_le_of_symm_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hind : iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hodd : ∀ (e : Sym2 (Fin n)) (k : ℕ),
      ∫ ω, ((hX_symm ω).sym2Lift e) ^ (2 * k + 1) ∂μ = 0)
    {K σ ε t : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (ht : 0 ≤ t)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) :
    μ.real {ω | (1 + ε) * 2 * σ + t ≤ ‖X ω‖} ≤
      (n : ℝ) * Real.exp (-(t ^ 2) / (bandeiraTailConstSymm ε * K ^ 2)) := by
  have hraw := measureReal_opNorm_ge_le_of_trace_moment hn hX_symm hmeas hK hσ
    (a := 2) (b := 8) le_rfl le_rfl hε0 hε1 ht hK_bdd hrow
    (fun p hp ↦ integral_trace_pow_two_mul_le_of_symm_bounded hp hX_symm hind hmeas hodd
      hK hσ hK_bdd hrow)
  have hconst : 2 * (8 : ℝ) ^ 2 * (1 + ε) ^ 2 / Real.log (1 + ε) = bandeiraTailConstSymm ε := by
    rw [bandeiraTailConstSymm_def]; ring
  have hset : {ω | (1 + ε) * 2 * σ + t ≤ ‖X ω‖} = {ω | (1 + ε) * (2 * σ) + t ≤ ‖X ω‖} := by
    ext ω; simp only [Set.mem_ofPred_eq, mul_assoc]
  rwa [hset, ← hconst]

/-- **Bandeira–van Handel exponential operator-norm tail bound for general centered bounded
matrices** (Remark 3.13): for `1 ≤ n`, `0 < ε ≤ 1 / 2`, and `0 ≤ t`,
`μ.real {ω | (1 + ε) * (2 * √2 * σ) + t ≤ ‖X ω‖} ≤`
`n * exp (-t² / (bandeiraTailConstCentered ε * K²))`. -/
theorem measureReal_opNorm_ge_le_of_centered_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hind : iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hcenter : ∀ i j : Fin n, ∫ ω, X ω i j ∂μ = 0)
    {K σ ε t : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (ht : 0 ≤ t)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) :
    μ.real {ω | (1 + ε) * (2 * Real.sqrt 2 * σ) + t ≤ ‖X ω‖} ≤
      (n : ℝ) * Real.exp (-(t ^ 2) / (bandeiraTailConstCentered ε * K ^ 2)) := by
  have ha : (2 : ℝ) ≤ 2 * Real.sqrt 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hraw := measureReal_opNorm_ge_le_of_trace_moment hn hX_symm hmeas hK hσ
    (a := 2 * Real.sqrt 2) (b := 16) ha (by norm_num) hε0 hε1 ht hK_bdd hrow
    (fun p hp ↦ integral_trace_pow_two_mul_le_of_centered_bounded hp hX_symm hind hmeas hcenter
      hK hσ hK_bdd hrow)
  have hconst : 2 * (16 : ℝ) ^ 2 * (1 + ε) ^ 2 / Real.log (1 + ε) =
      bandeiraTailConstCentered ε := by
    rw [bandeiraTailConstCentered_def]; ring
  rwa [← hconst]

/-- **Universal-constant exponential tail bound (symmetric-entry case)**: for every `0 < ε ≤ 1 / 2`
there exists `c > 0` depending only on `ε` such that every symmetric-entry bounded random matrix
of dimension `n ≥ 1` satisfies `ℙ((1 + ε) * 2 * σ + t ≤ ‖X‖) ≤ n * exp (-t² / (c * K²))`. -/
theorem exists_tail_const_opNorm_of_symm_bounded {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm),
      iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ →
      (∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ) →
      (∀ (e : Sym2 (Fin n)) (k : ℕ),
        ∫ ω, ((hX_symm ω).sym2Lift e) ^ (2 * k + 1) ∂μ = 0) →
      ∀ {K σ t : ℝ}, 0 < K → 0 ≤ σ → 0 ≤ t →
      (∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K) →
      (∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) →
      μ.real {ω | (1 + ε) * 2 * σ + t ≤ ‖X ω‖} ≤
        (n : ℝ) * Real.exp (-(t ^ 2) / (c * K ^ 2)) :=
  ⟨bandeiraTailConstSymm ε, bandeiraTailConstSymm_pos hε0, by
    intro Ω _ μ _ n hn X hX_symm hind hmeas hodd K σ t hK hσ ht hK_bdd hrow
    exact measureReal_opNorm_ge_le_of_symm_bounded hn hX_symm hind hmeas hodd hK hσ hε0 hε1 ht
      hK_bdd hrow⟩

/-- **Universal-constant exponential tail bound (general centered case)**: for every `0 < ε ≤ 1 / 2`
there exists `c > 0` depending only on `ε` such that every centered bounded symmetric random matrix
of dimension `n ≥ 1` satisfies
`ℙ((1 + ε) * (2 * √2 * σ) + t ≤ ‖X‖) ≤ n * exp (-t² / (c * K²))`. -/
theorem exists_tail_const_opNorm_of_centered_bounded {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm),
      iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ →
      (∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ) →
      (∀ i j : Fin n, ∫ ω, X ω i j ∂μ = 0) →
      ∀ {K σ t : ℝ}, 0 < K → 0 ≤ σ → 0 ≤ t →
      (∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K) →
      (∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) →
      μ.real {ω | (1 + ε) * (2 * Real.sqrt 2 * σ) + t ≤ ‖X ω‖} ≤
        (n : ℝ) * Real.exp (-(t ^ 2) / (c * K ^ 2)) :=
  ⟨bandeiraTailConstCentered ε, bandeiraTailConstCentered_pos hε0, by
    intro Ω _ μ _ n hn X hX_symm hind hmeas hcenter K σ t hK hσ ht hK_bdd hrow
    exact measureReal_opNorm_ge_le_of_centered_bounded hn hX_symm hind hmeas hcenter hK hσ hε0 hε1
      ht hK_bdd hrow⟩

end TailBounds

/-! ### 5. Sharp Expected Operator-Norm Bounds -/

section ExpectationBounds

private lemma integral_opNorm_le_of_trace_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    {K σ a b : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hmom : ∀ p : ℕ, 1 ≤ p →
      ∫ ω, ((X ω) ^ (2 * p)).trace ∂μ ≤ (n : ℝ) * (a * σ + b * K * Real.sqrt p) ^ (2 * p)) :
    ∫ ω, ‖X ω‖ ∂μ ≤ 2 * a * σ + 4 * b * K * Real.sqrt (Real.log n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let p : ℕ := ⌈Real.log (n : ℝ)⌉₊
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlog_pos).ne'
  have hp_real_pos : (0 : ℝ) < (2 * p : ℕ) := by positivity
  have hp_le_4log : (p : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (1 / 2 : ℝ) < 0.6931471803 := by norm_num
        _ < Real.log 2 := Real.log_two_gt_d9
        _ ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two h2le
    linarith [Nat.ceil_lt_add_one hlog_pos.le]
  have hsqrt_p : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hlog_pos.le]; linarith
  have hn_rpow : (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) ≤ 2 := by
    have hexp_le : Real.log (n : ℝ) / ((2 * p : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp_real_pos, show ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) by push_cast; ring]
      linarith [Nat.le_ceil (Real.log (n : ℝ))]
    calc (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ))
        = Real.exp (Real.log (n : ℝ) * (1 / ((2 * p : ℕ) : ℝ))) := Real.rpow_def_of_pos hn_pos _
      _ = Real.exp (Real.log (n : ℝ) / ((2 * p : ℕ) : ℝ)) := by rw [mul_one_div]
      _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 2 := exp_half_le_two
  have hnorm_int1 : Integrable (fun ω ↦ ‖X ω‖) μ := by
    simpa only [pow_one] using integrable_opNorm_pow_of_ae_abs_le hX_symm hmeas hK.le hK_bdd 1
  have hnorm_int2p := integrable_opNorm_pow_of_ae_abs_le hX_symm hmeas hK.le hK_bdd (2 * p)
  have htr_int := integrable_trace_pow_two_mul_of_ae_abs_le hX_symm hmeas hK.le hK_bdd p
  have hjensen : (∫ ω, ‖X ω‖ ∂μ) ^ (2 * p) ≤ ∫ ω, ‖X ω‖ ^ (2 * p) ∂μ :=
    (convexOn_pow (2 * p)).map_integral_le (continuous_pow (2 * p)).continuousOn isClosed_Ici
      (ae_of_all _ fun ω ↦ norm_nonneg (X ω)) hnorm_int1 hnorm_int2p
  have hpow_le : (∫ ω, ‖X ω‖ ∂μ) ^ (2 * p) ≤
      (n : ℝ) * (a * σ + b * K * Real.sqrt (p : ℝ)) ^ (2 * p) :=
    hjensen.trans ((integral_mono hnorm_int2p htr_int fun ω ↦
      Matrix.opNorm_pow_two_mul_le_trace (hX_symm ω) hp).trans (hmom p hp))
  have hnn_int : 0 ≤ ∫ ω, ‖X ω‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hbase_nn : 0 ≤ a * σ + b * K * Real.sqrt (p : ℝ) := by positivity
  have hrpow_le : ∫ ω, ‖X ω‖ ∂μ ≤
      (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) * (a * σ + b * K * Real.sqrt (p : ℝ)) := by
    calc ∫ ω, ‖X ω‖ ∂μ
        = ((∫ ω, ‖X ω‖ ∂μ) ^ (2 * p)) ^ (1 / ((2 * p : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_int, mul_one_div_cancel hp_real_pos.ne',
            Real.rpow_one]
      _ ≤ ((n : ℝ) * (a * σ + b * K * Real.sqrt (p : ℝ)) ^ (2 * p)) ^ (1 / ((2 * p : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hnn_int _) hpow_le (by positivity)
      _ = (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) *
            ((a * σ + b * K * Real.sqrt (p : ℝ)) ^ (2 * p)) ^ (1 / ((2 * p : ℕ) : ℝ)) :=
          Real.mul_rpow hn_pos.le (pow_nonneg hbase_nn _)
      _ = (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) * (a * σ + b * K * Real.sqrt (p : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, mul_one_div_cancel hp_real_pos.ne',
            Real.rpow_one]
  calc ∫ ω, ‖X ω‖ ∂μ
      ≤ (n : ℝ) ^ (1 / ((2 * p : ℕ) : ℝ)) * (a * σ + b * K * Real.sqrt (p : ℝ)) := hrpow_le
    _ ≤ 2 * (a * σ + b * K * Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_right hn_rpow hbase_nn
    _ ≤ 2 * (a * σ + b * K * (2 * Real.sqrt (Real.log (n : ℝ)))) := by gcongr
    _ = 2 * a * σ + 4 * b * K * Real.sqrt (Real.log (n : ℝ)) := by ring

/-- **Bandeira–van Handel expected operator-norm bound for symmetric-entry bounded matrices**:
for `2 ≤ n`, under the symmetric-entry bounded hypotheses,
`∫ ω, ‖X ω‖ ∂μ ≤ 4 * σ + 32 * K * √(log n)`. -/
theorem integral_opNorm_le_of_symm_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hind : iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hodd : ∀ (e : Sym2 (Fin n)) (k : ℕ),
      ∫ ω, ((hX_symm ω).sym2Lift e) ^ (2 * k + 1) ∂μ = 0)
    {K σ : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖X ω‖ ∂μ ≤ 4 * σ + 32 * K * Real.sqrt (Real.log n) := by
  have hraw := integral_opNorm_le_of_trace_moment hn hX_symm hmeas hK hσ
    (a := 2) (b := 8) (by norm_num) (by norm_num) hK_bdd
    (fun p hp ↦ integral_trace_pow_two_mul_le_of_symm_bounded hp hX_symm hind hmeas hodd
      hK hσ hK_bdd hrow)
  linarith

/-- **Bandeira–van Handel expected operator-norm bound for general centered bounded matrices**:
for `2 ≤ n`, under the centered bounded hypotheses,
`∫ ω, ‖X ω‖ ∂μ ≤ 6 * σ + 64 * K * √(log n)`. -/
theorem integral_opNorm_le_of_centered_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hind : iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hmeas : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hcenter : ∀ i j : Fin n, ∫ ω, X ω i j ∂μ = 0)
    {K σ : ℝ} (hK : 0 < K) (hσ : 0 ≤ σ)
    (hK_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖X ω‖ ∂μ ≤ 6 * σ + 64 * K * Real.sqrt (Real.log n) := by
  have hraw := integral_opNorm_le_of_trace_moment hn hX_symm hmeas hK hσ
    (a := 2 * Real.sqrt 2) (b := 16) (by positivity) (by norm_num) hK_bdd
    (fun p hp ↦ integral_trace_pow_two_mul_le_of_centered_bounded hp hX_symm hind hmeas hcenter
      hK hσ hK_bdd hrow)
  have hsqrt2 : 4 * Real.sqrt 2 ≤ 6 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
    linarith
  nlinarith

/-- **Universal-constant expectation bound (symmetric-entry case)**: there exists a universal
constant `C > 0` such that every symmetric-entry bounded random matrix of dimension `n ≥ 2`
satisfies `∫ ω, ‖X ω‖ ∂μ ≤ C * (σ + K * √(log n))`. -/
theorem exists_const_integral_opNorm_of_symm_bounded :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 2 ≤ n → ∀ {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm),
      iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ →
      (∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ) →
      (∀ (e : Sym2 (Fin n)) (k : ℕ),
        ∫ ω, ((hX_symm ω).sym2Lift e) ^ (2 * k + 1) ∂μ = 0) →
      ∀ {K σ : ℝ}, 0 < K → 0 ≤ σ →
      (∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K) →
      (∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) →
      ∫ ω, ‖X ω‖ ∂μ ≤ C * (σ + K * Real.sqrt (Real.log n)) := by
  refine ⟨32, by norm_num, ?_⟩
  intro Ω _ μ _ n hn X hX_symm hind hmeas hodd K σ hK hσ hK_bdd hrow
  have h := integral_opNorm_le_of_symm_bounded hn hX_symm hind hmeas hodd hK hσ hK_bdd hrow
  linarith

/-- **Universal-constant expectation bound (general centered case)**: there exists a universal
constant `C > 0` such that every centered bounded symmetric random matrix of dimension `n ≥ 2`
satisfies `∫ ω, ‖X ω‖ ∂μ ≤ C * (σ + K * √(log n))`. -/
theorem exists_const_integral_opNorm_of_centered_bounded :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 2 ≤ n → ∀ {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX_symm : ∀ ω, (X ω).IsSymm),
      iIndepFun (fun (e : Sym2 (Fin n)) ω ↦ (hX_symm ω).sym2Lift e) μ →
      (∀ e : Sym2 (Fin n), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ) →
      (∀ i j : Fin n, ∫ ω, X ω i j ∂μ = 0) →
      ∀ {K σ : ℝ}, 0 < K → 0 ≤ σ →
      (∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K) →
      (∀ i : Fin n, ∑ j : Fin n, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) →
      ∫ ω, ‖X ω‖ ∂μ ≤ C * (σ + K * Real.sqrt (Real.log n)) := by
  refine ⟨64, by norm_num, ?_⟩
  intro Ω _ μ _ n hn X hX_symm hind hmeas hcenter K σ hK hσ hK_bdd hrow
  have h := integral_opNorm_le_of_centered_bounded hn hX_symm hind hmeas hcenter hK hσ hK_bdd hrow
  linarith

end ExpectationBounds

/-! ### 6. Concrete Non-Vacuity Witness (`2 × 2` Symmetric Rademacher Matrix) -/

section Witness

private def radSign (b : Bool) : ℝ := if b then 1 else -1

private lemma radSign_abs (b : Bool) : |radSign b| = 1 := by
  cases b <;> simp [radSign]

private lemma radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> simp [radSign]

private lemma radSign_odd_pow_sum (k : ℕ) :
    radSign true ^ (2 * k + 1) + radSign false ^ (2 * k + 1) = 0 := by
  simp [radSign, Odd.neg_one_pow ⟨k, rfl⟩]

/-- **Intended-domain non-vacuity witness**: a concrete `2 × 2` symmetric Rademacher random matrix
on `(Sym2 (Fin 2) → Bool)` equipped with the uniform product probability measure satisfies all
hypotheses of the Bandeira–van Handel moment, tail, and expectation theorems with `K = 1 > 0` and
`σ = √2 > 0`, and exhibits positive operator-norm expectation bounded by the theorem. -/
theorem exists_bandeiraVanHandel_rademacher_witness :
    ∃ (μ : Measure (Sym2 (Fin 2) → Bool)) (_ : IsProbabilityMeasure μ)
      (X : (Sym2 (Fin 2) → Bool) → Matrix (Fin 2) (Fin 2) ℝ)
      (hX_symm : ∀ ω, (X ω).IsSymm) (K σ : ℝ),
      0 < K ∧ 0 < σ ∧
      iIndepFun (fun (e : Sym2 (Fin 2)) ω ↦ (hX_symm ω).sym2Lift e) μ ∧
      (∀ e : Sym2 (Fin 2), AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ) ∧
      (∀ (e : Sym2 (Fin 2)) (k : ℕ),
        ∫ ω, ((hX_symm ω).sym2Lift e) ^ (2 * k + 1) ∂μ = 0) ∧
      (∀ i j : Fin 2, ∫ ω, X ω i j ∂μ = 0) ∧
      (∀ i j : Fin 2, ∀ᵐ ω ∂μ, |X ω i j| ≤ K) ∧
      (∀ i : Fin 2, ∑ j : Fin 2, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ σ ^ 2) ∧
      0 < ∫ ω, ‖X ω‖ ∂μ ∧
      ∫ ω, ‖X ω‖ ∂μ ≤ 4 * σ + 32 * K * Real.sqrt (Real.log (2 : ℕ)) := by
  let ν : Measure Bool := Measure.uniformOfFinset Finset.univ
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [show ν Set.univ = (2 : ℝ≥0∞) / 2 by simp [ν, Measure.uniformOfFinset_apply],
      ENNReal.div_self (by norm_num) (by norm_num)]⟩
  let μ : Measure (Sym2 (Fin 2) → Bool) := Measure.pi fun _ ↦ ν
  have hμ_prob : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let X : (Sym2 (Fin 2) → Bool) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦ radSign (ω s(i, j))
  have hX_symm (ω : Sym2 (Fin 2) → Bool) : (X ω).IsSymm := by
    ext i j; simp [X, Sym2.eq_swap]
  have heval (e : Sym2 (Fin 2)) (ω : Sym2 (Fin 2) → Bool) :
      (hX_symm ω).sym2Lift e = radSign (ω e) :=
    Sym2.ind (fun i j ↦ by
      rw [(hX_symm ω).sym2Lift_mk i j]; rfl) e
  have hmeas (e : Sym2 (Fin 2)) :
      AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ := by
    have hfun : (fun ω ↦ (hX_symm ω).sym2Lift e) = fun ω ↦ radSign (ω e) := funext (heval e)
    rw [hfun]
    exact ((measurable_of_countable radSign).comp (measurable_pi_apply e)).aemeasurable
  have hind : iIndepFun (fun (e : Sym2 (Fin 2)) ω ↦ (hX_symm ω).sym2Lift e) μ := by
    have hpi : iIndepFun (fun (e : Sym2 (Fin 2)) (ω : Sym2 (Fin 2) → Bool) ↦ radSign (ω e)) μ :=
      iIndepFun_pi (μ := fun _ ↦ ν) (X := fun _ b ↦ radSign b)
        fun _ ↦ (measurable_of_countable radSign).aemeasurable
    refine hpi.congr fun e ↦ ae_of_all _ fun ω ↦ (heval e ω).symm
  have hν_int (g : Bool → ℝ) : ∫ b, g b ∂ν = (1 / 2 : ℝ) * (g true + g false) := by
    rw [integral_fintype (μ := ν) (f := g) Integrable.of_finite]
    have hsing (b : Bool) : ν.real {b} = 1 / 2 := by
      simp [ν, Measure.real, Measure.uniformOfFinset_apply_singleton]
    simp only [Fintype.sum_bool, smul_eq_mul, hsing]; ring
  have hcoord_int (e : Sym2 (Fin 2)) (g : Bool → ℝ) :
      ∫ ω, g (ω e) ∂μ = (1 / 2 : ℝ) * (g true + g false) := by
    have hmp := measurePreserving_eval (fun _ : Sym2 (Fin 2) ↦ ν) e
    have hmap : ∫ ω, g (ω e) ∂μ = ∫ b, g b ∂ν := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply e).aemeasurable
        (measurable_of_countable g).aestronglyMeasurable]
    exact hmap.trans (hν_int g)
  have hodd (e : Sym2 (Fin 2)) (k : ℕ) :
      ∫ ω, ((hX_symm ω).sym2Lift e) ^ (2 * k + 1) ∂μ = 0 := by
    simp_rw [heval e]
    rw [hcoord_int e (fun b ↦ radSign b ^ (2 * k + 1)), radSign_odd_pow_sum k, mul_zero]
  have hcenter (i j : Fin 2) : ∫ ω, X ω i j ∂μ = 0 := by
    have h0 := hodd s(i, j) 0
    have heq : (fun ω ↦ ((hX_symm ω).sym2Lift s(i, j)) ^ (2 * 0 + 1)) = fun ω ↦ X ω i j :=
      funext fun ω ↦ by rw [(hX_symm ω).sym2Lift_mk i j, mul_zero, zero_add, pow_one]
    rwa [heq] at h0
  have hK_bdd (i j : Fin 2) : ∀ᵐ ω ∂μ, |X ω i j| ≤ (1 : ℝ) :=
    ae_of_all _ fun ω ↦ (radSign_abs (ω s(i, j))).le
  have hrow (i : Fin 2) : ∑ j : Fin 2, ∫ ω, (X ω i j) ^ 2 ∂μ ≤ (Real.sqrt 2) ^ 2 := by
    have hsq (j : Fin 2) : ∫ ω, (X ω i j) ^ 2 ∂μ = 1 := by
      have h1 : (fun ω ↦ (X ω i j) ^ 2) = fun _ ↦ (1 : ℝ) :=
        funext fun ω ↦ radSign_sq (ω s(i, j))
      rw [h1, integral_const, probReal_univ, one_smul]
    simp_rw [hsq]
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  have hpos_int : 0 < ∫ ω, ‖X ω‖ ∂μ := by
    have hge1 (ω : Sym2 (Fin 2) → Bool) : (1 : ℝ) ≤ ‖X ω‖ := by
      simpa [Real.norm_eq_abs, X, radSign_abs] using Matrix.norm_apply_le_l2_opNorm (X ω) 0 0
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ∫ _ω, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ ω, ‖X ω‖ ∂μ := integral_mono (integrable_const _) Integrable.of_finite hge1
  refine ⟨μ, hμ_prob, X, hX_symm, 1, Real.sqrt 2, zero_lt_one, Real.sqrt_pos.mpr zero_lt_two,
    hind, hmeas, hodd, hcenter, hK_bdd, hrow, hpos_int,
    integral_opNorm_le_of_symm_bounded le_rfl hX_symm hind hmeas hodd zero_lt_one
      (Real.sqrt_nonneg 2) hK_bdd hrow⟩

end Witness

end ProbabilityTheory
