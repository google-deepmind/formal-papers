module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Matrix Consistency and Quadratic Perturbation Equivalence for Score and Wilks Tests

This module provides the convergence-in-probability perturbation toolkit for finite-dimensional
matrix and quadratic forms, together with the unconditional asymptotic equivalences of the Rao
score and Wilks likelihood-ratio statistics with the oracle score quadratic form and its Pitman
noncentral chi-squared limit:

1. **Matrix convergence in probability**: `tendsto_measureReal_matrix_norm_sub_ge_iff_entrywise`
   bridges elementwise-norm and entrywise convergence in probability, and
   `tendsto_measureReal_abs_sub_ge_of_continuousAt` transfers entrywise convergence through maps
   continuous at the limit matrix.
2. **Quadratic perturbation stability**: `tendsto_measureReal_abs_inner_matrix_diff_ge`,
   `tendsto_measureReal_abs_add_ge`, `tendsto_measureReal_abs_sub_ge_trans`, and
   `tendstoInDistribution_congr_target_law` control perturbations of random quadratic forms and
   target laws.
3. **Unconditional score/Wilks equivalences and Pitman oracle limit**:
   `tendsto_measureReal_abs_raoScoreStat_sub_mahalanobisForm_ge`,
   `tendsto_measureReal_abs_wilksLRStat_sub_mahalanobisForm_ge`,
   `tendsto_measureReal_abs_raoScoreStat_sub_wilksLRStat_ge`, and
   `tendstoInDistribution_mahalanobisForm_score_noncentralChiSquared`.

## Main declarations

* `ProbabilityTheory.tendsto_measureReal_matrix_norm_sub_ge_iff_entrywise`,
  `ProbabilityTheory.tendsto_measureReal_abs_sub_ge_of_continuousAt`,
  `ProbabilityTheory.tendsto_measureReal_abs_inner_matrix_diff_ge`,
  `ProbabilityTheory.tendsto_measureReal_abs_add_ge`,
  `ProbabilityTheory.tendsto_measureReal_abs_sub_ge_trans`,
  `ProbabilityTheory.tendstoInDistribution_congr_target_law`.
* `ProbabilityTheory.tendsto_measureReal_abs_raoScoreStat_sub_mahalanobisForm_ge`,
  `ProbabilityTheory.tendsto_measureReal_abs_wilksLRStat_sub_mahalanobisForm_ge`,
  `ProbabilityTheory.tendsto_measureReal_abs_raoScoreStat_sub_wilksLRStat_ge`,
  `ProbabilityTheory.tendstoInDistribution_mahalanobisForm_score_noncentralChiSquared`.

## References

* Narayanaswamy Balakrishnan, Elena Castilla, María Jaenada, Leandro Pardo, *Robust inference
  for non-destructive one-shot device testing under step-stress model with exponential
  lifetimes*, arXiv:2204.11560 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section MatrixInProbabilityHelpers

open scoped Matrix.Norms.Elementwise

/-- **Bridge between elementwise-norm and entrywise convergence in probability for finite
matrices**: for finite measures `P i`, `(P i).real {ω | ε ≤ ‖A i ω - A₀‖} → 0` for all `ε > 0`
(under `Matrix.seminormedAddCommGroup`) holds iff `(P i).real {ω | ε ≤ |A i ω j k - A₀ j k|} → 0`
for all `j, k` and `ε > 0`. -/
theorem tendsto_measureReal_matrix_norm_sub_ge_iff_entrywise
    {ι M N : Type*} [Fintype M] [Fintype N] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {l : Filter ι}
    {A : (i : ι) → Ω i → Matrix M N ℝ} {A₀ : Matrix M N ℝ} :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖A i ω - A₀‖}) l (𝓝 0)) ↔
      ∀ j : M, ∀ k : N, ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ (P i).real {ω | ε ≤ |A i ω j k - A₀ j k|}) l (𝓝 0) := by
  refine ⟨fun h j k ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono ?_)
      (h ε hε), fun h ε hε ↦ ?_⟩
  · intro ω (hω : ε ≤ |A i ω j k - A₀ j k|)
    exact hω.trans (by
      simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
        Matrix.norm_apply_le_norm (A i ω - A₀) (i := j) (j := k))
  · have hsub (i : ι) : {ω : Ω i | ε ≤ ‖A i ω - A₀‖} ⊆
        ⋃ p : M × N, {ω : Ω i | ε / 2 ≤ |A i ω p.1 p.2 - A₀ p.1 p.2|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra! hlt
      refine not_le_of_gt ((Matrix.norm_lt_iff hε).mpr fun a b ↦ ?_) hω
      simpa only [Matrix.sub_apply, Real.norm_eq_abs] using (hlt (a, b)).trans (half_lt_self hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun i ↦ (measureReal_mono (hsub i)).trans (measureReal_iUnion_fintype_le _)) ?_
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum (Finset.univ : Finset (M × N)) fun p _ ↦ h p.1 p.2 (ε / 2) (half_pos hε)

/-- **Continuous mapping for entrywise matrix convergence in probability**: if `f` is continuous
at `A₀` under the elementwise matrix norm and `A i → A₀` entrywise in `(P i).real`-probability
along `l`, then `f (A i) → f A₀` entrywise in `(P i).real`-probability along `l`. -/
theorem tendsto_measureReal_abs_sub_ge_of_continuousAt
    {ι I₀ : Type*} [Finite I₀] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {l : Filter ι}
    {A : (i : ι) → Ω i → Matrix I₀ I₀ ℝ} {A₀ : Matrix I₀ I₀ ℝ}
    {f : Matrix I₀ I₀ ℝ → Matrix I₀ I₀ ℝ} (hf : ContinuousAt f A₀)
    (hA : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |A i ω j k - A₀ j k|}) l (𝓝 0))
    (j k : I₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ |f (A i ω) j k - f A₀ j k|}) l (𝓝 0) := by
  let _ : Fintype I₀ := Fintype.ofFinite I₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hsub (i : ι) : {ω : Ω i | ε ≤ |f (A i ω) j k - f A₀ j k|} ⊆
      ⋃ p : I₀ × I₀, {ω : Ω i | δ / 2 ≤ |A i ω p.1 p.2 - A₀ p.1 p.2|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hlt
    have hdist : dist (A i ω) A₀ < δ := by
      rw [dist_eq_norm, Matrix.norm_lt_iff hδ_pos]; intro a b
      simpa only [Matrix.sub_apply, Real.norm_eq_abs] using (hlt (a, b)).trans (half_lt_self hδ_pos)
    have hf_lt : ‖f (A i ω) - f A₀‖ < ε := dist_eq_norm (f (A i ω)) (f A₀) ▸ hδ hdist
    have habs : |f (A i ω) j k - f A₀ j k| < ε := by
      rw [← Real.norm_eq_abs, ← Matrix.sub_apply]
      exact (Matrix.norm_apply_le_norm (f (A i ω) - f A₀)).trans_lt hf_lt
    exact not_le_of_gt habs hω
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun i ↦ (measureReal_mono (hsub i)).trans (measureReal_iUnion_fintype_le _)) ?_
  simpa only [Finset.sum_const, nsmul_zero] using
    tendsto_finsetSum (Finset.univ : Finset (I₀ × I₀)) fun p _ ↦
      hA p.1 p.2 (δ / 2) (half_pos hδ_pos)

private lemma continuousAt_inv_of_det_ne_zero {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A₀ : Matrix I₀ I₀ ℝ} (hA₀ : A₀.det ≠ 0) : ContinuousAt Inv.inv A₀ := by
  apply continuousAt_matrix_inv A₀; rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA₀

end MatrixInProbabilityHelpers

section QuadraticPerturbationHelpers

private lemma abs_inner_toEuclideanLin_le_sum {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (x y : EuclideanSpace ℝ I₀) (D : Matrix I₀ I₀ ℝ) :
    |⟪x, D.toEuclideanLin y⟫| ≤ ‖x‖ * ‖y‖ * ∑ j : I₀, ∑ k : I₀, |D j k| := by
  have heq : ⟪x, D.toEuclideanLin y⟫ = ∑ j : I₀, ∑ k : I₀, x j * y k * D j k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hx : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hy : |y k| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y k
  exact mul_le_mul_of_nonneg_right (mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

/-- **Random-matrix perturbation of quadratic forms**: if `X i → Z` in distribution along `l` and
`A i → A₀` entrywise in `(P i).real`-probability along `l`, then
`⟪X i, (A i) (X i)⟫ - ⟪X i, A₀ (X i)⟫ → 0` in `(P i).real`-probability along `l`. -/
theorem tendsto_measureReal_abs_inner_matrix_diff_ge
    {ι I₀ Ω' : Type*} [Fintype I₀] [DecidableEq I₀] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} {X : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {Z : Ω' → EuclideanSpace ℝ I₀}
    {A : (i : ι) → Ω i → Matrix I₀ I₀ ℝ} {A₀ : Matrix I₀ I₀ ℝ}
    (hXZ : TendstoInDistribution X l Z P P')
    (hA : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |A i ω j k - A₀ j k|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |⟪X i ω, (A i ω).toEuclideanLin (X i ω)⟫ -
        ⟪X i ω, A₀.toEuclideanLin (X i ω)⟫|}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R₀, hevR₀⟩ :=
    hXZ.exists_measure_nnnorm_ge_le (ENNReal.ofReal_pos.mpr (by positivity : 0 < η / 4))
  let R : ℝ := (R₀ : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hevR : ∀ᶠ i in l, (P i).real {ω | R ≤ ‖X i ω‖} < η / 2 :=
    hevR₀.mono fun i hi ↦ by
      have hsubR : {ω : Ω i | R ≤ ‖X i ω‖} ⊆ {ω : Ω i | R₀ ≤ ‖X i ω‖₊} := fun ω hω ↦ by
        change R₀ ≤ ‖X i ω‖₊
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (le_add_of_nonneg_right zero_le_one).trans hω
      calc
        (P i).real {ω | R ≤ ‖X i ω‖} ≤ (P i).real {ω | R₀ ≤ ‖X i ω‖₊} :=
          measureReal_mono hsubR
        _ ≤ (ENNReal.ofReal (η / 4)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
        _ = η / 4 := ENNReal.toReal_ofReal (by positivity)
        _ < η / 2 := by linarith
  let N : ℝ := (Fintype.card I₀ : ℝ) ^ 2 + 1
  have hN_pos : 0 < N := by positivity
  let δ : ℝ := ε / (2 * R ^ 2 * N)
  have hδ_pos : 0 < δ := by positivity
  have hsum_tend : Tendsto (fun i ↦ ∑ p : I₀ × I₀,
      (P i).real {ω | δ ≤ |A i ω p.1 p.2 - A₀ p.1 p.2|}) l (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum (Finset.univ : Finset (I₀ × I₀)) fun p _ ↦ hA p.1 p.2 δ hδ_pos
  filter_upwards [hevR, hsum_tend.eventually (gt_mem_nhds (half_pos hη))] with i hiR hiA
  have hsub : {ω : Ω i | ε ≤ |⟪X i ω, (A i ω).toEuclideanLin (X i ω)⟫ -
      ⟪X i ω, A₀.toEuclideanLin (X i ω)⟫|} ⊆
      {ω : Ω i | R ≤ ‖X i ω‖} ∪
        ⋃ p : I₀ × I₀, {ω : Ω i | δ ≤ |A i ω p.1 p.2 - A₀ p.1 p.2|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
    by_contra! hnot; rcases hnot with ⟨hX_lt, hA_lt⟩
    have hdiff : ⟪X i ω, (A i ω).toEuclideanLin (X i ω)⟫ - ⟪X i ω, A₀.toEuclideanLin (X i ω)⟫ =
        ⟪X i ω, (A i ω - A₀).toEuclideanLin (X i ω)⟫ := by
      rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
    have hsum_le : ∑ j : I₀, ∑ k : I₀, |(A i ω - A₀) j k| ≤ (Fintype.card I₀ : ℝ) ^ 2 * δ := by
      refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ (hA_lt (j, k)).le).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hnorm_sq : ‖X i ω‖ * ‖X i ω‖ ≤ R ^ 2 :=
      sq R ▸ mul_le_mul hX_lt.le hX_lt.le (norm_nonneg _) hR_pos.le
    have hlt_eps : |⟪X i ω, (A i ω - A₀).toEuclideanLin (X i ω)⟫| < ε :=
      calc
        |⟪X i ω, (A i ω - A₀).toEuclideanLin (X i ω)⟫|
            ≤ ‖X i ω‖ * ‖X i ω‖ * ∑ j : I₀, ∑ k : I₀, |(A i ω - A₀) j k| :=
          abs_inner_toEuclideanLin_le_sum (X i ω) (X i ω) (A i ω - A₀)
        _ ≤ R ^ 2 * ((Fintype.card I₀ : ℝ) ^ 2 * δ) :=
          mul_le_mul hnorm_sq hsum_le
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        _ < R ^ 2 * (N * δ) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by dsimp [N]; linarith) hδ_pos)
            (sq_pos_of_pos hR_pos)
        _ = ε / 2 := by dsimp [δ]; field_simp [hR_pos.ne', hN_pos.ne']
        _ < ε := half_lt_self hε
    exact not_le_of_gt hlt_eps (hdiff ▸ hω)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have h1 := measureReal_mono (μ := P i) hsub
  have h2 := measureReal_union_le (μ := P i) {ω : Ω i | R ≤ ‖X i ω‖}
    (⋃ p : I₀ × I₀, {ω : Ω i | δ ≤ |A i ω p.1 p.2 - A₀ p.1 p.2|})
  have h3 := measureReal_iUnion_fintype_le (μ := P i)
    (fun p : I₀ × I₀ ↦ {ω : Ω i | δ ≤ |A i ω p.1 p.2 - A₀ p.1 p.2|})
  linarith

/-- Sum closure of convergence to `0` in `(P i).real`-probability for real random variables. -/
theorem tendsto_measureReal_abs_add_ge
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {l : Filter ι}
    {f g : (i : ι) → Ω i → ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |f i ω|}) l (𝓝 0))
    (hg : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |g i ω|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ |f i ω + g i ω|}) l (𝓝 0) := by
  have hsub (i : ι) : {ω : Ω i | ε ≤ |f i ω + g i ω|} ⊆
      {ω : Ω i | ε / 2 ≤ |f i ω|} ∪ {ω : Ω i | ε / 2 ≤ |g i ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt; linarith [abs_add_le (f i ω) (g i ω), hlt.1, hlt.2]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun i ↦ (measureReal_mono (hsub i)).trans (measureReal_union_le _ _)) ?_
  simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))

/-- Transitivity of convergence of pairwise differences to `0` in `(P i).real`-probability. -/
theorem tendsto_measureReal_abs_sub_ge_trans
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {l : Filter ι}
    {f g h : (i : ι) → Ω i → ℝ}
    (hfg : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |f i ω - g i ω|}) l (𝓝 0))
    (hhg : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |h i ω - g i ω|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ |f i ω - h i ω|}) l (𝓝 0) := by
  have heq (i : ι) (ω : Ω i) : f i ω - h i ω = (f i ω - g i ω) + (g i ω - h i ω) := by ring
  simp_rw [heq]
  exact tendsto_measureReal_abs_add_ge hfg (fun δ hδ ↦ by simpa only [abs_sub_comm] using hhg δ hδ)
    hε

/-- Congruence of `TendstoInDistribution` under replacing the limit variable by another random
variable with the same pushforward law. -/
theorem tendstoInDistribution_congr_target_law {ι E Ω₁ Ω₂ : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter ι}
    (hZ₁ : AEMeasurable Z₁ P₁) (hZ₂ : AEMeasurable Z₂ P₂) (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₁ P P₁ ↔ TendstoInDistribution X l Z₂ P P₂ :=
  ⟨fun h ↦ h.congr_map h.forall_aemeasurable hZ₂ (.of_forall fun _ ↦ rfl) hmap,
    fun h ↦ h.congr_map h.forall_aemeasurable hZ₁ (.of_forall fun _ ↦ rfl) hmap.symm⟩

end QuadraticPerturbationHelpers

section UnconditionalPerturbations

variable {ι I₀ Ω' : Type*} [Fintype I₀] [DecidableEq I₀]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter ι}

private lemma quad_expansion_cancel {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosDef)
    (Δ E : EuclideanSpace ℝ I₀) : 2 * ⟪I₀_mat⁻¹.toEuclideanLin Δ + E, Δ⟫ -
      ⟪I₀_mat⁻¹.toEuclideanLin Δ + E, I₀_mat.toEuclideanLin (I₀_mat⁻¹.toEuclideanLin Δ + E)⟫ =
    mahalanobisForm I₀_mat Δ - ⟪E, I₀_mat.toEuclideanLin E⟫ := by
  have hu : IsUnit I₀_mat.det := isUnit_iff_ne_zero.mpr hI₀.det_pos.ne'
  have h1 : I₀_mat.toEuclideanLin (I₀_mat⁻¹.toEuclideanLin Δ) = Δ := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hsym_inner (u v : EuclideanSpace ℝ I₀) :
      ⟪u, I₀_mat.toEuclideanLin v⟫ = ⟪I₀_mat.toEuclideanLin u, v⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hI₀.isHermitian.eq]
  rw [mahalanobisForm_def, map_add, h1, inner_add_left, inner_add_left, inner_add_right,
    inner_add_right, hsym_inner (I₀_mat⁻¹.toEuclideanLin Δ) E, h1,
    real_inner_comm (I₀_mat⁻¹.toEuclideanLin Δ) Δ, real_inner_comm Δ E]
  ring

/-- **Asymptotic equivalence of the Rao score statistic and the oracle score quadratic form**: if
`Δ i → Z` in distribution along `l` and `I_hat i → I₀_mat` entrywise in `P i`-probability (`I₀_mat`
positive definite), then `raoScoreStat (Δ i) (I_hat i) - mahalanobisForm I₀_mat ∘ Δ i → 0` in
`P i`-probability along `l`. -/
theorem tendsto_measureReal_abs_raoScoreStat_sub_mahalanobisForm_ge
    {I₀_mat : Matrix I₀ I₀ ℝ} {Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
    {I_hat : (i : ι) → Ω i → Matrix I₀ I₀ ℝ} {Z : Ω' → EuclideanSpace ℝ I₀}
    (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hI_hat : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω j k - I₀_mat j k|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |raoScoreStat (Δ i) (I_hat i) ω - mahalanobisForm I₀_mat (Δ i ω)|}) l (𝓝 0) := by
  simpa only [raoScoreStat_apply, mahalanobisForm_def] using
    tendsto_measureReal_abs_inner_matrix_diff_ge hΔ
      (fun j k _ hδ ↦ tendsto_measureReal_abs_sub_ge_of_continuousAt
        (continuousAt_inv_of_det_ne_zero hI₀.det_pos.ne') hI_hat j k hδ) hε

/-- **Asymptotic equivalence of the Wilks likelihood-ratio statistic and the oracle score quadratic
form**: under the efficient Bahadur expansion `r i • (θ_hat i - θ₀) - I₀_mat⁻¹ Δ i → 0` in
`P i`-probability and the quadratic log-likelihood expansion with remainder `ρ i → 0` in
`P i`-probability, `wilksLRStat (ℓ i) θ₀ (θ_hat i) - mahalanobisForm I₀_mat ∘ Δ i → 0` in
`P i`-probability along `l`. -/
theorem tendsto_measureReal_abs_wilksLRStat_sub_mahalanobisForm_ge
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
    {ℓ : (i : ι) → Ω i → EuclideanSpace ℝ I₀ → ℝ} {ρ : (i : ι) → Ω i → ℝ}
    (hI₀ : I₀_mat.PosDef)
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hℓ : ∀ i ω, ℓ i ω (θ_hat i ω) - ℓ i ω θ₀ =
      ⟪r i • (θ_hat i ω - θ₀), Δ i ω⟫ -
        (1 / 2) * ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ +
        ρ i ω)
    (hρ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ i ω|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |wilksLRStat (ℓ i) θ₀ (θ_hat i) ω - mahalanobisForm I₀_mat (Δ i ω)|}) l (𝓝 0) := by
  have hid (i : ι) (ω : Ω i) :
      wilksLRStat (ℓ i) θ₀ (θ_hat i) ω - mahalanobisForm I₀_mat (Δ i ω) =
        2 * ρ i ω + (-⟪r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω),
          I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω))⟫) := by
    let e := r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)
    have hu : r i • (θ_hat i ω - θ₀) = I₀_mat⁻¹.toEuclideanLin (Δ i ω) + e :=
      (add_sub_cancel _ _).symm
    have hq := quad_expansion_cancel hI₀ (Δ i ω) e
    rw [wilksLRStat_apply, hℓ i ω]
    have h2 : 2 * (⟪r i • (θ_hat i ω - θ₀), Δ i ω⟫ -
        (1 / 2) * ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ +
        ρ i ω) = (2 * ⟪I₀_mat⁻¹.toEuclideanLin (Δ i ω) + e, Δ i ω⟫ -
          ⟪I₀_mat⁻¹.toEuclideanLin (Δ i ω) + e,
            I₀_mat.toEuclideanLin (I₀_mat⁻¹.toEuclideanLin (Δ i ω) + e)⟫) + 2 * ρ i ω := by
      rw [← hu]; ring
    rw [h2, hq]; ring
  simp_rw [hid]
  refine tendsto_measureReal_abs_add_ge (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_) hε
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
      (hρ (δ / 2) (half_pos hδ))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_mul, abs_of_pos zero_lt_two] at hω; linarith
  · let L₀ := LinearMap.toContinuousLinearMap I₀_mat.toEuclideanLin
    let C_I : ℝ := ‖L₀‖ + 1
    have hCI_pos : 0 < C_I := by positivity
    let η : ℝ := Real.sqrt (δ / C_I)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
      (hbahadur η (Real.sqrt_pos.mpr (div_pos hδ hCI_pos)))
    simp only [Set.mem_ofPred_eq, abs_neg] at hω ⊢
    by_contra! hlt
    let e := r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)
    have hcs : |⟪e, I₀_mat.toEuclideanLin e⟫| < δ :=
      calc
        |⟪e, I₀_mat.toEuclideanLin e⟫| ≤ ‖e‖ * (‖L₀‖ * ‖e‖) :=
          (abs_real_inner_le_norm e _).trans
            (mul_le_mul_of_nonneg_left (L₀.le_opNorm e) (norm_nonneg e))
        _ ≤ C_I * ‖e‖ ^ 2 := by dsimp [C_I]; nlinarith [sq_nonneg ‖e‖, norm_nonneg e]
        _ < C_I * η ^ 2 := mul_lt_mul_of_pos_left (by nlinarith [norm_nonneg e, hlt]) hCI_pos
        _ = δ := by
          dsimp [η]; rw [Real.sq_sqrt (div_nonneg hδ.le hCI_pos.le)]; field_simp [hCI_pos.ne']
    exact not_le_of_gt hcs hω

/-- **Pairwise asymptotic equivalence between the Rao score and Wilks likelihood-ratio statistics**:
`raoScoreStat - wilksLRStat → 0` in `P i`-probability along `l`. -/
theorem tendsto_measureReal_abs_raoScoreStat_sub_wilksLRStat_ge
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {I_hat : (i : ι) → Ω i → Matrix I₀ I₀ ℝ}
    {ℓ : (i : ι) → Ω i → EuclideanSpace ℝ I₀ → ℝ} {ρ : (i : ι) → Ω i → ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hI_hat : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω j k - I₀_mat j k|}) l (𝓝 0))
    (hℓ : ∀ i ω, ℓ i ω (θ_hat i ω) - ℓ i ω θ₀ =
      ⟪r i • (θ_hat i ω - θ₀), Δ i ω⟫ -
        (1 / 2) * ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ +
        ρ i ω)
    (hρ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ i ω|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |raoScoreStat (Δ i) (I_hat i) ω - wilksLRStat (ℓ i) θ₀ (θ_hat i) ω|}) l (𝓝 0) :=
  tendsto_measureReal_abs_sub_ge_trans
    (fun _ hδ ↦ tendsto_measureReal_abs_raoScoreStat_sub_mahalanobisForm_ge hI₀ hΔ hI_hat hδ)
    (fun _ hδ ↦ tendsto_measureReal_abs_wilksLRStat_sub_mahalanobisForm_ge hI₀ hbahadur hℓ hρ hδ) hε

/-- **Pitman noncentral chi-squared limit of the oracle score quadratic form**: if `Δ i → Z` in
distribution with `HasLaw Z (multivariateGaussian (I₀_mat h) I₀_mat) P'`, then
`ω ↦ mahalanobisForm I₀_mat (Δ i ω)` converges in distribution to any `W` with law
`noncentralChiSquaredMeasure (Fintype.card I₀) ⟨⟪h, I₀_mat h⟫, _⟩`. -/
theorem tendstoInDistribution_mahalanobisForm_score_noncentralChiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {I₀_mat : Matrix I₀ I₀ ℝ} {h : EuclideanSpace ℝ I₀}
    {Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → ℝ}
    (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P')
    (hW : HasLaw W (noncentralChiSquaredMeasure (Fintype.card I₀)
      (NNReal.mk ⟪h, I₀_mat.toEuclideanLin h⟫
        (inner_toEuclideanLin_nonneg_of_posSemidef hI₀.posSemidef h))) P'') :
    TendstoInDistribution (fun i ω ↦ mahalanobisForm I₀_mat (Δ i ω)) l W P P'' := by
  have hcont : Continuous (mahalanobisForm I₀_mat) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hI₀)]; fun_prop
  have hQ_lim := hΔ.continuous_comp (g := mahalanobisForm I₀_mat) hcont
  have hZ_law := hasLaw_mahalanobisForm_multivariateGaussian hI₀ hZ
  have hu : IsUnit I₀_mat.det := isUnit_iff_ne_zero.mpr hI₀.det_pos.ne'
  have hncp : NNReal.mk (mahalanobisForm I₀_mat (I₀_mat.toEuclideanLin h))
      (mahalanobisForm_nonneg hI₀ (I₀_mat.toEuclideanLin h)) =
      NNReal.mk ⟪h, I₀_mat.toEuclideanLin h⟫
        (inner_toEuclideanLin_nonneg_of_posSemidef hI₀.posSemidef h) := by
    apply NNReal.eq; simp only [NNReal.coe_mk, mahalanobisForm_def]
    have hcancel : I₀_mat⁻¹.toEuclideanLin (I₀_mat.toEuclideanLin h) = h := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, WithLp.toLp_ofLp]
    rw [hcancel, real_inner_comm]
  rw [hncp] at hZ_law
  exact hQ_lim.congr_map hQ_lim.forall_aemeasurable hW.aemeasurable (.of_forall fun _ ↦ rfl)
    (hZ_law.map_eq.trans hW.map_eq.symm)

end UnconditionalPerturbations

end ProbabilityTheory

end
