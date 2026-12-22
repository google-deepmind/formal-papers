/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import PaperLib.Probability.Distributions.GaussianLipschitz
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Uniform Density Approximation by Multivariate Gaussian Mixtures

Continuity, global boundedness, cocompact decay, uniform approximation on `EuclideanSpace ℝ ι`
(`[Fintype ι] [DecidableEq ι]`) of continuous probability densities vanishing at infinity by
finite isotropic Gaussian mixtures, equivalence of uniform Gaussian-mixture approximability with
cocompact decay, and an explicit one-dimensional continuous density witness failing cocompact
decay. All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.continuous_multivariateGaussianPDFReal`,
  `ProbabilityTheory.continuous_multivariateGaussianMixturePDFReal`
* `ProbabilityTheory.bddAbove_range_multivariateGaussianPDFReal`,
  `ProbabilityTheory.bddAbove_range_multivariateGaussianMixturePDFReal`
* `ProbabilityTheory.tendsto_multivariateGaussianPDFReal_cocompact`,
  `ProbabilityTheory.tendsto_multivariateGaussianMixturePDFReal_cocompact`
* `ProbabilityTheory.exists_multivariateGaussianMixturePDFReal_uniform_approx`
* `ProbabilityTheory.exists_seq_multivariateGaussianMixturePDFReal_tendstoUniformly`,
  `ProbabilityTheory.exists_seq_multivariateGaussianMixturePDFReal_tendstoUniformly_iff`
* `ProbabilityTheory.exists_continuous_pdf_not_tendsto_cocompact`

## References

* T. T. Nguyen, H. D. Nguyen, F. Chamroukhi, and G. J. McLachlan, "Approximation by finite
  mixtures of continuous density functions that vanish at infinity," *Cogent Mathematics &
  Statistics* 7(1), 1750861 (2020), Theorem 5.
* Michael Koller, Benedikt Fesl, Nurettin Turan, Wolfgang Utschick, *An Asymptotically Optimal
  Approximation of the Conditional Mean Channel Estimator based on Gaussian Mixture Models*,
  arXiv:2111.11064 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Convexity Filter MeasureTheory Real TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private theorem continuous_finset_sum_real {α β : Type*} [TopologicalSpace α] (s : Finset β)
    {g : β → α → ℝ} (hg : ∀ b ∈ s, Continuous (g b)) : Continuous fun x ↦ ∑ b ∈ s, g b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hg b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc))

/-! ### Cube geometry and integration helpers -/

private theorem measurableSet_piOfLp {ι : Type*} [Finite ι] (I : ι → Set ℝ)
    (hI : ∀ i, MeasurableSet (I i)) :
    MeasurableSet {y : EuclideanSpace ℝ ι | ∀ i : ι, y.ofLp i ∈ I i} := by
  have _ : Countable ι := Finite.to_countable
  rw [show {y : EuclideanSpace ℝ ι | ∀ i : ι, y.ofLp i ∈ I i} =
      ⋂ i : ι, (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i) ⁻¹' I i by ext y; simp]
  exact MeasurableSet.iInter fun i ↦
    (hI i).preimage ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable)

private theorem integrable_of_continuous_le {ι : Type*} [Fintype ι]
    (g h : EuclideanSpace ℝ ι → ℝ) (hg_cont : Continuous g) (hh_int : Integrable h volume)
    (hle : ∀ x, |g x| ≤ h x) : Integrable g volume :=
  hh_int.mono' hg_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs (g x)).trans_le (hle x))

private theorem setIntegral_le_const_mul {ι : Type*} [Fintype ι] {s : Set (EuclideanSpace ℝ ι)}
    (hs : MeasurableSet s) {g h : EuclideanSpace ℝ ι → ℝ} (hg : Integrable g volume)
    (hh : Integrable h volume) (c : ℝ) (hle : ∀ x ∈ s, g x ≤ c * h x) :
    (∫ x in s, g x) ≤ c * ∫ x in s, h x :=
  (setIntegral_mono_on hg.integrableOn (hh.const_mul c).integrableOn hs hle).trans_eq
    (integral_const_mul c _)

private def halfOpenCube {ι : Type*} (R : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {y | ∀ i : ι, y.ofLp i ∈ Set.Ico (-R) R}

private def subInterval1D (R : ℝ) (N : ℕ) (j : Fin (N + 1)) : Set ℝ :=
  Set.Ico (-R + (j : ℝ) * (2 * R / (N + 1 : ℝ))) (-R + ((j : ℕ) + 1 : ℝ) * (2 * R / (N + 1 : ℝ)))

private theorem disjoint_subInterval1D {R : ℝ} (hR : 0 < R) (N : ℕ)
    {j₁ j₂ : Fin (N + 1)} (hne : j₁ ≠ j₂) :
    Disjoint (subInterval1D R N j₁) (subInterval1D R N j₂) := by
  have hh : 0 < 2 * R / (N + 1 : ℝ) := by positivity
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
  have hj : ((j₁ : ℕ) + 1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  linarith [ht₁.2, ht₂.1, mul_le_mul_of_nonneg_right hj hh.le]

private theorem iUnion_subInterval1D {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (⋃ j : Fin (N + 1), subInterval1D R N j) = Set.Ico (-R) R := by
  let h : ℝ := 2 * R / (N + 1 : ℝ)
  have hh : 0 < h := by positivity
  have hNh : (N + 1 : ℝ) * h = 2 * R := by dsimp [h]; field_simp
  ext t; simp only [Set.mem_iUnion, subInterval1D, Set.mem_Ico]
  refine ⟨fun ⟨j, hj₁, hj₂⟩ ↦ ?_, fun ⟨ht₁, ht₂⟩ ↦ ?_⟩
  · have hj_nn : 0 ≤ (j : ℝ) * h := by positivity
    have hj_le : ((j : ℕ) + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast j.is_lt
    exact ⟨by linarith, by linarith [(mul_le_mul_of_nonneg_right hj_le hh.le).trans_eq hNh]⟩
  · have hdiv_nn : 0 ≤ (t + R) / h := div_nonneg (by linarith) hh.le
    have hdiv_lt : (t + R) / h < (N + 1 : ℝ) := by rw [div_lt_iff₀ hh, hNh]; linarith
    exact ⟨⟨Nat.floor ((t + R) / h), (Nat.floor_lt hdiv_nn).mpr (by exact_mod_cast hdiv_lt)⟩,
      by linarith [(le_div_iff₀ hh).mp (Nat.floor_le hdiv_nn)],
      by linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((t + R) / h))]⟩

private def subCube {ι : Type*} (R : ℝ) (N : ℕ) (g : ι → Fin (N + 1)) :
    Set (EuclideanSpace ℝ ι) :=
  {y | ∀ i : ι, y.ofLp i ∈ subInterval1D R N (g i)}

private def subCubeCorner {ι : Type*} (R : ℝ) (N : ℕ) (g : ι → Fin (N + 1)) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i : ι ↦ -R + (g i : ℝ) * (2 * R / (N + 1 : ℝ))

private theorem exists_compl_integral_lt {ι : Type*} [Fintype ι]
    (A : ℕ → Set (EuclideanSpace ℝ ι)) (hA : ∀ n, MeasurableSet (A n))
    (hexh : ∀ y, ∃ n₀, ∀ n ≥ n₀, y ∈ A n) {g : EuclideanSpace ℝ ι → ℝ}
    (hg_int : Integrable g volume) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, ∫ u in (A n)ᶜ, g u < η := by
  have htend : Tendsto (fun n ↦ ∫ u, (A n)ᶜ.indicator g u) atTop
      (𝓝 (∫ _ : EuclideanSpace ℝ ι, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun u ↦ ‖g u‖)
      (fun n ↦ hg_int.aestronglyMeasurable.indicator (hA n).compl) hg_int.norm
      (fun _ ↦ Filter.Eventually.of_forall fun u ↦ norm_indicator_le_norm_self g u)
      (Filter.Eventually.of_forall fun u ↦ by
        obtain ⟨n₀, hn₀⟩ := hexh u
        exact tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hn₀ n hn)) g)
  rw [integral_zero] at htend
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 η hη).exists
  exact ⟨n, by simpa [integral_indicator (hA n).compl] using hn⟩

private theorem norm_sub_subCubeCorner_le {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R) (N : ℕ)
    (g : ι → Fin (N + 1)) {y : EuclideanSpace ℝ ι} (hy : y ∈ subCube R N g) :
    ‖y - subCubeCorner R N g‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (2 * R / (N + 1 : ℝ)) := by
  let h : ℝ := 2 * R / (N + 1 : ℝ)
  have hh : 0 ≤ h := by positivity
  have hcoord : ∀ i : ι, ‖(y - subCubeCorner R N g).ofLp i‖ ^ 2 ≤ h ^ 2 := fun i ↦ by
    have hi := hy i; simp only [subInterval1D, Set.mem_Ico] at hi
    have hnn : 0 ≤ y.ofLp i - (-R + (g i : ℝ) * h) := by linarith [hi.1]
    have habs : ‖(y - subCubeCorner R N g).ofLp i‖ ≤ h := by
      simpa [subCubeCorner, h, Real.norm_eq_abs, abs_of_nonneg hnn] using (by linarith [hi.2] :
        y.ofLp i - (-R + (g i : ℝ) * h) ≤ h)
    exact pow_le_pow_left₀ (norm_nonneg _) habs 2
  have hsq : ‖y - subCubeCorner R N g‖ ^ 2 ≤ (Fintype.card ι : ℝ) * h ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp)
  change ‖y - subCubeCorner R N g‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * h
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hh, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-! ### Continuity, boundedness, decay, and uniform approximation -/

section MultivariateApprox

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Every multivariate Gaussian real density formula `multivariateGaussianPDFReal m S` is
continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Continuous (multivariateGaussianPDFReal m S) := by
  rw [multivariateGaussianPDFReal_def]
  have hsub : Continuous fun x : EuclideanSpace ℝ ι ↦ x - m := continuous_id.sub continuous_const
  have hlin := S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp hsub
  exact continuous_const.mul (Real.continuous_exp.comp (((hsub.inner hlin).neg).div_const 2))

/-- Every finite multivariate Gaussian mixture density `multivariateGaussianMixturePDFReal p m S`
is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_multivariateGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    Continuous (multivariateGaussianMixturePDFReal p m S) := by
  classical
  rw [funext (multivariateGaussianMixturePDFReal_def p m S)]
  exact continuous_finset_sum_real _ fun k _ ↦
    continuous_const.mul (continuous_multivariateGaussianPDFReal (m k) (S k))

private theorem multivariateGaussianPDFReal_le_peak (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x ≤
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_mul_norm_sq_le_inner_toEuclideanLin_inv hS
  have hq : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := le_trans (by positivity) (hcoer (x - m))
  have hexp : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ 1 :=
    Real.exp_zero ▸ Real.exp_le_exp.mpr (by linarith)
  have hc_nn : 0 ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  rw [multivariateGaussianPDFReal_def]
  exact (mul_le_mul_of_nonneg_left hexp hc_nn).trans_eq (mul_one _)

/-- A positive-definite multivariate Gaussian density is globally bounded above on
`EuclideanSpace ℝ ι`. -/
theorem bddAbove_range_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : BddAbove (Set.range (multivariateGaussianPDFReal m S)) :=
  ⟨_, by rintro _ ⟨x, rfl⟩; exact multivariateGaussianPDFReal_le_peak m hS x⟩

/-- Every finite multivariate Gaussian mixture density is globally bounded above on
`EuclideanSpace ℝ ι`, without covariance hypotheses on singular components. -/
theorem bddAbove_range_multivariateGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    BddAbove (Set.range (multivariateGaussianMixturePDFReal p m S)) := by
  classical
  refine ⟨∑ k with (S k).PosDef, (p.weights k : ℝ) *
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (S k).det ^ (-(1 : ℝ) / 2)), ?_⟩
  rintro _ ⟨x, rfl⟩; rw [multivariateGaussianMixturePDFReal_def]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
    (multivariateGaussianPDFReal_le_peak (m k) (Finset.mem_filter.mp hk).2 x)
    (NNReal.coe_nonneg _)

omit [DecidableEq ι] in
private theorem tendsto_norm_sub_cocompact_atTop (m : EuclideanSpace ℝ ι) :
    Tendsto (fun x : EuclideanSpace ℝ ι ↦ ‖x - m‖) (cocompact (EuclideanSpace ℝ ι)) atTop := by
  refine tendsto_atTop.mpr fun R ↦ mem_cocompact.mpr
    ⟨Metric.closedBall m R, isCompact_closedBall m R, fun x hx ↦ ?_⟩
  have hdist : R < dist x m := not_le.mp (by simpa [Metric.mem_closedBall] using hx)
  exact (dist_eq_norm x m ▸ hdist).le

/-- A positive-definite multivariate Gaussian density vanishes along the cocompact filter on
`EuclideanSpace ℝ ι`. -/
theorem tendsto_multivariateGaussianPDFReal_cocompact (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Tendsto (multivariateGaussianPDFReal m S) (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_mul_norm_sq_le_inner_toEuclideanLin_inv hS
  let A : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hA_nn : 0 ≤ A :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  have hnorm :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_norm_sub_cocompact_atTop m)
  have hupper : Tendsto (fun x ↦ A * Real.exp (-((c / 2) * ‖x - m‖ ^ 2)))
      (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (half_pos hc) hnorm))).const_mul A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (multivariateGaussianPDFReal_nonneg m S) fun x ↦ ?_
  rw [multivariateGaussianPDFReal_def]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hcoer (x - m)])) hA_nn

/-- Every finite multivariate Gaussian mixture density vanishes along the cocompact filter on
`EuclideanSpace ℝ ι`. -/
theorem tendsto_multivariateGaussianMixturePDFReal_cocompact (p : StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    Tendsto (multivariateGaussianMixturePDFReal p m S) (cocompact (EuclideanSpace ℝ ι))
      (𝓝 0) := by
  classical
  rw [funext (multivariateGaussianMixturePDFReal_def p m S)]
  have h0 : ∀ s : Finset κ, (∀ k ∈ s, (S k).PosDef) →
      Tendsto (fun x ↦ ∑ k ∈ s, (p.weights k : ℝ) * multivariateGaussianPDFReal (m k) (S k) x)
        (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      have hk := (tendsto_multivariateGaussianPDFReal_cocompact (m k)
        (hs k (Finset.mem_insert_self k s))).const_mul (p.weights k : ℝ)
      simpa using hk.add (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  exact h0 _ fun k hk ↦ (Finset.mem_filter.mp hk).2

private theorem integrable_and_integral_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume ∧
      ∫ x, multivariateGaussianPDFReal m S x = 1 := by
  have hmeas : AEStronglyMeasurable (multivariateGaussianPDFReal m S) volume :=
    (measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable
  have hnn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ ι)),
      0 ≤ multivariateGaussianPDFReal m S x :=
    Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg m S)
  have hlint : ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal m S x) = 1 := by
    have huniv : multivariateGaussian m S Set.univ = 1 := measure_univ
    rw [multivariateGaussian_eq_withDensity hS m, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at huniv
    simpa [multivariateGaussianPDF_def] using huniv
  have hint : Integrable (multivariateGaussianPDFReal m S) volume :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr (by rw [hlint]; exact ENNReal.one_lt_top)⟩
  exact ⟨hint, by rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hlint, ENNReal.toReal_one]⟩

private theorem inv_smul_one_matrix {v : ℝ} (hv : v ≠ 0) :
    (v • (1 : Matrix ι ι ℝ))⁻¹ = v⁻¹ • (1 : Matrix ι ι ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hv, one_smul])

private theorem isotropic_gaussian_scale {σ : ℝ} (hσ : 0 < σ) (u : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) ((σ ^ 2) • (1 : Matrix ι ι ℝ)) (σ • u) =
      (σ ^ Fintype.card ι)⁻¹ *
        multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) u := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hpow_pos : 0 < σ ^ Fintype.card ι := pow_pos hσ _
  have hdet : (((σ ^ 2) • (1 : Matrix ι ι ℝ)).det) ^ (-(1 : ℝ) / 2) =
      (σ ^ Fintype.card ι)⁻¹ := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, pow_right_comm,
      ← Real.rpow_natCast (σ ^ Fintype.card ι) 2, ← Real.rpow_mul hpow_pos.le]
    norm_num; exact Real.rpow_neg_one _
  have hlin1 : ∀ z, (((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin z = (σ ^ 2)⁻¹ • z :=
    fun z ↦ by
      rw [inv_smul_one_matrix hv.ne', map_smul, LinearMap.smul_apply]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hlin2 : ((1 : Matrix ι ι ℝ)⁻¹).toEuclideanLin u = u := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hquad : ⟪σ • u - 0, (((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin (σ • u - 0)⟫ =
      ⟪u - 0, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (u - 0)⟫ := by
    rw [sub_zero, sub_zero, hlin1 (σ • u), smul_smul, hlin2, inner_smul_left, inner_smul_right,
      conj_trivial]; field_simp [hσ.ne']
  simp only [multivariateGaussianPDFReal_def, hdet, hquad, Matrix.det_one, Real.one_rpow, mul_one]
  ring

private theorem integral_convolution_isotropic_gaussian (f : EuclideanSpace ℝ ι → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ ι) :
    ∫ y, f y * multivariateGaussianPDFReal y ((σ ^ 2) • (1 : Matrix ι ι ℝ)) x =
      ∫ u, f (x - σ • u) *
        multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) u := by
  let φ₁ : EuclideanSpace ℝ ι → ℝ := multivariateGaussianPDFReal 0 1
  let φσ : EuclideanSpace ℝ ι → ℝ := multivariateGaussianPDFReal 0 ((σ ^ 2) • 1)
  simp_rw [show ∀ y, multivariateGaussianPDFReal y ((σ ^ 2) • 1) x = φσ (x - y) from fun y ↦ by
    simp [φσ, multivariateGaussianPDFReal_def]]
  rw [show (∫ y, f y * φσ (x - y)) = ∫ z, f (x - z) * φσ z by
    simpa [sub_sub_cancel] using integral_sub_left_eq_self (fun z ↦ f (x - z) * φσ z) volume x]
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (EuclideanSpace ℝ ι)) := by
    simpa [OrthonormalBasis.addHaar_eq_volume] using
      (inferInstance : Measure.IsAddHaarMeasure (EuclideanSpace.basisFun ι ℝ).toBasis.addHaar)
  have hcomp := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (fun z ↦ f (x - z) * φσ z) σ
  have hpow_pos : 0 < σ ^ Fintype.card ι := pow_pos hσ _
  rw [finrank_euclideanSpace, abs_of_pos (inv_pos.mpr hpow_pos), smul_eq_mul] at hcomp
  rw [show (∫ z, f (x - z) * φσ z) = σ ^ Fintype.card ι * ∫ u, f (x - σ • u) * φσ (σ • u) by
    rw [hcomp, mul_inv_cancel_left₀ hpow_pos.ne'], ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [φσ, φ₁]; rw [isotropic_gaussian_scale hσ u]; field_simp [hpow_pos.ne']

private theorem exists_isotropic_mollification_lt {f : EuclideanSpace ℝ ι → ℝ}
    (hf_cont : Continuous f) (hf_uc : UniformContinuous f) {M : ℝ} (hM_pos : 0 < M)
    (hf_le : ∀ x, |f x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ x : EuclideanSpace ℝ ι,
      |f x - ∫ y, f y * multivariateGaussianPDFReal y
        ((σ ^ 2) • (1 : Matrix ι ι ℝ)) x| < ε / 2 := by
  let φ₁ : EuclideanSpace ℝ ι → ℝ := multivariateGaussianPDFReal 0 1
  obtain ⟨hφ₁_intble, hφ₁_int⟩ : Integrable φ₁ volume ∧ ∫ u, φ₁ u = 1 :=
    integrable_and_integral_multivariateGaussianPDFReal 0 Matrix.PosDef.one
  have hφ₁_nn : ∀ u, 0 ≤ φ₁ u := multivariateGaussianPDFReal_nonneg 0 1
  obtain ⟨n₁, hn₁⟩ := exists_compl_integral_lt (fun n ↦ Metric.closedBall 0 (n + 1 : ℝ))
    (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
    (fun u ↦ ⟨Nat.ceil ‖u‖, fun n hn ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith [Nat.le_ceil ‖u‖, (Nat.cast_le.mpr hn : (Nat.ceil ‖u‖ : ℝ) ≤ n)]⟩)
    hφ₁_intble (show 0 < ε / (8 * M) by positivity)
  let R₁ : ℝ := (n₁ + 1 : ℝ)
  have hR₁_pos : 0 < R₁ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / 4) (by positivity)
  let σ : ℝ := δ / (2 * R₁)
  have hσ_pos : 0 < σ := by positivity
  refine ⟨σ, hσ_pos, fun x ↦ ?_⟩
  rw [integral_convolution_isotropic_gaussian f hσ_pos x]
  have hshift_cont : Continuous fun u : EuclideanSpace ℝ ι ↦ f (x - σ • u) :=
    hf_cont.comp (continuous_const.sub (continuous_id.const_smul σ))
  have hprod_int := integrable_of_continuous_le (fun u ↦ f (x - σ • u) * φ₁ u)
    (fun u ↦ M * φ₁ u) (hshift_cont.mul (continuous_multivariateGaussianPDFReal 0 1))
    (hφ₁_intble.const_mul M) fun u ↦ by
      rw [abs_mul, abs_of_nonneg (hφ₁_nn u)]
      exact mul_le_mul_of_nonneg_right (hf_le _) (hφ₁_nn u)
  have hdiff_int : Integrable (fun u ↦ ‖f x * φ₁ u - f (x - σ • u) * φ₁ u‖) volume :=
    ((hφ₁_intble.const_mul (f x)).sub hprod_int).norm
  have hnorm_eq : ∀ u, ‖f x * φ₁ u - f (x - σ • u) * φ₁ u‖ = |f x - f (x - σ • u)| * φ₁ u :=
    fun u ↦ by rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hφ₁_nn u)]
  let B₁ : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 R₁
  have hB₁_meas : MeasurableSet B₁ := Metric.isClosed_closedBall.measurableSet
  have hstep1 : |f x - ∫ u, f (x - σ • u) * φ₁ u| ≤
      ∫ u, ‖f x * φ₁ u - f (x - σ • u) * φ₁ u‖ := by
    conv_lhs => rw [show f x = ∫ u, f x * φ₁ u by rw [integral_const_mul, hφ₁_int, mul_one]]
    rw [← integral_sub (hφ₁_intble.const_mul (f x)) hprod_int]
    exact le_of_eq_of_le (Real.norm_eq_abs _).symm (norm_integral_le_integral_norm _)
  have hsplit := (integral_add_compl hB₁_meas hdiff_int).symm
  have hin : (∫ u in B₁, ‖f x * φ₁ u - f (x - σ • u) * φ₁ u‖) ≤ ε / 4 := by
    refine (setIntegral_le_const_mul hB₁_meas hdiff_int hφ₁_intble (ε / 4) fun u hu ↦ ?_).trans ?_
    · rw [hnorm_eq u]
      have hu_norm : ‖u‖ ≤ R₁ := by simpa [B₁, Metric.mem_closedBall] using hu
      have hdist : dist x (x - σ • u) < δ := by
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hσ_pos.le]
        calc σ * ‖u‖ ≤ (δ / (2 * R₁)) * R₁ := mul_le_mul_of_nonneg_left hu_norm hσ_pos.le
          _ = δ / 2 := by field_simp [hR₁_pos.ne']
          _ < δ := half_lt_self hδ_pos
      exact mul_le_mul_of_nonneg_right ((Real.dist_eq _ _ ▸ hδ hdist).le) (hφ₁_nn u)
    · exact (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hφ₁_intble (Filter.Eventually.of_forall hφ₁_nn))
        (by positivity)).trans_eq (by rw [hφ₁_int, mul_one])
  have hout : (∫ u in B₁ᶜ, ‖f x * φ₁ u - f (x - σ • u) * φ₁ u‖) < ε / 4 :=
    (setIntegral_le_const_mul hB₁_meas.compl hdiff_int hφ₁_intble (2 * M) fun u _ ↦ by
      rw [hnorm_eq u]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by linarith [hf_le x, hf_le (x - σ • u)])) (hφ₁_nn u)).trans_lt
      ((mul_lt_mul_of_pos_left hn₁ (by positivity)).trans_eq (by field_simp [hM_pos.ne']; ring))
  change |f x - ∫ u, f (x - σ • u) * φ₁ u| < ε / 2; linarith

/-- **Uniform approximation of continuous vanishing probability densities by isotropic Gaussian
mixtures**: for every continuous nonnegative probability density function
`f : EuclideanSpace ℝ ι → ℝ` (`∫ x, f x = 1`) vanishing along `Filter.cocompact` and every
`ε > 0`, there exist `K : ℕ`, `p : StdSimplex ℝ≥0 (Fin (K + 1))`, centers `m`, and `σ > 0` such
that the isotropic Gaussian mixture density approximates `f` within `ε` uniformly on
`EuclideanSpace ℝ ι`. -/
theorem exists_multivariateGaussianMixturePDFReal_uniform_approx
    {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x = 1) (hf_vanish : Tendsto f (cocompact (EuclideanSpace ℝ ι)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (p : StdSimplex ℝ≥0 (Fin (K + 1))) (m : Fin (K + 1) → EuclideanSpace ℝ ι)
      (σ : ℝ), 0 < σ ∧ ∀ x,
      |f x - multivariateGaussianMixturePDFReal p m
        (fun _ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) x| < ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero : ∀ x : EuclideanSpace ℝ ι, x = 0 := fun x ↦ PiLp.ext fun i ↦ isEmptyElim i
    have hf0 : f 0 = 1 := by simpa [volume_euclideanSpace_eq_dirac ι] using hf_int
    refine ⟨0, StdSimplex.single 0, fun _ ↦ 0, 1, zero_lt_one, fun x ↦ ?_⟩
    have hS1 : ((1 ^ 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosDef := by simpa using Matrix.PosDef.one
    have hw : (StdSimplex.single (R := ℝ≥0) (0 : Fin 1)).weights 0 = 1 :=
      StdSimplex.weights_apply_eq_one _ 0
    have hpdf0 : multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
        ((1 ^ 2 : ℝ) • (1 : Matrix ι ι ℝ)) 0 = 1 := by
      simp
    rw [hzero x, hf0, multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun _ _ ↦ hS1),
      Fin.sum_univ_one, hw, NNReal.coe_one, one_mul, hpdf0, sub_self, abs_zero]
    exact hε
  · have hf_intble : Integrable f volume := by by_contra hni; linarith [integral_undef hni]
    let f₀ : ZeroAtInftyContinuousMap (EuclideanSpace ℝ ι) ℝ := ⟨⟨f, hf_cont⟩, hf_vanish⟩
    obtain ⟨M₀, hM₀⟩ := (ZeroAtInftyContinuousMap.isBounded_range f₀).bddAbove
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    have hf_le : ∀ x, |f x| ≤ M := fun x ↦ by
      rw [abs_of_nonneg (hf_nn x)]; exact (hM₀ ⟨x, rfl⟩).trans (le_max_left M₀ 1)
    obtain ⟨σ, hσ_pos, hmoll⟩ := exists_isotropic_mollification_lt hf_cont
      (ZeroAtInftyContinuousMap.uniformContinuous f₀) hM_pos hf_le hε
    let S₀ : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
    have hS₀ : S₀.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ_pos)
    let φσ : EuclideanSpace ℝ ι → ℝ := multivariateGaussianPDFReal 0 S₀
    let Cσ : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)
    have hCσ_pos : 0 < Cσ := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos hS₀.det_pos _)
    have hφσ_le : ∀ z, φσ z ≤ Cσ := multivariateGaussianPDFReal_le_peak 0 hS₀
    have hφσ_nn : ∀ z, 0 ≤ φσ z := multivariateGaussianPDFReal_nonneg 0 S₀
    obtain ⟨L₀, hL₀⟩ := exists_lipschitzWith_multivariateGaussianPDFReal 0 hS₀
    let L : ℝ := (L₀ : ℝ) + 1
    have hL_pos : 0 < L := by positivity
    have hφσ_lip : ∀ u v, |φσ u - φσ v| ≤ L * ‖u - v‖ := fun u v ↦ by
      have h0 := hL₀.dist_le_mul u v; rw [Real.dist_eq, dist_eq_norm] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    obtain ⟨nR, hnR⟩ := exists_compl_integral_lt
      (fun n ↦ halfOpenCube (ι := ι) (n + 1 : ℝ))
      (fun _ ↦ measurableSet_piOfLp _ fun _ ↦ measurableSet_Ico)
      (fun y ↦ ⟨Nat.ceil ‖y‖, fun n hn i ↦ by
        have hyi : |y.ofLp i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
        rw [abs_le] at hyi
        exact ⟨by linarith [Nat.le_ceil ‖y‖, (Nat.cast_le.mpr hn : (Nat.ceil ‖y‖ : ℝ) ≤ n)],
          by linarith [Nat.le_ceil ‖y‖, (Nat.cast_le.mpr hn : (Nat.ceil ‖y‖ : ℝ) ≤ n)]⟩⟩)
      hf_intble (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (show 0 < ε / (8 * Cσ) by positivity))
    let R : ℝ := (nR + 1 : ℝ)
    have hR_pos : 0 < R := by positivity
    let QR : Set (EuclideanSpace ℝ ι) := halfOpenCube R
    have hQR_meas : MeasurableSet QR := measurableSet_piOfLp _ fun _ ↦ measurableSet_Ico
    let mR : ℝ := ∫ y in QR, f y
    have hmR_compl : mR + ∫ y in QRᶜ, f y = 1 :=
      (integral_add_compl hQR_meas hf_intble).trans hf_int
    have hmR_pos : 0 < mR := by linarith [(lt_min_iff.mp hnR).1]
    have hmR_le_one : mR ≤ 1 := by
      linarith [setIntegral_nonneg (μ := volume) hQR_meas.compl fun y _ ↦ hf_nn y]
    have htail_eps : ∫ y in QRᶜ, f y < ε / (8 * Cσ) := (lt_min_iff.mp hnR).2
    obtain ⟨N, hN⟩ := exists_nat_gt (L * Real.sqrt (Fintype.card ι : ℝ) * (2 * R) / (ε / 4))
    let K : ℕ := Fintype.card (ι → Fin (N + 1)) - 1
    let e : Fin (K + 1) ≃ (ι → Fin (N + 1)) :=
      (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans
        (Fintype.equivFin (ι → Fin (N + 1))).symm
    let B : (ι → Fin (N + 1)) → Set (EuclideanSpace ℝ ι) := subCube R N
    let μpt : (ι → Fin (N + 1)) → EuclideanSpace ℝ ι := subCubeCorner R N
    have hB_meas : ∀ g, MeasurableSet (B g) :=
      fun _ ↦ measurableSet_piOfLp _ fun _ ↦ measurableSet_Ico
    have hB_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ι → Fin (N + 1)))) B :=
      fun g₁ _ g₂ _ hne ↦ by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        exact Set.disjoint_left.mpr fun y hy₁ hy₂ ↦
          Set.disjoint_left.mp (disjoint_subInterval1D hR_pos N hi) (hy₁ i) (hy₂ i)
    have hB_union : (⋃ g ∈ (Finset.univ : Finset (ι → Fin (N + 1))), B g) = QR := by
      ext y; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      dsimp only [B, subCube, QR, halfOpenCube]; simp only [Set.mem_ofPred]
      refine ⟨fun ⟨g, hg⟩ i ↦ iUnion_subInterval1D hR_pos N ▸ Set.mem_iUnion.mpr ⟨g i, hg i⟩,
        fun hy ↦ ?_⟩
      have hex : ∀ i : ι, ∃ j : Fin (N + 1), y.ofLp i ∈ subInterval1D R N j := fun i ↦
        Set.mem_iUnion.mp (iUnion_subInterval1D hR_pos N ▸ hy i)
      exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩
    let w : (ι → Fin (N + 1)) → ℝ := fun g ↦ ∫ y in B g, f y
    have hw_nn : ∀ g, 0 ≤ w g := fun g ↦ setIntegral_nonneg (hB_meas g) fun y _ ↦ hf_nn y
    have hw_sum : ∑ g, w g = mR := by
      dsimp [w, mR]
      rw [← hB_union, integral_biUnion_finset Finset.univ (fun g _ ↦ hB_meas g) hB_disj
        fun _ _ ↦ hf_intble.integrableOn]
    let u_wt : Fin (K + 1) → ℝ≥0 := fun k ↦ Real.toNNReal (w (e k) / mR)
    have hu_sum : ∑ k, u_wt k = 1 := by
      apply NNReal.eq; push_cast
      simp_rw [show ∀ k, (u_wt k : ℝ) = w (e k) / mR from
        fun k ↦ Real.coe_toNNReal _ (div_nonneg (hw_nn _) hmR_pos.le)]
      rw [Equiv.sum_comp e fun g ↦ w g / mR, ← Finset.sum_div, hw_sum, div_self hmR_pos.ne']
    let p : StdSimplex ℝ≥0 (Fin (K + 1)) :=
      ⟨Finsupp.equivFunOnFinite.symm u_wt, zero_le,
        by rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; exact hu_sum⟩
    refine ⟨K, p, fun k ↦ μpt (e k), σ, hσ_pos, fun x ↦ ?_⟩
    have hmix_eq : multivariateGaussianMixturePDFReal p (fun k ↦ μpt (e k)) (fun _ ↦ S₀) x =
        ∑ g, (w g / mR) * φσ (x - μpt g) := by
      rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun _ _ ↦ hS₀)]
      simp_rw [show ∀ k, (p.weights k : ℝ) = w (e k) / mR from
        fun k ↦ Real.coe_toNNReal _ (div_nonneg (hw_nn _) hmR_pos.le),
        show ∀ k, multivariateGaussianPDFReal (μpt (e k)) S₀ x = φσ (x - μpt (e k)) from
          fun k ↦ by simp [φσ, multivariateGaussianPDFReal_def]]
      exact Equiv.sum_comp e fun g ↦ (w g / mR) * φσ (x - μpt g)
    rw [hmix_eq]
    have hφσ_sub_cont : Continuous fun y : EuclideanSpace ℝ ι ↦ φσ (x - y) :=
      (continuous_multivariateGaussianPDFReal 0 S₀).comp (continuous_const.sub continuous_id)
    have hconv_intble := integrable_of_continuous_le (fun y ↦ f y * φσ (x - y))
      (fun y ↦ f y * Cσ) (hf_cont.mul hφσ_sub_cont) (hf_intble.mul_const Cσ) fun y ↦ by
        rw [abs_mul, abs_of_nonneg (hf_nn y), abs_of_nonneg (hφσ_nn _)]
        exact mul_le_mul_of_nonneg_left (hφσ_le _) (hf_nn y)
    have hconv_split : (∫ y, f y * multivariateGaussianPDFReal y S₀ x) =
        (∑ g, ∫ y in B g, f y * φσ (x - y)) + ∫ y in QRᶜ, f y * φσ (x - y) := by
      simp_rw [show ∀ y, multivariateGaussianPDFReal y S₀ x = φσ (x - y) from
        fun y ↦ by simp [φσ, multivariateGaussianPDFReal_def]]
      rw [← integral_add_compl hQR_meas hconv_intble, ← hB_union,
        integral_biUnion_finset Finset.univ (fun g _ ↦ hB_meas g) hB_disj
          fun _ _ ↦ hconv_intble.integrableOn]
    have htail_err : |∫ y in QRᶜ, f y * φσ (x - y)| < ε / 8 := by
      rw [abs_of_nonneg (setIntegral_nonneg hQR_meas.compl fun y _ ↦
        mul_nonneg (hf_nn y) (hφσ_nn _))]
      refine (setIntegral_le_const_mul hQR_meas.compl hconv_intble hf_intble Cσ fun y _ ↦ ?_)
        |>.trans_lt ((mul_lt_mul_of_pos_left htail_eps hCσ_pos).trans_eq
          (by field_simp [hCσ_pos.ne']))
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hφσ_le _) (hf_nn y)
    have hrenorm_err : |∑ g, (w g - w g / mR) * φσ (x - μpt g)| < ε / 8 := by
      have h1mR_nn : 0 ≤ 1 - mR := sub_nonneg.mpr hmR_le_one
      calc |∑ g, (w g - w g / mR) * φσ (x - μpt g)|
          ≤ ∑ g, |(w g - w g / mR) * φσ (x - μpt g)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g, (w g * (1 - mR) / mR) * Cσ := Finset.sum_le_sum fun g _ ↦ by
            have hwg : w g - w g / mR = -(w g * (1 - mR) / mR) := by
              field_simp [hmR_pos.ne']; ring
            have hnn_div := div_nonneg (mul_nonneg (hw_nn g) h1mR_nn) hmR_pos.le
            rw [abs_mul, hwg, abs_neg, abs_of_nonneg hnn_div, abs_of_nonneg (hφσ_nn _)]
            exact mul_le_mul_of_nonneg_left (hφσ_le _) hnn_div
        _ = (1 - mR) * Cσ := by
            rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, hw_sum,
              mul_div_cancel_left₀ _ hmR_pos.ne']
        _ = (∫ y in QRᶜ, f y) * Cσ := by congr 1; linarith
        _ < (ε / (8 * Cσ)) * Cσ := mul_lt_mul_of_pos_right htail_eps hCσ_pos
        _ = ε / 8 := by field_simp [hCσ_pos.ne']
    have hlip_err : |∑ g, ((∫ y in B g, f y * φσ (x - y)) - w g * φσ (x - μpt g))| < ε / 4 := by
      let diam : ℝ := Real.sqrt (Fintype.card ι : ℝ) * (2 * R / (N + 1 : ℝ))
      have hLdiam_lt : L * diam < ε / 4 := by
        have hmul := (div_lt_iff₀ (show 0 < ε / 4 by positivity)).mp (by linarith [hN] :
          L * Real.sqrt (Fintype.card ι : ℝ) * (2 * R) / (ε / 4) < (N + 1 : ℝ))
        rw [show L * diam = L * Real.sqrt (Fintype.card ι : ℝ) * (2 * R) / (N + 1 : ℝ) by
          dsimp [diam]; ring]
        exact (div_lt_iff₀ (by positivity : 0 < (N + 1 : ℝ))).mpr (by linarith)
      calc |∑ g, ((∫ y in B g, f y * φσ (x - y)) - w g * φσ (x - μpt g))|
          ≤ ∑ g, |(∫ y in B g, f y * φσ (x - y)) - w g * φσ (x - μpt g)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g, (L * diam) * w g := Finset.sum_le_sum fun g _ ↦ by
            rw [show w g * φσ (x - μpt g) = ∫ y in B g, f y * φσ (x - μpt g) from
              (integral_mul_const _ _).symm, ← integral_sub hconv_intble.integrableOn
              (hf_intble.mul_const _).integrableOn]
            refine (le_of_eq_of_le (Real.norm_eq_abs _).symm
              (norm_integral_le_integral_norm _)).trans (setIntegral_le_const_mul (hB_meas g)
                (hconv_intble.sub (hf_intble.mul_const _)).norm hf_intble (L * diam)
                fun y hy ↦ ?_)
            rw [Real.norm_eq_abs, Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (hf_nn y)]
            have hlip := (hφσ_lip (x - y) (x - μpt g)).trans (mul_le_mul_of_nonneg_left
              (by simpa [sub_sub_sub_cancel_left, norm_sub_rev] using
                norm_sub_subCubeCorner_le hR_pos N g hy) hL_pos.le)
            exact (mul_le_mul_of_nonneg_left hlip (hf_nn y)).trans_eq (mul_comm _ _)
        _ = (L * diam) * mR := by rw [← Finset.mul_sum, hw_sum]
        _ < ε / 4 := (mul_le_mul_of_nonneg_left hmR_le_one (by positivity)).trans_lt
            (by simpa using hLdiam_lt)
    have hdisc : |(∫ y, f y * multivariateGaussianPDFReal y S₀ x) -
        ∑ g, (w g / mR) * φσ (x - μpt g)| < ε / 2 := by
      rw [hconv_split, show (∑ g, ∫ y in B g, f y * φσ (x - y)) + (∫ y in QRᶜ, f y * φσ (x - y)) -
          ∑ g, (w g / mR) * φσ (x - μpt g) =
          (∑ g, ((∫ y in B g, f y * φσ (x - y)) - w g * φσ (x - μpt g))) +
            (∑ g, (w g - w g / mR) * φσ (x - μpt g)) + ∫ y in QRᶜ, f y * φσ (x - y) by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring]
      refine (abs_add_le _ _).trans_lt ?_
      have htri := abs_add_le (∑ g, ((∫ y in B g, f y * φσ (x - y)) - w g * φσ (x - μpt g)))
        (∑ g, (w g - w g / mR) * φσ (x - μpt g))
      linarith
    linarith [hmoll x, abs_sub_le (f x) (∫ y, f y * multivariateGaussianPDFReal y S₀ x)
      (∑ g, (w g / mR) * φσ (x - μpt g))]

/-- Every continuous nonnegative probability density function on `EuclideanSpace ℝ ι` vanishing
along `Filter.cocompact` is the uniform limit of a sequence of positive-definite finite
multivariate Gaussian mixture densities. -/
theorem exists_seq_multivariateGaussianMixturePDFReal_tendstoUniformly
    {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x = 1) (hf_vanish : Tendsto f (cocompact (EuclideanSpace ℝ ι)) (𝓝 0)) :
    ∃ (K : ℕ → ℕ) (p : ∀ n, StdSimplex ℝ≥0 (Fin (K n + 1)))
      (m : ∀ n, Fin (K n + 1) → EuclideanSpace ℝ ι)
      (S : ∀ n, Fin (K n + 1) → Matrix ι ι ℝ),
      (∀ n k, (S n k).PosDef) ∧
        TendstoUniformly
          (fun n ↦ multivariateGaussianMixturePDFReal (p n) (m n) (S n)) f atTop := by
  choose K p m σ hσ happrox using fun n : ℕ ↦
    exists_multivariateGaussianMixturePDFReal_uniform_approx hf_cont hf_nn hf_int hf_vanish
      (show 0 < 1 / (n + 1 : ℝ) by positivity)
  refine ⟨K, p, m, fun n _ ↦ (σ n ^ 2) • (1 : Matrix ι ι ℝ),
    fun n _ ↦ Matrix.PosDef.one.smul (sq_pos_of_pos (hσ n)), Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine eventually_atTop.mpr ⟨N, fun n hn x ↦ (Real.dist_eq _ _ ▸ happrox n x).trans ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < (n + 1 : ℝ))]
  have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have h2 : (N : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
  nlinarith

/-- For a continuous probability density function `f : EuclideanSpace ℝ ι → ℝ`, uniform
approximability by a sequence of finite multivariate Gaussian mixture densities is equivalent to
`f` vanishing along `Filter.cocompact (EuclideanSpace ℝ ι)`. -/
theorem exists_seq_multivariateGaussianMixturePDFReal_tendstoUniformly_iff
    {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x = 1) :
    (∃ (K : ℕ → ℕ) (p : ∀ n, StdSimplex ℝ≥0 (Fin (K n)))
      (m : ∀ n, Fin (K n) → EuclideanSpace ℝ ι)
      (S : ∀ n, Fin (K n) → Matrix ι ι ℝ),
      TendstoUniformly
        (fun n ↦ multivariateGaussianMixturePDFReal (p n) (m n) (S n)) f atTop) ↔
      Tendsto f (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
  refine ⟨?_, fun hf_vanish ↦ ?_⟩
  · rintro ⟨K, p, m, S, hunif⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε))
    filter_upwards [Metric.tendsto_nhds.mp
      (tendsto_multivariateGaussianMixturePDFReal_cocompact (p N) (m N) (S N))
      (ε / 2) (half_pos hε)] with x hx
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hN N le_rfl x) hx).trans_eq (add_halves ε))
  · obtain ⟨K, p, m, S, _, hunif⟩ :=
      exists_seq_multivariateGaussianMixturePDFReal_tendstoUniformly hf_cont hf_nn hf_int
        hf_vanish
    exact ⟨fun n ↦ K n + 1, p, m, S, hunif⟩

end MultivariateApprox

/-! ### Non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin 1)` -/

private def unitTent (t : ℝ) : ℝ := max 0 (1 - |t|)

private theorem unitTent_nonneg (t : ℝ) : 0 ≤ unitTent t := le_max_left 0 _

private theorem unitTent_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : unitTent t = 0 :=
  max_eq_left (by linarith)

private theorem integrable_and_pos_integral_unitTent :
    Integrable unitTent volume ∧ 0 < ∫ t : ℝ, unitTent t := by
  have hcont : Continuous unitTent := continuous_const.max (continuous_const.sub continuous_abs)
  have hint : Integrable unitTent volume := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦
      unitTent_eq_zero_of_one_le_abs (not_lt.mp fun hlt ↦ ht (abs_le.mp hlt.le)))
  refine ⟨hint, ?_⟩
  let J : Set ℝ := Set.Icc (-1 / 2) (1 / 2)
  have hJ_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) J volume := by
    rw [integrableOn_const_iff]; right; simp [J, Real.volume_Icc]
  have hpos : (1 / 2 : ℝ) ≤ ∫ t in J, unitTent t := by
    calc (1 / 2 : ℝ) = volume.real J * (1 / 2) := by
            simp [J, Measure.real, Real.volume_Icc]; norm_num
      _ = ∫ _ in J, (1 / 2 : ℝ) := (setIntegral_const _).symm
      _ ≤ ∫ t in J, unitTent t := setIntegral_mono_on hJ_int hint.integrableOn measurableSet_Icc
          fun t ht ↦ le_max_of_le_right (by
            have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩; linarith)
  linarith [setIntegral_le_integral (s := J) hint (Filter.Eventually.of_forall unitTent_nonneg)]

/-- **Sharpness of the cocompact vanishing condition**: there exists an explicit continuous
nonnegative probability density function `f : EuclideanSpace ℝ (Fin 1) → ℝ` (`∫ x, f x = 1`) that
does not vanish along `Filter.cocompact (EuclideanSpace ℝ (Fin 1))` and consequently admits no
sequence of finite multivariate Gaussian mixture densities converging uniformly to `f`. -/
theorem exists_continuous_pdf_not_tendsto_cocompact :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      Continuous f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1 ∧
        ¬ Tendsto f (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 0) ∧
        ¬ ∃ (K : ℕ → ℕ) (p : ∀ n, StdSimplex ℝ≥0 (Fin (K n)))
          (m : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin 1))
          (S : ∀ n, Fin (K n) → Matrix (Fin 1) (Fin 1) ℝ),
          TendstoUniformly
            (fun n ↦ multivariateGaussianMixturePDFReal (p n) (m n) (S n)) f atTop := by
  obtain ⟨hT_int, hc_pos⟩ := integrable_and_pos_integral_unitTent
  let c : ℝ := ∫ t : ℝ, unitTent t
  have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  let τ : ℝ → ℝ := fun t ↦ c⁻¹ * unitTent t
  have hτ_cont : Continuous τ :=
    continuous_const.mul (continuous_const.max (continuous_const.sub continuous_abs))
  have hτ_nn : ∀ t, 0 ≤ τ t := fun t ↦ mul_nonneg hc_inv_pos.le (unitTent_nonneg t)
  have hτ_int : ∫ t : ℝ, τ t = 1 := by
    change ∫ t : ℝ, c⁻¹ * unitTent t = 1; rw [integral_const_mul, inv_mul_cancel₀ hc_pos.ne']
  let g : ℕ → ℝ → ℝ := fun n t ↦ τ ((t - 3 * (n : ℝ)) / ((1 / 2 : ℝ) ^ (n + 1)))
  have hg_above : ∀ (t₀ t : ℝ) (n : ℕ), t ≤ |t₀| + 1 → Nat.ceil |t₀| + 2 ≤ n → g n t = 0 :=
    fun t₀ t n ht_ub hn_ge ↦ by
      have hw_pos : 0 < ((1 / 2 : ℝ) ^ (n + 1)) := by positivity
      have hw_le : ((1 / 2 : ℝ) ^ (n + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hn_cast : (Nat.ceil |t₀| : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have habs : 1 ≤ |t - 3 * (n : ℝ)| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [Nat.le_ceil |t₀|])]
        linarith [Nat.le_ceil |t₀|]
      have hdiv : 1 ≤ |(t - 3 * (n : ℝ)) / ((1 / 2 : ℝ) ^ (n + 1))| := by
        rw [abs_div, abs_of_pos hw_pos, le_div_iff₀ hw_pos]; linarith
      change c⁻¹ * unitTent ((t - 3 * (n : ℝ)) / ((1 / 2 : ℝ) ^ (n + 1))) = 0
      rw [unitTent_eq_zero_of_one_le_abs hdiv, mul_zero]
  have hg_summable : ∀ t : ℝ, Summable (fun n ↦ g n t) := fun t ↦
    summable_of_ne_finset_zero (s := Finset.range (Nat.ceil |t| + 2)) fun n hn ↦
      hg_above t t n (by linarith [le_abs_self t]) (not_lt.mp (by simpa using hn))
  let G : ℝ → ℝ := fun t ↦ ∑' n : ℕ, g n t
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    have heq : G =ᶠ[𝓝 t₀] fun t ↦ ∑ n ∈ Finset.range (Nat.ceil |t₀| + 2), g n t := by
      filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
        with t ht
      exact tsum_eq_sum fun n hn ↦
        hg_above t₀ t n (by linarith [ht.2, le_abs_self t₀]) (not_lt.mp (by simpa using hn))
    exact (continuous_finset_sum_real _ fun n _ ↦ hτ_cont.comp
      ((continuous_id.sub continuous_const).div_const _)).continuousAt.congr_of_eventuallyEq heq
  have hG_nn : ∀ t, 0 ≤ G t := fun _ ↦ tsum_nonneg fun _ ↦ hτ_nn _
  have hg_intble : ∀ n, Integrable (g n) volume := fun n ↦
    ((hT_int.const_mul c⁻¹).comp_div (by positivity)).comp_sub_right (3 * (n : ℝ))
  have hg_int : ∀ n, ∫ t : ℝ, g n t = (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    dsimp [g]
    rw [integral_sub_right_eq_self (fun u ↦ τ (u / (1 / 2 : ℝ) ^ (n + 1))),
      Measure.integral_comp_div τ ((1 / 2 : ℝ) ^ (n + 1)),
      abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ (n + 1)), smul_eq_mul, hτ_int, mul_one]
  have hG_int : ∫ t : ℝ, G t = 1 := by
    have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp_injective
        Nat.succ_injective
    have hlint : ∫⁻ t : ℝ, ENNReal.ofReal (G t) = 1 := by
      rw [lintegral_congr fun t ↦ ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hτ_nn _) (hg_summable t),
        lintegral_tsum fun n ↦ (hg_intble n).aemeasurable.ennreal_ofReal]
      simp_rw [show ∀ n, ∫⁻ t : ℝ, ENNReal.ofReal (g n t) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))
        from fun n ↦ by rw [← ofReal_integral_eq_lintegral_ofReal (hg_intble n)
          (Filter.Eventually.of_forall fun _ ↦ hτ_nn _), hg_int n]]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom,
        geom_series_succ (1 / 2 : ℝ) (by norm_num),
        tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
      norm_num
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG_nn)
      hG_cont.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  let e₁ : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun t ↦ WithLp.toLp 2 fun _ ↦ t, right_inv := fun _ ↦ rfl
      left_inv := fun x ↦ PiLp.ext fun i ↦ by rw [Subsingleton.elim i 0]
      norm_map' := fun x ↦ by
        change ‖x.ofLp 0‖ = ‖x‖
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] }
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ G (e₁ x)
  have hf_cont : Continuous f := hG_cont.comp e₁.continuous
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ hG_nn (e₁ x)
  have hf_int : ∫ x, f x = 1 :=
    (e₁.measurePreserving.integral_comp e₁.toHomeomorph.measurableEmbedding G).trans hG_int
  have hf_not_vanish : ¬ Tendsto f (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := fun hvan ↦ by
    obtain ⟨K, hK_comp, hK_sub⟩ :=
      mem_cocompact.mp ((tendsto_order.mp hvan).2 (c⁻¹ / 2) (half_pos hc_inv_pos))
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
    let xₙ : EuclideanSpace ℝ (Fin 1) := e₁.symm (3 * (n : ℝ))
    have hxₙ_norm : R < ‖xₙ‖ := by
      rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity)]
      linarith [lt_of_le_of_lt (le_max_right R 0) hn, lt_of_le_of_lt (le_max_left R 0) hn]
    have hfxₙ_lt : f xₙ < c⁻¹ / 2 :=
      hK_sub fun hxK ↦ not_le.mpr hxₙ_norm (by simpa [Metric.mem_closedBall] using hR hxK)
    have hle : g n (3 * (n : ℝ)) ≤ G (3 * (n : ℝ)) :=
      (hg_summable (3 * (n : ℝ))).le_tsum n fun _ _ ↦ hτ_nn _
    have hg_val : g n (3 * (n : ℝ)) = c⁻¹ := by simp [g, τ, unitTent]
    have hx_eq : f xₙ = G (3 * (n : ℝ)) := by simp [f, xₙ]
    linarith
  exact ⟨f, hf_cont, hf_nn, hf_int, hf_not_vanish, fun hseq ↦ hf_not_vanish
    ((exists_seq_multivariateGaussianMixturePDFReal_tendstoUniformly_iff
      hf_cont hf_nn hf_int).mp hseq)⟩

end ProbabilityTheory
