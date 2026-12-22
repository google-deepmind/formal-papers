module

public import PaperLib.Probability.ExtremeValue.PickandsConstant
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.ExtremeValue.PickandsGridWindow
import PaperLib.Probability.ExtremeValue.PickandsShortInterval
import PaperLib.Probability.Gaussian.DyadicChaining
import PaperLib.Probability.Gaussian.Extreme.LocalPowerStationary
import PaperLib.Probability.Gaussian.Extreme.VariancePeakLocalization
import PaperLib.Probability.GaussianComparison.Slepian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Local Gaussian Comparison Bounds, Piterbarg Collar Tail, and Short-Interval Bounds

Develops Slepian-type pathwise supremum comparison on compact intervals, uniform non-stationary
short-interval and Piterbarg collar tail bounds, and upper/lower short-interval comparison bounds
with locally stationary power-law Gaussian processes under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.nullMeasurableSet_le_sSup_Icc`: null-measurability of
  compact-interval supremum exceedance events for a.s.-continuous Gaussian processes.
* `PaperLib.ProbabilityTheory.slepian_Icc_le_of_cov_le`: Slepian comparison inequality for
  compact-interval suprema of centered a.s.-continuous Gaussian processes.
* `PaperLib.ProbabilityTheory.nonstationary_gaussian_short_interval_upper`: uniform short-interval
  upper tail bound without stationarity.
* `PaperLib.ProbabilityTheory.piterbarg_collar_tail_bound`: Piterbarg's collar tail bound on
  `[M u^(-2/β), δ]` in terms of the Gamma--Laplace tail integral and `u^(2/α - 2/β) Q(u)`.
* `PaperLib.ProbabilityTheory.slepian_short_interval_stationary_upper`,
  `PaperLib.ProbabilityTheory.slepian_short_interval_stationary_lower`, and
  `PaperLib.ProbabilityTheory.slepian_adjacent_pair_upper`: uniform upper, lower, and adjacent-pair
  comparison bounds against Pickands window constants.

## References

* M. R. Leadbetter, G. Lindgren, and H. Rootzén, *Extremes and Related Properties of Random
  Sequences and Processes*, Springer Series in Statistics, Springer-Verlag, New York, 1983,
  ISBN 0-387-90731-9.
* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Translations of Mathematical Monographs, Vol. 148, Amer. Math. Soc., 1996, ISBN 0-8218-0423-5.
* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Real RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Null-measurability and Slepian comparison on compact intervals -/

section SlepianIcc

private lemma aemeasurable_sSup_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {a b : ℝ} (hZ_gp : IsGaussianProcess Z P)
    (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (Z · ω) (Set.Icc a b)) (hab : a ≤ b) :
    AEMeasurable (fun ω ↦ sSup ((Z · ω) '' Set.Icc a b)) P := by
  have hm (m : ℕ) : AEMeasurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (2 ^ m + 1) ↦ Z (dyadicGridPoint a b m j) ω)) P := by
    have hcomp := (Finset.measurable_sup' Finset.univ_nonempty
      (f := fun j (x : Fin (2 ^ m + 1) → ℝ) ↦ x j)
      fun j _ ↦ measurable_pi_apply j).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ hZ_gp.aemeasurable (dyadicGridPoint a b m j))
    simpa only [Function.comp_def, Finset.sup'_apply] using hcomp
  exact (AEMeasurable.iSup hm).congr
    (hZ_cont.mono fun ω hω ↦ (sSup_image_Icc_eq_iSup_dyadicGridPoint hab hω).symm)

/-- Null-measurability of `{ω | r ≤ sSup ((Z · ω) '' Set.Icc a b)}` for an a.s.-continuous
Gaussian process `Z` on `[a, b]`. -/
theorem nullMeasurableSet_le_sSup_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {a b : ℝ} (hZ_gp : IsGaussianProcess Z P)
    (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (Z · ω) (Set.Icc a b)) (hab : a ≤ b) (r : ℝ) :
    NullMeasurableSet {ω | r ≤ sSup ((Z · ω) '' Set.Icc a b)} P :=
  (aemeasurable_sSup_Icc hZ_gp hZ_cont hab).nullMeasurableSet_preimage measurableSet_Ici

private lemma posSemidef_covMatrix_local {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] {W : ι → Ω → ℝ} (hW : IsGaussianProcess W P) :
    (Matrix.of fun i j ↦ cov[W i, W j; P]).PosSemidef := by
  have := Fintype.ofFinite ι
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let S : Matrix ι ι ℝ := Matrix.of fun i j ↦ cov[W i, W j; P]
  have hherm : S.IsHermitian := by
    ext i j; simp [S, Matrix.conjTranspose_apply, covariance_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun c ↦ ?_
  have hmem (i : ι) : MemLp (fun ω ↦ W i ω) 2 P := (hW.hasGaussianLaw_eval i).memLp_two
  have hsum_mem : MemLp (fun ω ↦ ∑ i : ι, c i * W i ω) 2 P := by
    simpa only [Finset.sum_apply] using
      memLp_finsetSum Finset.univ fun i _ ↦ (hmem i).const_mul (c i)
  have hdot : star c ⬝ᵥ (S *ᵥ c) = Var[fun ω ↦ ∑ i : ι, c i * W i ω; P] := by
    rw [(covariance_self hsum_mem.aemeasurable).symm,
      covariance_fun_sum_left (fun i ↦ (hmem i).const_mul (c i)) hsum_mem]
    change ∑ i : ι, c i * (∑ j : ι, S i j * c j) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_fun_sum_right (fun j ↦ (hmem j).const_mul (c j)) ((hmem i).const_mul (c i)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    change c i * (cov[W i, W j; P] * c j) = _
    ring
  rw [hdot]
  exact variance_nonneg _ P

private lemma hasGaussianLaw_eval_fintype {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] {W : ι → Ω → ℝ} (hW : IsGaussianProcess W P) :
    HasGaussianLaw (fun ω i ↦ W i ω) P := by
  have := Fintype.ofFinite ι
  let e : (↥(Finset.univ : Finset ι) → ℝ) ≃L[ℝ] (ι → ℝ) :=
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
      invFun := fun f i ↦ f i.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦
        continuous_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset ι))
      continuous_invFun := continuous_pi fun i ↦ continuous_apply i.val }
  exact (hW.hasGaussianLaw Finset.univ).map_equiv_fun e

private lemma map_toLp_eq_multivariateGaussian_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {W : ι → Ω → ℝ}
    (hW : IsGaussianProcess W P) (hmean : ∀ i, ∫ ω, W i ω ∂P = 0) :
    HasGaussianLaw (fun ω ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
      (fun i ↦ W i ω)) P ∧
      P.map (fun ω ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
        (fun i ↦ W i ω)) =
        multivariateGaussian 0 (Matrix.of fun i j ↦ cov[W i, W j; P]) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  let S : Matrix ι ι ℝ := Matrix.of fun i j ↦ cov[W i, W j; P]
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hW_law : HasGaussianLaw (fun ω i ↦ W i ω) P := hasGaussianLaw_eval_fintype hW
  have hΦ : HasGaussianLaw (fun ω ↦ e (fun i ↦ W i ω)) P := hW_law.map_equiv e
  have : IsGaussian (P.map (fun ω ↦ e (fun i ↦ W i ω))) := hΦ.isGaussian_map
  have hS : S.PosSemidef := posSemidef_covMatrix_local hW
  refine ⟨hΦ, ?_⟩
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian']
    ext i
    have hi : (∫ x : EuclideanSpace ℝ ι, x ∂(P.map (fun ω ↦ e (fun i ↦ W i ω)))) i =
        ∫ x : EuclideanSpace ℝ ι, x i ∂(P.map (fun ω ↦ e (fun i ↦ W i ω))) := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm
        (IsGaussian.integrable_id (μ := P.map (fun ω ↦ e (fun i ↦ W i ω))))).symm
    change (∫ x : EuclideanSpace ℝ ι, x ∂(P.map (fun ω ↦ e (fun i ↦ W i ω)))) i = 0
    rw [hi, integral_map hΦ.aemeasurable (by fun_prop)]
    simpa [e] using hmean i
  · ext u w
    rw [covarianceBilin_multivariateGaussian hS,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) hΦ.aemeasurable]
    have hu : (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫) ∘ (fun ω ↦ e (fun i ↦ W i ω)) =
        fun ω ↦ ∑ i : ι, u i * W i ω := by
      ext ω; simp [PiLp.inner_apply, e, mul_comm]
    have hw : (fun x : EuclideanSpace ℝ ι ↦ ⟪w, x⟫) ∘ (fun ω ↦ e (fun i ↦ W i ω)) =
        fun ω ↦ ∑ j : ι, w j * W j ω := by
      ext ω; simp [PiLp.inner_apply, e, mul_comm]
    have hmem (i : ι) : MemLp (W i) 2 P := (hW.hasGaussianLaw_eval i).memLp_two
    have hsum_u : MemLp (fun ω ↦ ∑ i : ι, u i * W i ω) 2 P := by
      simpa only [Finset.sum_apply] using
        memLp_finsetSum Finset.univ fun i _ ↦ (hmem i).const_mul (u i)
    have hsum_w : MemLp (fun ω ↦ ∑ j : ι, w j * W j ω) 2 P := by
      simpa only [Finset.sum_apply] using
        memLp_finsetSum Finset.univ fun j _ ↦ (hmem j).const_mul (w j)
    rw [hu, hw, covariance_fun_sum_left (fun i ↦ (hmem i).const_mul (u i)) hsum_w]
    change ∑ i : ι, cov[fun ω ↦ u i * W i ω, fun ω ↦ ∑ j : ι, w j * W j ω; P] =
      u.ofLp ⬝ᵥ (S *ᵥ w.ofLp)
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_fun_sum_right (fun j ↦ (hmem j).const_mul (w j)) ((hmem i).const_mul (u i)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    change u.ofLp i * (w.ofLp j * cov[W i, W j; P]) = u.ofLp i * (S i j * w.ofLp j)
    simp only [S, Matrix.of_apply]
    ring

private lemma slepian_finite_real_le {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} [Finite ι]
    {U : ι → Ω₁ → ℝ} {V : ι → Ω₂ → ℝ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i, ∫ ω, V i ω ∂Q = 0)
    (hvar : ∀ i, cov[U i, U i; P] = cov[V i, V i; Q])
    (hcov : ∀ i j, cov[U i, U j; P] ≤ cov[V i, V j; Q]) (c : ℝ) :
    P.real {ω | ∀ i, U i ω ≤ c} ≤ Q.real {ω | ∀ i, V i ω ≤ c} := by
  classical
  have := Fintype.ofFinite ι
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  let ΦU : Ω₁ → EuclideanSpace ℝ ι := fun ω ↦ e (fun i ↦ U i ω)
  let ΦV : Ω₂ → EuclideanSpace ℝ ι := fun ω ↦ e (fun i ↦ V i ω)
  let S₁ : Matrix ι ι ℝ := Matrix.of fun i j ↦ cov[U i, U j; P]
  let S₂ : Matrix ι ι ℝ := Matrix.of fun i j ↦ cov[V i, V j; Q]
  obtain ⟨hΦU, hmapU⟩ := map_toLp_eq_multivariateGaussian_zero hU hU_mean
  obtain ⟨hΦV, hmapV⟩ := map_toLp_eq_multivariateGaussian_zero hV hV_mean
  have hA_meas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ c} := by
    have heq : {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ c} =
        ⋂ i : ι, {x : EuclideanSpace ℝ ι | x i ≤ c} := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpreU : {ω | ∀ i, U i ω ≤ c} = ΦU ⁻¹' {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ c} := by
    ext ω; simp [ΦU, e]
  have hpreV : {ω | ∀ i, V i ω ≤ c} = ΦV ⁻¹' {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ c} := by
    ext ω; simp [ΦV, e]
  have hle := multivariateGaussian_real_le_of_entrywise_le (m := (0 : EuclideanSpace ℝ ι))
    (posSemidef_covMatrix_local hU) (posSemidef_covMatrix_local hV) hvar hcov (fun _ ↦ c)
  change (P {ω | ∀ i, U i ω ≤ c}).toReal ≤ (Q {ω | ∀ i, V i ω ≤ c}).toReal
  rw [hpreU, hpreV, ← Measure.map_apply_of_aemeasurable hΦU.aemeasurable hA_meas,
    ← Measure.map_apply_of_aemeasurable hΦV.aemeasurable hA_meas]
  change (P.map ΦU).real {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ c} ≤
    (Q.map ΦV).real {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ c}
  rwa [show P.map ΦU = multivariateGaussian 0 S₁ from hmapU,
    show Q.map ΦV = multivariateGaussian 0 S₂ from hmapV]

private lemma sSup_Icc_lt_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (Z · ω) (Set.Icc a b)) (r : ℝ) :
    {ω | sSup ((Z · ω) '' Set.Icc a b) < r} =ᵐ[P]
      ⋃ k : ℕ, ⋂ m : ℕ, {ω | ∀ j : Fin (2 ^ m + 1),
        Z (dyadicGridPoint a b m j) ω ≤ r - ((k : ℝ) + 1)⁻¹} := by
  filter_upwards [hZ_cont] with ω hω
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
  have hsup := sSup_image_Icc_eq_iSup_dyadicGridPoint hab hω
  have hbdd : BddAbove (range fun m : ℕ ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (2 ^ m + 1) ↦ Z (dyadicGridPoint a b m j) ω)) := by
    refine ⟨sSup ((Z · ω) '' Set.Icc a b), ?_⟩
    rintro _ ⟨m, rfl⟩
    exact Finset.sup'_le _ _ fun j _ ↦
      le_csSup (isCompact_Icc.image_of_continuousOn hω).bddAbove
        ⟨dyadicGridPoint a b m j, dyadicGridPoint_mem_Icc hab m j, rfl⟩
  constructor
  · intro hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    refine ⟨k, fun m j ↦ ?_⟩
    have h1 : Z (dyadicGridPoint a b m j) ω ≤ sSup ((Z · ω) '' Set.Icc a b) :=
      le_csSup (isCompact_Icc.image_of_continuousOn hω).bddAbove
        ⟨dyadicGridPoint a b m j, dyadicGridPoint_mem_Icc hab m j, rfl⟩
    rw [one_div] at hk
    linarith
  · rintro ⟨k, hk⟩
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hsup_le : sSup ((Z · ω) '' Set.Icc a b) ≤ r - ((k : ℝ) + 1)⁻¹ := by
      rw [hsup]
      exact ciSup_le fun m ↦ Finset.sup'_le _ _ fun j _ ↦ hk m j
    linarith

/-- **Slepian's inequality for compact-interval suprema**: if `U` and `V` are centered
a.s.-continuous Gaussian processes on `[a, b]` with equal marginal variances
`cov[U t, U t; P] = cov[V t, V t; Q]` and covariance domination
`cov[U s, U t; P] ≤ cov[V s, V t; Q]`,
then `Q.real {ω | r ≤ sup_{[a, b]} V} ≤ P.real {ω | r ≤ sup_{[a, b]} U}`. -/
theorem slepian_Icc_le_of_cov_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : ℝ → Ω₁ → ℝ} {V : ℝ → Ω₂ → ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hU_gp : IsGaussianProcess U P) (hV_gp : IsGaussianProcess V Q)
    (hU_cont : ∀ᵐ ω ∂P, ContinuousOn (U · ω) (Set.Icc a b))
    (hV_cont : ∀ᵐ ω ∂Q, ContinuousOn (V · ω) (Set.Icc a b))
    (hU_mean : ∀ t ∈ Set.Icc a b, ∫ ω, U t ω ∂P = 0)
    (hV_mean : ∀ t ∈ Set.Icc a b, ∫ ω, V t ω ∂Q = 0)
    (hvar : ∀ t ∈ Set.Icc a b, cov[U t, U t; P] = cov[V t, V t; Q])
    (hcov : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, cov[U s, U t; P] ≤ cov[V s, V t; Q])
    (r : ℝ) :
    Q.real {ω | r ≤ sSup ((V · ω) '' Set.Icc a b)} ≤
      P.real {ω | r ≤ sSup ((U · ω) '' Set.Icc a b)} := by
  have : IsProbabilityMeasure P := hU_gp.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV_gp.isProbabilityMeasure
  let AU (k m : ℕ) : Set Ω₁ :=
    {ω | ∀ j : Fin (2 ^ m + 1), U (dyadicGridPoint a b m j) ω ≤ r - ((k : ℝ) + 1)⁻¹}
  let AV (k m : ℕ) : Set Ω₂ :=
    {ω | ∀ j : Fin (2 ^ m + 1), V (dyadicGridPoint a b m j) ω ≤ r - ((k : ℝ) + 1)⁻¹}
  have hAU_meas (k m : ℕ) : NullMeasurableSet (AU k m) P := by
    have heq : AU k m = ⋂ j : Fin (2 ^ m + 1),
        {ω | U (dyadicGridPoint a b m j) ω ≤ r - ((k : ℝ) + 1)⁻¹} := by ext ω; simp [AU]
    rw [heq]
    exact NullMeasurableSet.iInter fun j ↦
      (hU_gp.aemeasurable _).nullMeasurableSet_preimage measurableSet_Iic
  have hAV_meas (k m : ℕ) : NullMeasurableSet (AV k m) Q := by
    have heq : AV k m = ⋂ j : Fin (2 ^ m + 1),
        {ω | V (dyadicGridPoint a b m j) ω ≤ r - ((k : ℝ) + 1)⁻¹} := by ext ω; simp [AV]
    rw [heq]
    exact NullMeasurableSet.iInter fun j ↦
      (hV_gp.aemeasurable _).nullMeasurableSet_preimage measurableSet_Iic
  have hAU_anti (k : ℕ) : Antitone (AU k) := fun m n hmn ω hω j ↦ by
    have hsup := dyadicGridPoint_mono_sup (a := a) (b := b) (U · ω) hmn
    exact (Finset.le_sup' (fun i ↦ U (dyadicGridPoint a b m i) ω) (Finset.mem_univ j)).trans
      (hsup.trans (Finset.sup'_le _ _ fun i _ ↦ hω i))
  have hAV_anti (k : ℕ) : Antitone (AV k) := fun m n hmn ω hω j ↦ by
    have hsup := dyadicGridPoint_mono_sup (a := a) (b := b) (V · ω) hmn
    exact (Finset.le_sup' (fun i ↦ V (dyadicGridPoint a b m i) ω) (Finset.mem_univ j)).trans
      (hsup.trans (Finset.sup'_le _ _ fun i _ ↦ hω i))
  have hkm_le (k m : ℕ) : P (AU k m) ≤ Q (AV k m) := by
    have hreal : P.real (AU k m) ≤ Q.real (AV k m) :=
      slepian_finite_real_le
        (hU_gp.comp_right (dyadicGridPoint a b m))
        (hV_gp.comp_right (dyadicGridPoint a b m))
        (fun j ↦ hU_mean _ (dyadicGridPoint_mem_Icc hab m j))
        (fun j ↦ hV_mean _ (dyadicGridPoint_mem_Icc hab m j))
        (fun j ↦ hvar _ (dyadicGridPoint_mem_Icc hab m j))
        (fun i j ↦ hcov _ (dyadicGridPoint_mem_Icc hab m i) _ (dyadicGridPoint_mem_Icc hab m j))
        (r - ((k : ℝ) + 1)⁻¹)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (AU k m)),
      ← ENNReal.ofReal_toReal (measure_ne_top Q (AV k m))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hk_le (k : ℕ) : P (⋂ m : ℕ, AU k m) ≤ Q (⋂ m : ℕ, AV k m) := by
    have hlimP := tendsto_measure_iInter_atTop (hAU_meas k) (hAU_anti k) ⟨0, measure_ne_top P _⟩
    have hlimQ := tendsto_measure_iInter_atTop (hAV_meas k) (hAV_anti k) ⟨0, measure_ne_top Q _⟩
    exact le_of_tendsto_of_tendsto hlimP hlimQ (.of_forall (hkm_le k))
  have hBU_mono : Monotone (fun k : ℕ ↦ ⋂ m : ℕ, AU k m) := fun k₁ k₂ hk ω hω ↦ by
    simp only [mem_iInter, AU, mem_ofPred_eq] at hω ⊢
    intro m j
    have hinv : ((k₂ : ℝ) + 1)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith [hω m j]
  have hBV_mono : Monotone (fun k : ℕ ↦ ⋂ m : ℕ, AV k m) := fun k₁ k₂ hk ω hω ↦ by
    simp only [mem_iInter, AV, mem_ofPred_eq] at hω ⊢
    intro m j
    have hinv : ((k₂ : ℝ) + 1)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith [hω m j]
  have hlt_le :
      P {ω | sSup ((U · ω) '' Set.Icc a b) < r} ≤
        Q {ω | sSup ((V · ω) '' Set.Icc a b) < r} := by
    rw [measure_congr (sSup_Icc_lt_ae_eq hab hU_cont r),
      measure_congr (sSup_Icc_lt_ae_eq hab hV_cont r)]
    exact le_of_tendsto_of_tendsto
      (tendsto_measure_iUnion_atTop hBU_mono)
      (tendsto_measure_iUnion_atTop hBV_mono) (.of_forall hk_le)
  have hlt_real :
      P.real {ω | sSup ((U · ω) '' Set.Icc a b) < r} ≤
        Q.real {ω | sSup ((V · ω) '' Set.Icc a b) < r} :=
    ENNReal.toReal_mono (measure_ne_top Q _) hlt_le
  have hU_compl :
      {ω | r ≤ sSup ((U · ω) '' Set.Icc a b)} = {ω | sSup ((U · ω) '' Set.Icc a b) < r}ᶜ := by
    ext ω; simp [not_lt]
  have hV_compl :
      {ω | r ≤ sSup ((V · ω) '' Set.Icc a b)} = {ω | sSup ((V · ω) '' Set.Icc a b) < r}ᶜ := by
    ext ω; simp [not_lt]
  have hU_nm : NullMeasurableSet {ω | sSup ((U · ω) '' Set.Icc a b) < r} P := by
    simpa [hU_compl] using (nullMeasurableSet_le_sSup_Icc hU_gp hU_cont hab r).compl
  have hV_nm : NullMeasurableSet {ω | sSup ((V · ω) '' Set.Icc a b) < r} Q := by
    simpa [hV_compl] using (nullMeasurableSet_le_sSup_Icc hV_gp hV_cont hab r).compl
  rw [hU_compl, hV_compl, measureReal_compl₀ hU_nm, measureReal_compl₀ hV_nm,
    probReal_univ, probReal_univ]
  linarith

end SlepianIcc

/-! ### Non-stationary short-interval and Piterbarg collar tail bounds -/

section NonstationaryShortAndCollar

/-- Uniform non-stationary short-interval upper tail bound on `[c, d]` under `L²` Hölder
increments `1 - cov[Y s, Y t; P] ≤ 2 |s - t|^α`. -/
theorem nonstationary_gaussian_short_interval_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {c d α : ℝ} (hY_gp : IsGaussianProcess Y P)
    (hY_mean : ∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ∂P = 0)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d))
    (hY_unit : ∀ t ∈ Set.Icc c d, Var[Y t; P] = 1) (hα0 : 0 < α)
    (hY_ub : ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d, 1 - cov[Y s, Y t; P] ≤ 2 * |s - t| ^ α) :
    ∃ h > 0, ∃ K > 0, ∀ (a' b' v : ℝ),
      a' ∈ Set.Icc c d → b' ∈ Set.Icc c d → a' < b' → 1 ≤ v →
      b' - a' ≤ h * v ^ (-(2 / α)) →
      P.real {ω | v ≤ sSup ((Y · ω) '' Set.Icc a' b')} ≤ K * gaussianQ v := by
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  refine ⟨(1 / 8 : ℝ) ^ (1 / α), Real.rpow_pos_of_pos (by norm_num) _,
    gaussianRectSupConst α 1, gaussianRectSupConst_pos hα0 zero_le_one, ?_⟩
  intro a' b' v ha' hb' hab' hv1 hlen
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv1
  have ha'b' : Set.Icc a' b' ⊆ Set.Icc c d := Icc_subset_Icc ha'.1 hb'.2
  let W : ℝ × ℝ → Ω → ℝ := fun p ω ↦ Y p.1 ω
  have hW_gp : IsGaussianProcess W P := hY_gp.comp_right Prod.fst
  have hW_mean : ∀ p ∈ Icc a' b' ×ˢ Icc a' b', ∫ ω, W p ω ∂P = 0 :=
    fun p hp ↦ hY_mean p.1 (ha'b' hp.1)
  have hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun p ↦ W p ω) (Icc a' b' ×ˢ Icc a' b') :=
    hY_cont.mono fun _ hω ↦
      (hω.mono ha'b').comp continuous_fst.continuousOn (fun _ hp ↦ (mem_prod.mp hp).1)
  have hY_sq1 : ∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ^ 2 ∂P = 1 := fun t ht ↦ by
    have hmem := (hY_gp.hasGaussianLaw_eval t).memLp_two
    have hvar := variance_eq_sub hmem
    rw [hY_unit t ht, hY_mean t ht, zero_pow two_ne_zero, sub_zero] at hvar
    exact hvar.symm
  have hW_unit : ∀ p ∈ Icc a' b' ×ˢ Icc a' b', ∫ ω, W p ω ^ 2 ∂P = 1 :=
    fun p hp ↦ hY_sq1 p.1 (ha'b' hp.1)
  have hW_var : ∀ p ∈ Icc a' b' ×ˢ Icc a' b', ∀ q ∈ Icc a' b' ×ˢ Icc a' b',
      ∫ ω, (W p ω - W q ω) ^ 2 ∂P ≤ 4 * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := by
    intro p hp q hq
    have hmp := (hY_gp.hasGaussianLaw_eval p.1).memLp_two
    have hmq := (hY_gp.hasGaussianLaw_eval q.1).memLp_two
    have hi1 := hmp.integrable_sq
    have hi2 : Integrable (fun ω ↦ 2 * (Y p.1 ω * Y q.1 ω)) P :=
      (hmp.integrable_mul hmq).const_mul 2
    have hmul : ∫ ω, Y p.1 ω * Y q.1 ω ∂P = cov[Y p.1, Y q.1; P] := by
      rw [covariance_eq_sub hmp hmq, hY_mean p.1 (ha'b' hp.1), hY_mean q.1 (ha'b' hq.1),
        mul_zero, sub_zero]; rfl
    have hsub_sq : ∫ ω, (Y p.1 ω - Y q.1 ω) ^ 2 ∂P = 2 * (1 - cov[Y p.1, Y q.1; P]) := by
      rw [show (fun ω ↦ (Y p.1 ω - Y q.1 ω) ^ 2) =
          fun ω ↦ (Y p.1 ω ^ 2 - 2 * (Y p.1 ω * Y q.1 ω)) + Y q.1 ω ^ 2 by ext _; ring,
        integral_add (f := fun ω ↦ Y p.1 ω ^ 2 - 2 * (Y p.1 ω * Y q.1 ω))
          (hi1.sub hi2) hmq.integrable_sq,
        integral_sub (f := fun ω ↦ Y p.1 ω ^ 2) (g := fun ω ↦ 2 * (Y p.1 ω * Y q.1 ω)) hi1 hi2,
        integral_const_mul, hY_sq1 p.1 (ha'b' hp.1), hY_sq1 q.1 (ha'b' hq.1), hmul]; ring
    have hub := hY_ub p.1 (ha'b' hp.1) q.1 (ha'b' hq.1)
    have hnn : 0 ≤ |p.2 - q.2| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    change ∫ ω, (Y p.1 ω - Y q.1 ω) ^ 2 ∂P ≤ _
    linarith
  have hpow_h : ((1 / 8 : ℝ) ^ (1 / α)) ^ α = 1 / 8 := by
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hv_pow : (v ^ (-(2 / α))) ^ α = (1 / v) ^ 2 := by
    rw [← Real.rpow_mul hv_pos.le, show -(2 / α) * α = (-2 : ℝ) by field_simp [hα0.ne'],
      Real.rpow_neg hv_pos.le, Real.rpow_two, one_div, inv_pow]
  have hsmall : 4 * ((b' - a') ^ α + (b' - a') ^ α) ≤ (1 / v) ^ 2 := by
    have h1 : (b' - a') ^ α ≤ ((1 / 8 : ℝ) ^ (1 / α) * v ^ (-(2 / α))) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr hab'.le) hlen hα0.le
    rw [Real.mul_rpow (Real.rpow_pos_of_pos (by norm_num) _).le
      (Real.rpow_nonneg hv_pos.le _), hpow_h, hv_pow] at h1
    linarith
  have htail := gaussian_rect_sup_tail_le_mul_gaussianQ hW_gp hab' hab' (by norm_num : (0 : ℝ) < 4)
    hα0 hW_mean hW_cont hW_unit hW_var (by positivity : (0 : ℝ) ≤ 1 / v)
    ((div_le_one hv_pos).mpr hv1) hsmall hv_pos (by rw [mul_one_div_cancel hv_pos.ne'])
  have himg : ∀ ω, (fun p ↦ W p ω) '' (Icc a' b' ×ˢ Icc a' b') = (Y · ω) '' Icc a' b' := by
    intro ω; ext y; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, hp.1, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨(s, a'), ⟨hs, left_mem_Icc.mpr hab'.le⟩, rfl⟩
  simpa only [himg] using htail

private lemma Icc_split_grid {d₀ Δ : ℝ} {N : ℕ} (hΔ : 0 < Δ) (hN : 0 < N) :
    ∀ t ∈ Set.Icc d₀ (d₀ + Δ), ∃ i : Fin N,
      t ∈ Set.Icc (d₀ + (i : ℝ) * (Δ / N)) (d₀ + ((i : ℝ) + 1) * (Δ / N)) := by
  intro t ⟨ht1, ht2⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
    · have : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      nlinarith [show ((N : ℝ) - 1) * (Δ / N) = (((N : ℝ) - 1) / N) * Δ by ring]
    · rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
        show ((N : ℝ) - 1 + 1) * (Δ / N) = Δ by field_simp [hN_pos.ne']; ring]
  · set q : ℝ := (t - d₀) * (N : ℝ) / Δ
    have hq_nn : 0 ≤ q := by
      have : 0 ≤ t - d₀ := sub_nonneg.mpr ht1
      positivity
    have hq_lt : q < (N : ℝ) := by simp only [q]; rw [div_lt_iff₀ hΔ]; nlinarith
    set k : ℕ := Nat.floor q
    have hk_lt : k < N := by exact_mod_cast (Nat.floor_le hq_nn).trans_lt hq_lt
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have h2 : (k : ℝ) * Δ ≤ (t - d₀) * (N : ℝ) := (le_div_iff₀ hΔ).mp (Nat.floor_le hq_nn)
      linarith [show (k : ℝ) * (Δ / N) ≤ t - d₀ by
        rwa [show (k : ℝ) * (Δ / N) = ((k : ℝ) * Δ) / N by ring, div_le_iff₀ hN_pos]]
    · have h2 : (t - d₀) * (N : ℝ) ≤ ((k : ℝ) + 1) * Δ :=
        ((div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one q)).le
      linarith [show t - d₀ ≤ ((k : ℝ) + 1) * (Δ / N) by
        rwa [show ((k : ℝ) + 1) * (Δ / N) = (((k : ℝ) + 1) * Δ) / N by ring, le_div_iff₀ hN_pos]]

/-- **Piterbarg's collar tail bound**: under `1 - σ(t) ≥ B_lo t^β` on `[0, 2δ]` with `α < β`,
the supremum exceedance probability of `X(t) = σ(t) Y(t)` over the collar `[M u^(-2/β), δ]` is
bounded by `C (∫_{M/2}^∞ exp(-B_lo x^β) dx) u^(2/α - 2/β) Q(u)` for large `u`. -/
theorem piterbarg_collar_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℝ → Ω → ℝ} {σ : ℝ → ℝ} {δ α β B_lo : ℝ}
    (hδ : 0 < δ) (hα0 : 0 < α) (hαβ : α < β) (hB_lo : 0 < B_lo)
    (hY_gp : IsGaussianProcess Y P)
    (hY_mean : ∀ t ∈ Set.Icc 0 (2 * δ), ∫ ω, Y t ω ∂P = 0)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc 0 (2 * δ)))
    (hY_unit : ∀ t ∈ Set.Icc 0 (2 * δ), Var[Y t; P] = 1)
    (hY_ub : ∀ s ∈ Set.Icc 0 (2 * δ), ∀ t ∈ Set.Icc 0 (2 * δ),
      1 - cov[Y s, Y t; P] ≤ 2 * |s - t| ^ α)
    (hσ_lo : ∀ t ∈ Set.Icc 0 (2 * δ), 1 / 2 ≤ σ t)
    (hσ_decay : ∀ t ∈ Set.Icc 0 (2 * δ), B_lo * t ^ β ≤ 1 - σ t)
    (hX_eq : ∀ t ∈ Set.Icc 0 (2 * δ), ∀ ω, X t ω = σ t * Y t ω) :
    ∃ C > 0, ∀ M > 0, ∀ᶠ u : ℝ in atTop,
      P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc (M * u ^ (-(2 / β))) δ)} ≤
        C * (∫ x in Set.Ioi (M / 2), Real.exp (-B_lo * x ^ β)) *
          u ^ (2 / α - 2 / β) * gaussianQ u := by
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  have hβ0 : 0 < β := hα0.trans hαβ
  obtain ⟨h, hh_pos, K_short, hK_pos, hshort⟩ :=
    nonstationary_gaussian_short_interval_upper hY_gp hY_mean hY_cont hY_unit hα0 hY_ub
  let N₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (2 / α) / h)
  have hN₀_pos : 0 < N₀ := Nat.ceil_pos.mpr (by positivity)
  have hN₀_real_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_pos
  have hN₀_ge : (2 : ℝ) ^ (2 / α) / h ≤ (N₀ : ℝ) := Nat.le_ceil _
  have h2_div_N₀ : (2 : ℝ) ^ (2 / α) / (N₀ : ℝ) ≤ h :=
    (div_le_iff₀ hN₀_real_pos).mpr (by linarith [(div_le_iff₀ hh_pos).mp hN₀_ge])
  let C : ℝ := 2 * (N₀ : ℝ) * K_short
  refine ⟨C, by positivity, fun M hM ↦ ?_⟩
  have hlim_d0 : Tendsto (fun u : ℝ ↦ M * u ^ (-(2 / β))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (div_pos two_pos hβ0)).const_mul M
  have hlim_Δ : Tendsto (fun u : ℝ ↦ u ^ (-(2 / α))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (div_pos two_pos hα0)
  have hgap_pos : 0 < 2 / α - 2 / β := sub_pos.mpr (div_lt_div_of_pos_left two_pos hα0 hαβ)
  have hlim_step : Tendsto (fun u : ℝ ↦ u ^ (2 / β - 2 / α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hgap_pos).congr fun u ↦ by rw [neg_sub]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hlim_d0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2)),
    hlim_Δ.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2)),
    hlim_step.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < M / 2))] with
      u hu1 hd0_lt hΔ_lt hstep_lt
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  let d₀ : ℝ := M * u ^ (-(2 / β))
  let Δ : ℝ := u ^ (-(2 / α))
  let h_step : ℝ := u ^ (2 / β - 2 / α)
  have hd0_pos : 0 < d₀ := mul_pos hM (Real.rpow_pos_of_pos hu_pos _)
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hu_pos _
  have hstep_pos : 0 < h_step := Real.rpow_pos_of_pos hu_pos _
  have hd0_lt_δ : d₀ < δ := by linarith
  let K_cov : ℕ := Nat.ceil (δ * u ^ (2 / α))
  have hK_cov_pos : 0 < K_cov := Nat.ceil_pos.mpr (mul_pos hδ (Real.rpow_pos_of_pos hu_pos _))
  let d : ℕ → ℝ := fun k ↦ d₀ + (k : ℝ) * Δ
  let σ_k : ℕ → ℝ := fun k ↦ 1 - B_lo * d k ^ β
  let v_k : ℕ → ℝ := fun k ↦ u / σ_k k
  have hΔ_inv : u ^ (2 / α) * Δ = 1 := by
    dsimp [Δ]; rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero]
  have hd_mem : ∀ k < K_cov, d k ∈ Set.Icc 0 (2 * δ) ∧ d k + Δ ∈ Set.Icc 0 (2 * δ) := by
    intro k hk
    have hk1_lt : (k : ℝ) + 1 ≤ (K_cov : ℝ) := by exact_mod_cast hk
    have hceil_lt : (K_cov : ℝ) < δ * u ^ (2 / α) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hδ.le (Real.rpow_nonneg hu_pos.le _))
    have hkd_lt : ((k : ℝ) + 1) * Δ < δ + Δ := by
      have h1 : ((k : ℝ) + 1) * Δ < (δ * u ^ (2 / α) + 1) * Δ :=
        mul_lt_mul_of_pos_right (hk1_lt.trans_lt hceil_lt) hΔ_pos
      have h2 : (δ * u ^ (2 / α) + 1) * Δ = δ + Δ := by
        rw [add_mul, mul_assoc, hΔ_inv, mul_one, one_mul]
      linarith
    have hdk_nn : 0 ≤ d k := add_nonneg hd0_pos.le (mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le)
    exact ⟨⟨hdk_nn, by dsimp [d]; linarith⟩, ⟨by linarith, by dsimp [d]; linarith⟩⟩
  have hσk_bounds : ∀ k < K_cov, 1 / 2 ≤ σ_k k ∧ σ_k k ≤ 1 ∧ u ≤ v_k k ∧ v_k k ≤ 2 * u := by
    intro k hk
    have hdk := (hd_mem k hk).1
    have h1 : σ (d k) ≤ σ_k k := by linarith [hσ_decay (d k) hdk]
    have h2 : 1 / 2 ≤ σ_k k := (hσ_lo (d k) hdk).trans h1
    have h3 : σ_k k ≤ 1 := by
      dsimp [σ_k]; linarith [mul_nonneg hB_lo.le (Real.rpow_nonneg hdk.1 β)]
    have hσk_pos : 0 < σ_k k := by linarith
    refine ⟨h2, h3, (le_div_iff₀ hσk_pos).mpr (by nlinarith),
      (div_le_iff₀ hσk_pos).mpr (by nlinarith)⟩
  have hcov_Icc : ∀ t ∈ Set.Icc d₀ δ, ∃ k ∈ Finset.range K_cov, t ∈ Set.Icc (d k) (d k + Δ) := by
    intro t ⟨ht1, ht2⟩
    let q : ℝ := (t - d₀) / Δ
    have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht1) hΔ_pos.le
    let k : ℕ := Nat.floor q
    have hk_lt : k < K_cov := by
      have h1 : (k : ℝ) ≤ q := Nat.floor_le hq_nn
      have h2 : q < δ / Δ := div_lt_div_of_pos_right (by linarith) hΔ_pos
      have h3 : δ / Δ = δ * u ^ (2 / α) := by
        dsimp [Δ]; rw [Real.rpow_neg hu_pos.le, div_inv_eq_mul]
      have h4 : δ * u ^ (2 / α) ≤ (K_cov : ℝ) := Nat.le_ceil _
      exact_mod_cast h1.trans_lt (h2.trans_le (h3.le.trans h4))
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_, ?_⟩
    · have h1 : (k : ℝ) * Δ ≤ t - d₀ := (le_div_iff₀ hΔ_pos).mp (Nat.floor_le hq_nn)
      dsimp [d]; linarith
    · have h1 : t - d₀ ≤ ((k : ℝ) + 1) * Δ :=
        ((div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one q)).le
      dsimp [d]; linarith
  have hsub_ae :
      P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc d₀ δ)} ≤
        ∑ k ∈ Finset.range K_cov, P.real {ω | v_k k ≤
          sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))} := by
    refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans
      (measureReal_biUnion_finset_le (Finset.range K_cov)
        (fun k ↦ {ω | v_k k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))}))
    filter_upwards [hY_cont] with ω hω (hu_le : u ≤ sSup ((X · ω) '' Set.Icc d₀ δ))
    by_contra hnot
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists, not_le] at hnot
    have hK_ne : (Finset.range K_cov).Nonempty := ⟨0, Finset.mem_range.mpr hK_cov_pos⟩
    let M' : ℝ := (Finset.range K_cov).sup' hK_ne
      (fun k ↦ max 0 (σ_k k * sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))))
    have hM'_lt : M' < u := by
      refine (Finset.sup'_lt_iff hK_ne).mpr fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hσk_pos : 0 < σ_k k := by linarith [(hσk_bounds k hk).1]
      refine max_lt (by linarith) ?_
      have hmul := mul_lt_mul_of_pos_left (hnot k hk) hσk_pos
      rwa [show σ_k k * v_k k = u by dsimp [v_k]; field_simp [hσk_pos.ne']] at hmul
    have hX_le : sSup ((X · ω) '' Set.Icc d₀ δ) ≤ M' := by
      refine csSup_le ((nonempty_Icc.mpr hd0_lt_δ.le).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨k, hk_mem, htk⟩ := hcov_Icc t ht
      have hk := Finset.mem_range.mp hk_mem
      have hdk := hd_mem k hk
      have ht_mem : t ∈ Set.Icc 0 (2 * δ) :=
        ⟨hdk.1.1.trans htk.1, htk.2.trans hdk.2.2⟩
      have hle_M' : max 0 (σ_k k * sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))) ≤ M' :=
        Finset.le_sup' (fun j ↦ max 0 (σ_k j * sSup ((Y · ω) '' Set.Icc (d j) (d j + Δ)))) hk_mem
      dsimp only
      rw [hX_eq t ht_mem ω]
      rcases le_or_gt (Y t ω) 0 with hY_le0 | hY_pos
      · have hσt_nn : 0 ≤ σ t := by linarith [hσ_lo t ht_mem]
        exact (mul_nonpos_of_nonneg_of_nonpos hσt_nn hY_le0).trans ((le_max_left _ _).trans hle_M')
      · have hσ_le_k : σ t ≤ σ_k k := by
          have hpow : (d k) ^ β ≤ t ^ β := Real.rpow_le_rpow hdk.1.1 htk.1 hβ0.le
          have hmul_pow : B_lo * (d k) ^ β ≤ B_lo * t ^ β :=
            mul_le_mul_of_nonneg_left hpow hB_lo.le
          linarith [hσ_decay t ht_mem]
        have hY_le_sup : Y t ω ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ)) :=
          le_csSup (isCompact_Icc.image_of_continuousOn
            (hω.mono (Icc_subset_Icc hdk.1.1 hdk.2.2))).bddAbove ⟨t, htk, rfl⟩
        have hσk_nn : 0 ≤ σ_k k := by linarith [(hσk_bounds k hk).1]
        calc σ t * Y t ω ≤ σ_k k * Y t ω := mul_le_mul_of_nonneg_right hσ_le_k hY_pos.le
          _ ≤ σ_k k * sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ)) :=
              mul_le_mul_of_nonneg_left hY_le_sup hσk_nn
          _ ≤ max 0 (σ_k k * sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))) := le_max_right _ _
          _ ≤ M' := hle_M'
    linarith
  have hterm_le : ∀ k < K_cov,
      P.real {ω | v_k k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))} ≤
        C * Real.exp (-B_lo * (u ^ (2 / β) * d k) ^ β) * gaussianQ u := by
    intro k hk
    have hdk := hd_mem k hk
    obtain ⟨hσ_lo_k, hσ_hi_k, hv_ge_u, hv_le_2u⟩ := hσk_bounds k hk
    have hσk_pos : 0 < σ_k k := by linarith
    have hv1 : 1 ≤ v_k k := hu1.trans hv_ge_u
    have hv_pos : 0 < v_k k := lt_of_lt_of_le zero_lt_one hv1
    let I : Fin N₀ → Set ℝ := fun i ↦
      Set.Icc (d k + (i : ℝ) * (Δ / N₀)) (d k + ((i : ℝ) + 1) * (Δ / N₀))
    have hstep_nn : 0 ≤ Δ / (N₀ : ℝ) := div_nonneg hΔ_pos.le hN₀_real_pos.le
    have hsub_dk : ∀ i : Fin N₀, I i ⊆ Set.Icc (d k) (d k + Δ) := fun i x hx ↦ by
      have hi_le : ((i : ℝ) + 1) ≤ (N₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
      have hmul_le : ((i : ℝ) + 1) * (Δ / N₀) ≤ Δ :=
        (mul_le_mul_of_nonneg_right hi_le hstep_nn).trans_eq (mul_div_cancel₀ Δ hN₀_real_pos.ne')
      exact ⟨by linarith [hx.1, mul_nonneg (Nat.cast_nonneg i.val) hstep_nn], by linarith [hx.2]⟩
    have hsub_Ik :
        P.real {ω | v_k k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))} ≤
          ∑ i : Fin N₀, P.real {ω | v_k k ≤ sSup ((Y · ω) '' I i)} := by
      refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans
        (measureReal_iUnion_fintype_le fun i ↦ {ω | v_k k ≤ sSup ((Y · ω) '' I i)})
      filter_upwards [hY_cont] with ω hω (hge : v_k k ≤ _)
      have hω_k : ContinuousOn (Y · ω) (Set.Icc (d k) (d k + Δ)) :=
        hω.mono (Icc_subset_Icc hdk.1.1 hdk.2.2)
      obtain ⟨t, ht, hmax⟩ :=
        isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hω_k
      have hYt : v_k k ≤ Y t ω := hge.trans (csSup_le ((nonempty_Icc.mpr (by linarith)).image _)
        fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ hmax hs)
      obtain ⟨i, hi⟩ := Icc_split_grid hΔ_pos hN₀_pos t ht
      have hbdd := (isCompact_Icc.image_of_continuousOn (hω_k.mono (hsub_dk i))).bddAbove
      exact mem_iUnion.mpr ⟨i, hYt.trans (le_csSup hbdd ⟨t, hi, rfl⟩)⟩
    have hsub_i : ∀ i : Fin N₀, P.real {ω | v_k k ≤ sSup ((Y · ω) '' I i)} ≤
        K_short * gaussianQ (v_k k) := fun i ↦ by
      have ha_mem : d k + (i : ℝ) * (Δ / N₀) ∈ Set.Icc 0 (2 * δ) :=
        ⟨hdk.1.1.trans (by linarith [mul_nonneg (Nat.cast_nonneg i.val) hstep_nn]),
          (hsub_dk i ⟨le_rfl, by linarith [div_pos hΔ_pos hN₀_real_pos]⟩).2.trans hdk.2.2⟩
      have hb_mem : d k + ((i : ℝ) + 1) * (Δ / N₀) ∈ Set.Icc 0 (2 * δ) :=
        ⟨hdk.1.1.trans (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) hstep_nn]),
          (hsub_dk i ⟨by linarith [div_pos hΔ_pos hN₀_real_pos], le_rfl⟩).2.trans hdk.2.2⟩
      have hlt_i : d k + (i : ℝ) * (Δ / N₀) < d k + ((i : ℝ) + 1) * (Δ / N₀) := by
        linarith [div_pos hΔ_pos hN₀_real_pos]
      have hlen_i : (d k + ((i : ℝ) + 1) * (Δ / N₀)) - (d k + (i : ℝ) * (Δ / N₀)) ≤
          h * (v_k k) ^ (-(2 / α)) := by
        have hdiff : (d k + ((i : ℝ) + 1) * (Δ / N₀)) - (d k + (i : ℝ) * (Δ / N₀)) =
            Δ / (N₀ : ℝ) := by ring
        rw [hdiff]
        have hu_v : Δ ≤ (2 : ℝ) ^ (2 / α) * (v_k k) ^ (-(2 / α)) := by
          have h1 : u ^ (-(2 / α)) ≤ (v_k k / 2) ^ (-(2 / α)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
              (by linarith [div_pos two_pos hα0])
          have h2 : (v_k k / 2) ^ (-(2 / α)) = (2 : ℝ) ^ (2 / α) * (v_k k) ^ (-(2 / α)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hv_pos.le (by positivity), Real.inv_rpow two_pos.le,
              Real.rpow_neg two_pos.le, inv_inv, mul_comm]
          exact h1.trans_eq h2
        calc Δ / (N₀ : ℝ) ≤ ((2 : ℝ) ^ (2 / α) * (v_k k) ^ (-(2 / α))) / (N₀ : ℝ) :=
              div_le_div_of_nonneg_right hu_v hN₀_real_pos.le
          _ = ((2 : ℝ) ^ (2 / α) / (N₀ : ℝ)) * (v_k k) ^ (-(2 / α)) := by ring
          _ ≤ h * (v_k k) ^ (-(2 / α)) :=
              mul_le_mul_of_nonneg_right h2_div_N₀ (Real.rpow_nonneg hv_pos.le _)
      exact hshort _ _ (v_k k) ha_mem hb_mem hlt_i hv1 hlen_i
    have hN₀_sum : P.real {ω | v_k k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))} ≤
        (N₀ : ℝ) * K_short * gaussianQ (v_k k) := by
      calc P.real {ω | v_k k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))}
          ≤ ∑ i : Fin N₀, P.real {ω | v_k k ≤ sSup ((Y · ω) '' I i)} := hsub_Ik
        _ ≤ ∑ _i : Fin N₀, K_short * gaussianQ (v_k k) := Finset.sum_le_sum fun i _ ↦ hsub_i i
        _ = (N₀ : ℝ) * K_short * gaussianQ (v_k k) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have houter := gaussianQ_div_sigma_outer_le hu1 hσk_pos hσ_hi_k
    have hexp_eq : u ^ 2 * (1 - σ_k k) = B_lo * (u ^ (2 / β) * d k) ^ β := by
      have h1 : 1 - σ_k k = B_lo * d k ^ β := by dsimp [σ_k]; ring
      rw [h1, Real.mul_rpow (Real.rpow_pos_of_pos hu_pos _).le hdk.1.1,
        ← Real.rpow_mul hu_pos.le, show (2 / β) * β = 2 by field_simp [hβ0.ne'],
        Real.rpow_two]; ring
    rw [hexp_eq] at houter
    calc P.real {ω | v_k k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))}
        ≤ (N₀ : ℝ) * K_short * gaussianQ (v_k k) := hN₀_sum
      _ ≤ (N₀ : ℝ) * K_short *
          (2 * Real.exp (-(B_lo * (u ^ (2 / β) * d k) ^ β)) * gaussianQ u) :=
          mul_le_mul_of_nonneg_left houter (by positivity)
      _ = C * Real.exp (-B_lo * (u ^ (2 / β) * d k) ^ β) * gaussianQ u := by
          dsimp [C]; rw [neg_mul]; ring
  let f : ℝ → ℝ := fun x ↦ Real.exp (-B_lo * x ^ β)
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp [f]
    exact Real.exp_le_exp.mpr (by
      have := Real.rpow_le_rpow hx hxy hβ0.le
      nlinarith)
  have hriem := antitone_riemann_sum_Ioi_le hf_anti (fun x _ ↦ (Real.exp_pos _).le)
    (integrableOn_exp_neg_mul_rpow_Ioi_of_pos hB_lo hβ0) (by positivity : 0 ≤ M / 2) hstep_pos K_cov
  have hud_ge : ∀ k : ℕ, M / 2 + ((k : ℝ) + 1) * h_step ≤ u ^ (2 / β) * d k := fun k ↦ by
    have hmul_d0 : u ^ (2 / β) * d₀ = M := by
      dsimp [d₀]; rw [mul_left_comm, ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero,
        mul_one]
    have hmul_Δ : u ^ (2 / β) * Δ = h_step := by
      dsimp [Δ, h_step]; rw [← Real.rpow_add hu_pos, ← sub_eq_add_neg]
    dsimp [d]
    rw [mul_add, hmul_d0, mul_left_comm, hmul_Δ]
    linarith [hstep_lt.le]
  have hsum_terms :
      ∑ k ∈ Finset.range K_cov, C * Real.exp (-B_lo * (u ^ (2 / β) * d k) ^ β) * gaussianQ u ≤
        C * (∫ x in Set.Ioi (M / 2), Real.exp (-B_lo * x ^ β)) *
          u ^ (2 / α - 2 / β) * gaussianQ u := by
    have hpt : ∀ k ∈ Finset.range K_cov,
        C * Real.exp (-B_lo * (u ^ (2 / β) * d k) ^ β) * gaussianQ u ≤
          (C * h_step⁻¹ * gaussianQ u) * (h_step * f (M / 2 + ((k : ℝ) + 1) * h_step)) := by
      intro k _
      have h1 : Real.exp (-B_lo * (u ^ (2 / β) * d k) ^ β) ≤ f (M / 2 + ((k : ℝ) + 1) * h_step) :=
        hf_anti (Set.mem_Ici.mpr (by positivity))
          (Set.mem_Ici.mpr (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
            (add_nonneg hd0_pos.le (mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le))))
          (hud_ge k)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (gaussianQ_nonneg u))
        (by positivity : 0 ≤ C)
      rw [← mul_assoc] at h2
      refine h2.trans_eq ?_
      rw [show C * h_step⁻¹ * gaussianQ u * (h_step * f (M / 2 + ((k : ℝ) + 1) * h_step)) =
          (h_step⁻¹ * h_step) * (C * (f (M / 2 + ((k : ℝ) + 1) * h_step) * gaussianQ u)) by ring,
        inv_mul_cancel₀ hstep_pos.ne', one_mul]
    have hinv_eq : h_step⁻¹ = u ^ (2 / α - 2 / β) := by
      dsimp [h_step]; rw [← Real.rpow_neg hu_pos.le, neg_sub]
    have hpref_nn : 0 ≤ C * h_step⁻¹ * gaussianQ u :=
      mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hstep_pos.le)) (gaussianQ_nonneg u)
    calc ∑ k ∈ Finset.range K_cov,
            C * Real.exp (-B_lo * (u ^ (2 / β) * d k) ^ β) * gaussianQ u
        ≤ ∑ k ∈ Finset.range K_cov,
            (C * h_step⁻¹ * gaussianQ u) * (h_step * f (M / 2 + ((k : ℝ) + 1) * h_step)) :=
          Finset.sum_le_sum hpt
      _ = (C * h_step⁻¹ * gaussianQ u) *
            ∑ k ∈ Finset.range K_cov, h_step * f (M / 2 + ((k : ℝ) + 1) * h_step) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C * h_step⁻¹ * gaussianQ u) * ∫ x in Set.Ioi (M / 2), f x :=
          mul_le_mul_of_nonneg_left hriem hpref_nn
      _ = C * (∫ x in Set.Ioi (M / 2), Real.exp (-B_lo * x ^ β)) *
            u ^ (2 / α - 2 / β) * gaussianQ u := by rw [hinv_eq]; ring
  exact hsub_ae.trans ((Finset.sum_le_sum fun k hk ↦
    hterm_le k (Finset.mem_range.mp hk)).trans hsum_terms)

end NonstationaryShortAndCollar

/-! ### Short-interval stationary comparison bounds -/

section ShortIntervalComparison

private lemma cov_rescaled_local_upper {ρ : ℝ → ℝ} {α c : ℝ} (hα0 : 0 < α) (hc : 0 < c)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    let lam : ℝ := (1 + 2 * c) ^ (1 / α)
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → ρ (lam * t) ≤ 1 - (1 + c) * |t| ^ α := by
  intro lam
  have h12c : 0 < 1 + 2 * c := by linarith
  have hlam : 0 < lam := Real.rpow_pos_of_pos h12c _
  have hlam_pow : lam ^ α = 1 + 2 * c := by
    dsimp [lam]; rw [← Real.rpow_mul h12c.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.mp
    (hloc.bound (show 0 < c / (1 + 2 * c) by positivity))
  refine ⟨(η₀ / 2) / lam, by positivity, fun t ht ↦ ?_⟩
  have hb := @hball (lam * t) (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hlam]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left ht hlam.le).trans_eq
      (mul_div_cancel₀ _ hlam.ne')) (half_lt_self hη₀))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)] at hb
  have hscale : |lam * t| ^ α = (1 + 2 * c) * |t| ^ α := by
    rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg t), hlam_pow]
  have hupper := (abs_le.mp hb).2
  rw [hscale] at hupper
  have hmul : (c / (1 + 2 * c)) * ((1 + 2 * c) * |t| ^ α) = c * |t| ^ α := by
    field_simp [h12c.ne']
  linarith

private lemma cov_rescaled_local_lower {ρ : ℝ → ℝ} {α c : ℝ} (hα0 : 0 < α) (hc0 : 0 < c)
    (hc1 : c < 1 / 2)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    let lam : ℝ := (1 - 2 * c) ^ (1 / α)
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → 1 - (1 - c) * |t| ^ α ≤ ρ (lam * t) := by
  intro lam
  have h12c : 0 < 1 - 2 * c := by linarith
  have hlam : 0 < lam := Real.rpow_pos_of_pos h12c _
  have hlam_pow : lam ^ α = 1 - 2 * c := by
    dsimp [lam]; rw [← Real.rpow_mul h12c.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.mp
    (hloc.bound (show 0 < c / (1 - 2 * c) by positivity))
  refine ⟨(η₀ / 2) / lam, by positivity, fun t ht ↦ ?_⟩
  have hb := @hball (lam * t) (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hlam]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left ht hlam.le).trans_eq
      (mul_div_cancel₀ _ hlam.ne')) (half_lt_self hη₀))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)] at hb
  have hscale : |lam * t| ^ α = (1 - 2 * c) * |t| ^ α := by
    rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg t), hlam_pow]
  have hlower := (abs_le.mp hb).1
  rw [hscale] at hlower
  have hmul : (c / (1 - 2 * c)) * ((1 - 2 * c) * |t| ^ α) = c * |t| ^ α := by
    rw [← mul_assoc, div_mul_cancel₀ _ h12c.ne']
  linarith

private lemma image_Icc_rescale_zero {L lam : ℝ} (hlam : 0 < lam) (f : ℝ → ℝ) :
    (fun t : ℝ ↦ 1 * f (lam * t)) '' Set.Icc 0 L = f '' Set.Icc 0 (lam * L) := by
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨lam * t, ⟨mul_nonneg hlam.le ht.1, mul_le_mul_of_nonneg_left ht.2 hlam.le⟩,
      (one_mul _).symm⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s / lam, ⟨div_nonneg hs.1 hlam.le, (div_le_iff₀ hlam).mpr (by linarith [hs.2])⟩, ?_⟩
    simp only [one_mul, mul_div_cancel₀ _ hlam.ne']

/-- **Short-interval upper comparison with stationary Pickands constant**: under upper local
covariance bound `1 - cov[Y s, Y t; P] ≤ (1 + η) |s - t|^α`, uniformly over `[a', b'] ⊆ [c, d]` of
length `S u^(-2/α)` and `u ≤ v ≤ (1 + η₁) u`,
`P.real {v ≤ sup_{[a', b']} Y} ≤ (H_α((1 + 2η)^(1/α) S (1 + η₁)^(2/α)) + ε) Q(v)`. -/
theorem slepian_short_interval_stationary_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {c d α η S ε η₁ : ℝ}
    (hY_gp : IsGaussianProcess Y P)
    (hY_mean : ∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ∂P = 0)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d))
    (hY_unit : ∀ t ∈ Set.Icc c d, Var[Y t; P] = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hη0 : 0 < η) (hS : 0 < S)
    (hY_ub : ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
      1 - cov[Y s, Y t; P] ≤ (1 + η) * |s - t| ^ α)
    (hε : 0 < ε) (hη₁ : 0 ≤ η₁) :
    ∀ᶠ u : ℝ in atTop, ∀ (a' b' v : ℝ),
      Set.Icc a' b' ⊆ Set.Icc c d → b' - a' = S * u ^ (-(2 / α)) →
      u ≤ v → v ≤ (1 + η₁) * u →
      P.real {ω | v ≤ sSup ((Y · ω) '' Set.Icc a' b')} ≤
        (pickandsConstWindow α ((1 + 2 * η) ^ (1 / α) * (S * (1 + η₁) ^ (2 / α))) + ε) *
          gaussianQ v := by
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  obtain ⟨ΩW, mΩW, PW, hPW, W, ρW, hW, hW_cont, hρW0, hρW_o⟩ :=
    exists_localPowerStationaryGaussian hα0 hα2 one_pos
  have hρW_o' : (fun t : ℝ ↦ ρW t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := by
    simpa only [one_mul] using hρW_o
  let lam : ℝ := (1 + 2 * η) ^ (1 / α)
  have h12η : 0 < 1 + 2 * η := by linarith
  have hlam : 0 < lam := Real.rpow_pos_of_pos h12η _
  let Z : ℝ → ΩW → ℝ := fun t ω ↦ 1 * W (lam * t) ω
  let ρZ : ℝ → ℝ := fun t ↦ 1 ^ 2 * ρW (lam * t)
  have hZ : IsCenteredStationaryGaussianProcess Z PW ρZ := hW.rescale 1 lam
  obtain ⟨δ, hδ, hcov_δ⟩ := cov_rescaled_local_upper hα0 hη0 hρW_o'
  let S' : ℝ := S * (1 + η₁) ^ (2 / α)
  let S_eff : ℝ := lam * S'
  have hS_eff_pos : 0 < S_eff := mul_pos hlam (mul_pos hS (Real.rpow_pos_of_pos (by linarith) _))
  have hasymp := pickands_short_interval_asymp hW hρW0 hα0 hα2 hρW_o' hS_eff_pos
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.mp (hasymp.eventually (gt_mem_nhds
    (lt_add_of_pos_right (pickandsConstWindow α S_eff) hε)))
  have hlim_len : Tendsto (fun u : ℝ ↦ S * u ^ (-(2 / α))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (div_pos two_pos hα0)).const_mul S
  filter_upwards [eventually_ge_atTop (max 1 v₀),
    hlim_len.eventually (gt_mem_nhds hδ)] with u hu hlen_δ
  intro a' b' v hab'_sub hlen_eq huv hv_ub
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hv₀_le : v₀ ≤ v := ((le_max_right _ _).trans hu).trans huv
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hab' : a' ≤ b' := by
    have : 0 < S * u ^ (-(2 / α)) := mul_pos hS (Real.rpow_pos_of_pos hu_pos _)
    linarith
  have hZ_cont_Icc : ∀ᵐ ω ∂PW, ContinuousOn (Z · ω) (Set.Icc a' b') :=
    hZ.ae_continuous.mono fun _ hω ↦ hω.continuousOn
  have hvar_eq : ∀ t ∈ Set.Icc a' b', cov[Z t, Z t; PW] = cov[Y t, Y t; P] := fun t ht ↦ by
    rw [hZ.covariance_eval t t, sub_self]
    simp only [ρZ, one_pow, mul_one, mul_zero, hρW0]
    rw [covariance_self (hY_gp.aemeasurable t), hY_unit t (hab'_sub ht)]
  have hcov_le : ∀ s ∈ Set.Icc a' b', ∀ t ∈ Set.Icc a' b',
      cov[Z s, Z t; PW] ≤ cov[Y s, Y t; P] := by
    intro s hs t ht
    rw [hZ.covariance_eval s t]
    have hst : |s - t| ≤ δ := by
      have : |s - t| ≤ b' - a' := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      linarith
    have h1 : ρZ (s - t) ≤ 1 - (1 + η) * |s - t| ^ α := by
      simpa only [ρZ, one_pow, one_mul] using hcov_δ (s - t) hst
    linarith [hY_ub s (hab'_sub hs) t (hab'_sub ht)]
  have hslep := slepian_Icc_le_of_cov_le hab' hZ.isGaussianProcess hY_gp hZ_cont_Icc
    (hY_cont.mono fun _ hω ↦ hω.mono hab'_sub)
    (fun t _ ↦ hZ.integral_eval t) (fun t ht ↦ hY_mean t (hab'_sub ht)) hvar_eq hcov_le v
  have hshift := hZ.measureReal_sSup_Icc_shift_eq (-a') hab' v
  have hlen_v : b' - a' ≤ S' * v ^ (-(2 / α)) := by
    have h1η₁ : 0 < 1 + η₁ := by linarith
    have hu_v : u ^ (-(2 / α)) ≤ (v / (1 + η₁)) ^ (-(2 / α)) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hv_pos h1η₁) ((div_le_iff₀ h1η₁).mpr (by linarith))
        (by linarith [div_pos two_pos hα0])
    have hpow_div : (v / (1 + η₁)) ^ (-(2 / α)) = (1 + η₁) ^ (2 / α) * v ^ (-(2 / α)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hv_pos.le (inv_nonneg.mpr h1η₁.le),
        Real.inv_rpow h1η₁.le, Real.rpow_neg h1η₁.le, inv_inv, mul_comm]
    calc b' - a' = S * u ^ (-(2 / α)) := hlen_eq
      _ ≤ S * ((1 + η₁) ^ (2 / α) * v ^ (-(2 / α))) :=
          mul_le_mul_of_nonneg_left (hu_v.trans_eq hpow_div) hS.le
      _ = S' * v ^ (-(2 / α)) := by dsimp [S']; ring
  have hmono_int :
      PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc 0 (b' - a'))} ≤
        PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc 0 (S' * v ^ (-(2 / α))))} :=
    ENNReal.toReal_mono (measure_ne_top PW _) (measure_mono_ae (hZ.ae_continuous.mono fun ω hω hge ↦
      hge.trans (csSup_le_csSup
        (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
        ((nonempty_Icc.mpr (sub_nonneg.mpr hab')).image _)
        (image_mono (Icc_subset_Icc_right hlen_v)))))
  have hrescale_eq :
      PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc 0 (S' * v ^ (-(2 / α))))} =
        PW.real {ω | v ≤ sSup ((W · ω) '' Set.Icc 0 (S_eff * v ^ (-(2 / α))))} := by
    refine measureReal_congr (.of_forall fun ω ↦ ?_)
    have himg := image_Icc_rescale_zero hlam (W · ω) (L := S' * v ^ (-(2 / α)))
    have hZ_img : (fun x ↦ Z x ω) '' Set.Icc 0 (S' * v ^ (-(2 / α))) =
        (fun x ↦ W x ω) '' Set.Icc 0 (S_eff * v ^ (-(2 / α))) := by
      simpa only [Z, S_eff, mul_assoc] using himg
    simp only [mem_ofPred_eq, hZ_img]
  have hasymp_v :
      PW.real {ω | v ≤ sSup ((W · ω) '' Set.Icc 0 (S_eff * v ^ (-(2 / α))))} ≤
        (pickandsConstWindow α S_eff + ε) * gaussianQ v :=
    (div_le_iff₀ (gaussianQ_pos v)).mp (hv₀ v hv₀_le).le
  have hshift' :
      PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc a' b')} =
        PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc 0 (b' - a'))} := by
    simpa [add_neg_cancel, ← sub_eq_add_neg] using hshift.symm
  exact hslep.trans (hshift'.symm ▸ (hmono_int.trans (hrescale_eq ▸ hasymp_v)))

/-- **Short-interval lower comparison with stationary Pickands constant**: under lower local
covariance bound `(1 - η) |s - t|^α ≤ 1 - cov[Y s, Y t; P]`, uniformly over `[a', b'] ⊆ [c, d]` of
length `S u^(-2/α)` and `u ≤ v`,
`(H_α((1 - 2η)^(1/α) S) - ε) Q(v) ≤ P.real {v ≤ sup_{[a', b']} Y}`. -/
theorem slepian_short_interval_stationary_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {c d α η S ε : ℝ}
    (hY_gp : IsGaussianProcess Y P)
    (hY_mean : ∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ∂P = 0)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d))
    (hY_unit : ∀ t ∈ Set.Icc c d, Var[Y t; P] = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hη0 : 0 < η) (hη12 : η < 1 / 2) (hS : 0 < S)
    (hY_lb : ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
      (1 - η) * |s - t| ^ α ≤ 1 - cov[Y s, Y t; P])
    (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ (a' b' v : ℝ),
      Set.Icc a' b' ⊆ Set.Icc c d → b' - a' = S * u ^ (-(2 / α)) → u ≤ v →
      (pickandsConstWindow α ((1 - 2 * η) ^ (1 / α) * S) - ε) * gaussianQ v ≤
        P.real {ω | v ≤ sSup ((Y · ω) '' Set.Icc a' b')} := by
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  obtain ⟨ΩW, mΩW, PW, hPW, W, ρW, hW, hW_cont, hρW0, hρW_o⟩ :=
    exists_localPowerStationaryGaussian hα0 hα2 one_pos
  have hρW_o' : (fun t : ℝ ↦ ρW t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := by
    simpa only [one_mul] using hρW_o
  let lam : ℝ := (1 - 2 * η) ^ (1 / α)
  have h12η : 0 < 1 - 2 * η := by linarith
  have hlam : 0 < lam := Real.rpow_pos_of_pos h12η _
  let Z : ℝ → ΩW → ℝ := fun t ω ↦ 1 * W (lam * t) ω
  let ρZ : ℝ → ℝ := fun t ↦ 1 ^ 2 * ρW (lam * t)
  have hZ : IsCenteredStationaryGaussianProcess Z PW ρZ := hW.rescale 1 lam
  obtain ⟨δ, hδ, hcov_δ⟩ := cov_rescaled_local_lower hα0 hη0 hη12 hρW_o'
  let S_eff : ℝ := lam * S
  have hS_eff_pos : 0 < S_eff := mul_pos hlam hS
  have hasymp := pickands_short_interval_asymp hW hρW0 hα0 hα2 hρW_o' hS_eff_pos
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.mp (hasymp.eventually (lt_mem_nhds
    (sub_lt_self (pickandsConstWindow α S_eff) hε)))
  have hlim_len : Tendsto (fun u : ℝ ↦ S * u ^ (-(2 / α))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (div_pos two_pos hα0)).const_mul S
  filter_upwards [eventually_ge_atTop (max 1 v₀),
    hlim_len.eventually (gt_mem_nhds hδ)] with u hu hlen_δ
  intro a' b' v hab'_sub hlen_eq huv
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hv₀_le : v₀ ≤ v := ((le_max_right _ _).trans hu).trans huv
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hab' : a' ≤ b' := by
    have : 0 < S * u ^ (-(2 / α)) := mul_pos hS (Real.rpow_pos_of_pos hu_pos _)
    linarith
  have hZ_cont_Icc : ∀ᵐ ω ∂PW, ContinuousOn (Z · ω) (Set.Icc a' b') :=
    hZ.ae_continuous.mono fun _ hω ↦ hω.continuousOn
  have hvar_eq : ∀ t ∈ Set.Icc a' b', cov[Y t, Y t; P] = cov[Z t, Z t; PW] := fun t ht ↦ by
    rw [hZ.covariance_eval t t, sub_self]
    simp only [ρZ, one_pow, mul_one, mul_zero, hρW0]
    rw [covariance_self (hY_gp.aemeasurable t), hY_unit t (hab'_sub ht)]
  have hcov_le : ∀ s ∈ Set.Icc a' b', ∀ t ∈ Set.Icc a' b',
      cov[Y s, Y t; P] ≤ cov[Z s, Z t; PW] := by
    intro s hs t ht
    rw [hZ.covariance_eval s t]
    have hst : |s - t| ≤ δ := by
      have : |s - t| ≤ b' - a' := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      linarith
    have h1 : 1 - (1 - η) * |s - t| ^ α ≤ ρZ (s - t) := by
      simpa only [ρZ, one_pow, one_mul] using hcov_δ (s - t) hst
    linarith [hY_lb s (hab'_sub hs) t (hab'_sub ht)]
  have hslep := slepian_Icc_le_of_cov_le hab' hY_gp hZ.isGaussianProcess
    (hY_cont.mono fun _ hω ↦ hω.mono hab'_sub) hZ_cont_Icc
    (fun t ht ↦ hY_mean t (hab'_sub ht)) (fun t _ ↦ hZ.integral_eval t) hvar_eq hcov_le v
  have hshift := hZ.measureReal_sSup_Icc_shift_eq (-a') hab' v
  have hlen_v : S * v ^ (-(2 / α)) ≤ b' - a' := by
    rw [hlen_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu_pos huv (by linarith [div_pos two_pos hα0])) hS.le
  have hmono_int :
      PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc 0 (S * v ^ (-(2 / α))))} ≤
        PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc 0 (b' - a'))} :=
    ENNReal.toReal_mono (measure_ne_top PW _) (measure_mono_ae (hZ.ae_continuous.mono fun ω hω hge ↦
      hge.trans (csSup_le_csSup
        (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
        ((nonempty_Icc.mpr (mul_nonneg hS.le (Real.rpow_nonneg hv_pos.le _))).image _)
        (image_mono (Icc_subset_Icc_right hlen_v)))))
  have hrescale_eq :
      PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc 0 (S * v ^ (-(2 / α))))} =
        PW.real {ω | v ≤ sSup ((W · ω) '' Set.Icc 0 (S_eff * v ^ (-(2 / α))))} := by
    refine measureReal_congr (.of_forall fun ω ↦ ?_)
    have himg := image_Icc_rescale_zero hlam (W · ω) (L := S * v ^ (-(2 / α)))
    have hZ_img : (fun x ↦ Z x ω) '' Set.Icc 0 (S * v ^ (-(2 / α))) =
        (fun x ↦ W x ω) '' Set.Icc 0 (S_eff * v ^ (-(2 / α))) := by
      simpa only [Z, S_eff, mul_assoc] using himg
    simp only [mem_ofPred_eq, hZ_img]
  have hasymp_v :
      (pickandsConstWindow α S_eff - ε) * gaussianQ v ≤
        PW.real {ω | v ≤ sSup ((W · ω) '' Set.Icc 0 (S_eff * v ^ (-(2 / α))))} :=
    (le_div_iff₀ (gaussianQ_pos v)).mp (hv₀ v hv₀_le).le
  have hshift' :
      PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc a' b')} =
        PW.real {ω | v ≤ sSup ((Z · ω) '' Set.Icc 0 (b' - a'))} := by
    simpa [add_neg_cancel, ← sub_eq_add_neg] using hshift.symm
  exact (hasymp_v.trans (hrescale_eq ▸ (hmono_int.trans_eq hshift'.symm))).trans hslep

/-- **Adjacent-pair short-interval upper bound**: for adjacent intervals of length `S u^(-2/α)`
inside `[c, d]`, inclusion-exclusion with upper and lower Slepian comparison bounds gives an
asymptotic upper bound `(2 H_α((1 + 2η)^(1/α) S) - H_α((1 - 2η)^(1/α) 2S) + 3ε) Q(u)`. -/
theorem slepian_adjacent_pair_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {c d α η S ε : ℝ}
    (hY_gp : IsGaussianProcess Y P)
    (hY_mean : ∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ∂P = 0)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d))
    (hY_unit : ∀ t ∈ Set.Icc c d, Var[Y t; P] = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hη0 : 0 < η) (hη12 : η < 1 / 2) (hS : 0 < S)
    (hY_lb : ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
      (1 - η) * |s - t| ^ α ≤ 1 - cov[Y s, Y t; P])
    (hY_ub : ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
      1 - cov[Y s, Y t; P] ≤ (1 + η) * |s - t| ^ α)
    (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ (a' : ℝ),
      Set.Icc a' (a' + 2 * (S * u ^ (-(2 / α)))) ⊆ Set.Icc c d →
      P.real ({ω | u ≤ sSup ((Y · ω) '' Set.Icc a' (a' + S * u ^ (-(2 / α))))} ∩
          {ω | u ≤ sSup ((Y · ω) '' Set.Icc (a' + S * u ^ (-(2 / α)))
            (a' + 2 * (S * u ^ (-(2 / α)))))}) ≤
        (2 * pickandsConstWindow α ((1 + 2 * η) ^ (1 / α) * S) -
          pickandsConstWindow α ((1 - 2 * η) ^ (1 / α) * (2 * S)) + 3 * ε) * gaussianQ u := by
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  have hup_ev := slepian_short_interval_stationary_upper hY_gp hY_mean hY_cont hY_unit
    hα0 hα2 hη0 hS hY_ub hε (le_rfl : (0 : ℝ) ≤ 0)
  have hlo_ev := slepian_short_interval_stationary_lower hY_gp hY_mean hY_cont hY_unit
    hα0 hα2 hη0 hη12 (by linarith : 0 < 2 * S) hY_lb hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hup_ev, hlo_ev] with u hu hup hlo a' hsub
  let Δ : ℝ := S * u ^ (-(2 / α))
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu _)
  let I₁ : Set ℝ := Set.Icc a' (a' + Δ)
  let I₂ : Set ℝ := Set.Icc (a' + Δ) (a' + 2 * Δ)
  let I₁₂ : Set ℝ := Set.Icc a' (a' + 2 * Δ)
  have hI₁_sub : I₁ ⊆ Set.Icc c d := (Icc_subset_Icc_right (by linarith)).trans hsub
  have hI₂_sub : I₂ ⊆ Set.Icc c d := (Icc_subset_Icc_left (by linarith)).trans hsub
  let E₁ : Set Ω := {ω | u ≤ sSup ((Y · ω) '' I₁)}
  let E₂ : Set Ω := {ω | u ≤ sSup ((Y · ω) '' I₂)}
  let E₁₂ : Set Ω := {ω | u ≤ sSup ((Y · ω) '' I₁₂)}
  have hE₁_nm : NullMeasurableSet E₁ P :=
    nullMeasurableSet_le_sSup_Icc hY_gp (hY_cont.mono fun _ hω ↦ hω.mono hI₁_sub) (by linarith) u
  have hE₂_nm : NullMeasurableSet E₂ P :=
    nullMeasurableSet_le_sSup_Icc hY_gp (hY_cont.mono fun _ hω ↦ hω.mono hI₂_sub) (by linarith) u
  have hinc_exc := measureReal_union_add_inter₀ (μ := P) (s := E₁) (t := E₂)
    hE₂_nm (measure_ne_top P E₁) (measure_ne_top P E₂)
  have hunion_eq : P.real (E₁ ∪ E₂) = P.real E₁₂ := by
    refine measureReal_congr (hY_cont.mono fun ω hω ↦ ?_)
    have h12 : I₁₂ = I₁ ∪ I₂ := (Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    have hbdd₁ := (isCompact_Icc.image_of_continuousOn (hω.mono hI₁_sub)).bddAbove
    have hbdd₂ := (isCompact_Icc.image_of_continuousOn (hω.mono hI₂_sub)).bddAbove
    have hsup_eq : sSup ((Y · ω) '' I₁₂) = max (sSup ((Y · ω) '' I₁)) (sSup ((Y · ω) '' I₂)) := by
      rw [h12, image_union]
      exact csSup_union hbdd₁ ((nonempty_Icc.mpr (by linarith)).image _)
        hbdd₂ ((nonempty_Icc.mpr (by linarith)).image _)
    simp only [mem_union, mem_ofPred_eq, E₁, E₂, E₁₂, hsup_eq, le_max_iff]
  have h1 := hup a' (a' + Δ) u hI₁_sub (by dsimp [Δ]; ring) le_rfl (by linarith)
  have h2 := hup (a' + Δ) (a' + 2 * Δ) u hI₂_sub (by dsimp [Δ]; ring) le_rfl (by linarith)
  have h3 := hlo a' (a' + 2 * Δ) u hsub (by dsimp [Δ]; ring) le_rfl
  simp only [add_zero, Real.one_rpow, mul_one] at h1 h2
  linarith

end ShortIntervalComparison

end PaperLib.ProbabilityTheory

end

end
