module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Independence.InfinitePi

/-!
# Truncation Weak Convergence and Infinite Weighted Chi-Square Sums

This module develops two general $L^2$-approximation tools for weak convergence and
infinite-dimensional Gaussian quadratic forms:

1. **Billingsley truncation weak convergence (`namespace MeasureTheory`)**:
   - `MeasureTheory.tendstoInDistribution_of_truncation`: if approximating families `Y k i` converge
     in distribution along `l` to `W k` for every truncation parameter `k`, `W k` converges in
     distribution along a nontrivial filter `l'` to `Z`, and the metric tail probability
     `(P i).real {ω | δ ≤ dist (Y k i ω) (X i ω)}` becomes arbitrarily small eventually in `l'`
     and then eventually in `l`, then `X i` converges in distribution along `l` to `Z`.
   - `MeasureTheory.tendstoInDistribution_of_integral_dist_sq_tendsto` and
     `MeasureTheory.tendstoInDistribution_of_eLpNorm_sq_tendsto`: $L^2$ mean-square and `eLpNorm`
     versions via Markov's inequality.
   - `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_properSpace`: convergence in
     probability on a proper pseudometric space implies convergence in distribution along an
     arbitrary filter (without requiring countable generation of the index filter, such as
     `Finset ι`).
2. **Infinite weighted centered chi-square sums (`namespace ProbabilityTheory`)**:
   - `ProbabilityTheory.gaussianWeightedChiSqSum`: the $L^2$ series
     `∑' i : ι, w i * ((ω i) ^ 2 - 1)` on the uncountable product probability space
     `Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1` for an arbitrary index type `ι : Type*`.
   - Zero mean, exact second moment `2 * ∑' i, w i ^ 2`, $L^2$ convergence of finite partial sums,
     convergence in distribution of finite partial sums along `atTop : Filter (Finset ι)`, and
     agreement with finite sums for finitely supported or finite-type weights.
3. **Concrete witnesses**:
   - `ProbabilityTheory.gaussianWeightedChiSqSum_geom_witness`: geometric weights `w n = 2⁻¹ ^ n`
     yield mean `0` and second moment `8 / 3`.
   - `ProbabilityTheory.not_summable_sq_divergent_gaussianChiSq_witness`: unit weights `w n = 1`
     fail $\ell^2$ summability with diverging partial-sum variance `2 * N`.

## Main declarations

* `MeasureTheory.tendstoInDistribution_of_truncation`,
  `MeasureTheory.tendstoInDistribution_of_integral_dist_sq_tendsto`,
  `MeasureTheory.tendstoInDistribution_of_eLpNorm_sq_tendsto`,
  `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_properSpace`.
* `ProbabilityTheory.memLp_two_centeredGaussianSq`,
  `ProbabilityTheory.gaussianWeightedChiSqSum`,
  `ProbabilityTheory.gaussianWeightedChiSqSum_def`,
  `ProbabilityTheory.memLp_two_gaussianWeightedChiSqSum`,
  `ProbabilityTheory.integral_gaussianWeightedChiSqSum`,
  `ProbabilityTheory.integral_gaussianWeightedChiSqSum_sq`,
  `ProbabilityTheory.tendsto_finset_sum_gaussianWeightedChiSqSum_L2`,
  `ProbabilityTheory.integral_finset_sum_sub_gaussianWeightedChiSqSum_sq`,
  `ProbabilityTheory.tendstoInDistribution_finset_sum_gaussianWeightedChiSqSum`,
  `ProbabilityTheory.gaussianWeightedChiSqSum_trunc`,
  `ProbabilityTheory.gaussianWeightedChiSqSum_fintype`.
* `ProbabilityTheory.gaussianWeightedChiSqSum_geom_witness`,
  `ProbabilityTheory.not_summable_sq_divergent_gaussianChiSq_witness`.

## References

* Saparya Suresh, Sudheesh K. Kattumannil, Sujit Ghosh, *A new categorical correlation measure*,
  arXiv:2610.34932 (2026) (source licensed under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal Topology

/-! ### Part 1: Billingsley Truncation Weak Convergence and Proper-Space Transfer -/

namespace MeasureTheory

section Truncation

variable {ι κ E Ω' : Type*} {Ω : ι → Type*} {Ω'' : κ → Type*}
  [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [∀ k, MeasurableSpace (Ω'' k)] {P'' : (k : κ) → Measure (Ω'' k)}
  [∀ k, IsProbabilityMeasure (P'' k)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {l : Filter ι} {l' : Filter κ}
  {Y : κ → (i : ι) → Ω i → E} {X : (i : ι) → Ω i → E}
  {W : (k : κ) → Ω'' k → E} {Z : Ω' → E}

/-- **Billingsley truncation weak convergence**: if approximating random variables `Y k i` converge
in distribution along a countably generated filter `l` to `W k` for every `k`, `W k` converges in
distribution along a nontrivial filter `l'` to `Z`, and the metric approximation errors
`dist (Y k i ω) (X i ω)` vanish in probability under the iterated limit `l'` then `l`, then `X i`
converges in distribution along `l` to `Z`. -/
theorem tendstoInDistribution_of_truncation [l.IsCountablyGenerated] [l'.NeBot]
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hYW : ∀ k, TendstoInDistribution (Y k) l (W k) P (P'' k))
    (hWZ : TendstoInDistribution W l' Z P'' P')
    (hclose : ∀ δ > 0, ∀ η > 0,
      ∀ᶠ k in l', ∀ᶠ i in l, (P i).real {ω | δ ≤ dist (Y k i ω) (X i ω)} < η) :
    TendstoInDistribution X l Z P P' := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact tendstoInDistribution_of_isEmpty
  · obtain ⟨x₀⟩ := hE
    refine ⟨hX, hWZ.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
    rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    have hF_cont : Continuous F := hF_lip.continuous
    have hM_nonneg : 0 ≤ M := (dist_nonneg (x := F x₀) (y := F x₀)).trans (hF_bdd x₀ x₀)
    let F_bcf : E →ᵇ ℝ :=
      { toFun := F
        continuous_toFun := hF_cont
        map_bounded' := ⟨M, hF_bdd⟩ }
    have hWZ_int : Tendsto (fun k ↦ ∫ x, F x ∂((P'' k).map (W k))) l'
        (𝓝 (∫ x, F x ∂(P'.map Z))) := by
      simpa only [Measure.coe_toProbabilityMeasure, BoundedContinuousFunction.coe_mk, F_bcf] using
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWZ.tendsto F_bcf
    rw [Metric.tendsto_nhds]
    intro ε hε
    let L₁ : ℝ := max (L : ℝ) 1
    have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := ε / (4 * L₁)
    let η : ℝ := ε / (4 * (M + 1))
    have hδ_pos : 0 < δ := by positivity
    have hη_pos : 0 < η := by positivity
    have hk_ev : ∀ᶠ k in l',
        |∫ x, F x ∂((P'' k).map (W k)) - ∫ x, F x ∂(P'.map Z)| < ε / 4 ∧
          ∀ᶠ i in l, (P i).real {ω | δ ≤ dist (Y k i ω) (X i ω)} < η :=
      (Metric.tendsto_nhds.mp hWZ_int (ε / 4) (by positivity)).and
        (hclose δ hδ_pos η hη_pos)
    obtain ⟨k, hk_W, hk_close⟩ := hk_ev.exists
    have hYW_int : Tendsto (fun i ↦ ∫ x, F x ∂((P i).map (Y k i))) l
        (𝓝 (∫ x, F x ∂((P'' k).map (W k)))) := by
      simpa only [Measure.coe_toProbabilityMeasure, BoundedContinuousFunction.coe_mk, F_bcf] using
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hYW k).tendsto F_bcf
    have hi_YW : ∀ᶠ i in l,
        |∫ x, F x ∂((P i).map (Y k i)) - ∫ x, F x ∂((P'' k).map (W k))| < ε / 4 :=
      Metric.tendsto_nhds.mp hYW_int (ε / 4) (by positivity)
    filter_upwards [hk_close, hi_YW] with i hi_close hi_YW_lt
    have hY_meas : AEMeasurable (Y k i) (P i) := (hYW k).forall_aemeasurable i
    have h_int {V : Ω i → E} (hV : AEMeasurable V (P i)) :
        Integrable (fun ω ↦ F (V ω)) (P i) :=
      Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hV).aestronglyMeasurable
        (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
          simp only [Real.norm_eq_abs]
          linarith [Real.dist_eq (F (V ω)) (F x₀) ▸ hF_bdd (V ω) x₀,
            abs_sub_abs_le_abs_sub (F (V ω)) (F x₀)])
    have h_int_diff : Integrable (fun ω ↦ |F (X i ω) - F (Y k i ω)|) (P i) :=
      ((h_int (hX i)).sub (h_int hY_meas)).norm
    have hS_meas : NullMeasurableSet {ω | dist (Y k i ω) (X i ω) < δ} (P i) :=
      nullMeasurableSet_lt
        (continuous_dist.measurable.comp_aemeasurable (hY_meas.prodMk (hX i)))
        aemeasurable_const
    have h_diff_XY :
        |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂((P i).map (Y k i))| ≤ ε / 2 := by
      rw [integral_map (hX i) hF_cont.aestronglyMeasurable,
        integral_map hY_meas hF_cont.aestronglyMeasurable,
        ← integral_sub (h_int (hX i)) (h_int hY_meas), ← Real.norm_eq_abs]
      calc
        ‖∫ ω, F (X i ω) - F (Y k i ω) ∂(P i)‖
            ≤ ∫ ω, |F (X i ω) - F (Y k i ω)| ∂(P i) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ F (X i ω) - F (Y k i ω))
        _ = (∫ ω in {ω | dist (Y k i ω) (X i ω) < δ}, |F (X i ω) - F (Y k i ω)| ∂(P i)) +
              ∫ ω in {ω | δ ≤ dist (Y k i ω) (X i ω)}, |F (X i ω) - F (Y k i ω)| ∂(P i) := by
          rw [show {ω | δ ≤ dist (Y k i ω) (X i ω)} = {ω | dist (Y k i ω) (X i ω) < δ}ᶜ by
            ext ω; simp [not_lt]]
          exact (integral_add_compl₀ hS_meas h_int_diff).symm
        _ ≤ (∫ _ in {ω | dist (Y k i ω) (X i ω) < δ}, (ε / 4) ∂(P i)) +
              ∫ _ in {ω | δ ≤ dist (Y k i ω) (X i ω)}, M ∂(P i) := by
          refine add_le_add
            (setIntegral_mono_on₀ h_int_diff.integrableOn integrableOn_const hS_meas
              fun ω hω ↦ ?_)
            (setIntegral_mono h_int_diff.integrableOn integrableOn_const fun ω ↦ ?_)
          · calc
              |F (X i ω) - F (Y k i ω)| = dist (F (X i ω)) (F (Y k i ω)) :=
                (Real.dist_eq _ _).symm
              _ ≤ (L : ℝ) * dist (X i ω) (Y k i ω) := hF_lip.dist_le_mul _ _
              _ = (L : ℝ) * dist (Y k i ω) (X i ω) := by rw [dist_comm]
              _ ≤ L₁ * δ := mul_le_mul (le_max_left _ _) hω.le dist_nonneg hL₁_pos.le
              _ = ε / 4 := by dsimp [δ]; field_simp [hL₁_pos.ne']
          · simpa only [Real.dist_eq] using hF_bdd (X i ω) (Y k i ω)
        _ = (ε / 4) * (P i).real {ω | dist (Y k i ω) (X i ω) < δ} +
              M * (P i).real {ω | δ ≤ dist (Y k i ω) (X i ω)} := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, smul_eq_mul]
          ring
        _ ≤ ε / 4 + M * η := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hi_close.le hM_nonneg)
          exact mul_le_of_le_one_right (by positivity) measureReal_le_one
        _ ≤ ε / 4 + ε / 4 := by
          refine add_le_add le_rfl ?_
          calc
            M * η ≤ (M + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
            _ = ε / 4 := by dsimp [η]; field_simp
        _ = ε / 2 := by ring
    simp only [Real.dist_eq] at hk_W hi_YW_lt ⊢
    simp only [Measure.coe_toProbabilityMeasure]
    have h_tri1 := abs_sub_le (∫ x, F x ∂((P i).map (X i)))
      (∫ x, F x ∂((P i).map (Y k i))) (∫ x, F x ∂(P'.map Z))
    have h_tri2 := abs_sub_le (∫ x, F x ∂((P i).map (Y k i)))
      (∫ x, F x ∂((P'' k).map (W k))) (∫ x, F x ∂(P'.map Z))
    linarith

/-- **$L^2$ truncation weak convergence (mean-square form)**: if `Y k i` converges in distribution
along a countably generated filter `l` to `W k`, `W k` converges in distribution along a
nontrivial filter `l'` to `Z`, and the mean-square errors `∫ ω, dist (Y k i ω) (X i ω) ^ 2 ∂(P i)`
vanish under the iterated limit `l'` then `l`, then `X i` converges in distribution along `l` to
`Z`. -/
theorem tendstoInDistribution_of_integral_dist_sq_tendsto [l.IsCountablyGenerated] [l'.NeBot]
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hYW : ∀ k, TendstoInDistribution (Y k) l (W k) P (P'' k))
    (hWZ : TendstoInDistribution W l' Z P'' P')
    (hint : ∀ k i, Integrable (fun ω ↦ dist (Y k i ω) (X i ω) ^ 2) (P i))
    (hL2 : ∀ ε > 0, ∀ᶠ k in l', ∀ᶠ i in l, ∫ ω, dist (Y k i ω) (X i ω) ^ 2 ∂(P i) < ε) :
    TendstoInDistribution X l Z P P' := by
  refine tendstoInDistribution_of_truncation hX hYW hWZ fun δ hδ η hη ↦ ?_
  filter_upwards [hL2 (δ ^ 2 * η) (by positivity)] with k hk
  filter_upwards [hk] with i hi
  have h_markov : δ ^ 2 * (P i).real {ω | δ ^ 2 ≤ dist (Y k i ω) (X i ω) ^ 2} ≤
      ∫ ω, dist (Y k i ω) (X i ω) ^ 2 ∂(P i) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) (hint k i) (δ ^ 2)
  have h_sub : {ω | δ ≤ dist (Y k i ω) (X i ω)} ⊆ {ω | δ ^ 2 ≤ dist (Y k i ω) (X i ω) ^ 2} :=
    fun ω hω ↦ pow_le_pow_left₀ hδ.le hω 2
  have h_mul : δ ^ 2 * (P i).real {ω | δ ≤ dist (Y k i ω) (X i ω)} < δ ^ 2 * η :=
    (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P i) h_sub) (sq_nonneg δ)).trans_lt
      (h_markov.trans_lt hi)
  exact lt_of_mul_lt_mul_left h_mul (sq_nonneg δ)

end Truncation

section TruncationELpNorm

variable {ι κ E Ω' : Type*} {Ω : ι → Type*} {Ω'' : κ → Type*}
  [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [∀ k, MeasurableSpace (Ω'' k)] {P'' : (k : κ) → Measure (Ω'' k)}
  [∀ k, IsProbabilityMeasure (P'' k)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {l : Filter ι} {l' : Filter κ}
  {Y : κ → (i : ι) → Ω i → E} {X : (i : ι) → Ω i → E}
  {W : (k : κ) → Ω'' k → E} {Z : Ω' → E}

/-- **$L^2$ truncation weak convergence (`eLpNorm` form)**: if `Y k i` converges in distribution
along a countably generated filter `l` to `W k`, `W k` converges in distribution along a
nontrivial filter `l'` to `Z`, and the squared $L^2$ seminorms
`eLpNorm (fun ω ↦ Y k i ω - X i ω) 2 (P i) ^ 2` vanish under the iterated limit `l'` then `l`,
then `X i` converges in distribution along `l` to `Z`. -/
theorem tendstoInDistribution_of_eLpNorm_sq_tendsto [l.IsCountablyGenerated] [l'.NeBot]
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hYW : ∀ k, TendstoInDistribution (Y k) l (W k) P (P'' k))
    (hWZ : TendstoInDistribution W l' Z P'' P')
    (hL2 : ∀ ε > 0, ∀ᶠ k in l', ∀ᶠ i in l,
      eLpNorm (fun ω ↦ Y k i ω - X i ω) 2 (P i) ^ 2 < ENNReal.ofReal ε) :
    TendstoInDistribution X l Z P P' := by
  refine tendstoInDistribution_of_truncation hX hYW hWZ fun δ hδ η hη ↦ ?_
  filter_upwards [hL2 (δ ^ 2 * η) (by positivity)] with k hk
  filter_upwards [hk] with i hi
  have h_markov := mul_meas_ge_le_pow_eLpNorm' (p := (2 : ℝ≥0∞)) (μ := P i)
    (f := fun ω ↦ Y k i ω - X i ω) two_ne_zero (by norm_num) (ENNReal.ofReal δ)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h_markov
  have h_eq : {ω | ENNReal.ofReal δ ≤ ‖Y k i ω - X i ω‖ₑ} =
      {ω | δ ≤ dist (Y k i ω) (X i ω)} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, dist_eq_norm, ← eNorm_norm, Real.eNorm_eq_ofReal_abs,
      abs_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  rw [h_eq] at h_markov
  have h_lt : (ENNReal.ofReal δ) ^ 2 * (P i) {ω | δ ≤ dist (Y k i ω) (X i ω)} <
      ENNReal.ofReal (δ ^ 2 * η) := h_markov.trans_lt hi
  rw [← ENNReal.ofReal_pow hδ.le, ENNReal.ofReal_mul (sq_nonneg δ)] at h_lt
  have h_meas_lt : (P i) {ω | δ ≤ dist (Y k i ω) (X i ω)} < ENNReal.ofReal η := by
    by_contra! hle
    have hmul : ENNReal.ofReal (δ ^ 2) * ENNReal.ofReal η ≤
        ENNReal.ofReal (δ ^ 2) * (P i) {ω | δ ≤ dist (Y k i ω) (X i ω)} :=
      mul_le_mul_right hle _
    exact h_lt.not_ge hmul
  rw [measureReal_def]
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
    h_meas_lt).trans_eq (ENNReal.toReal_ofReal hη.le)

end TruncationELpNorm

section ProperSpaceInMeasure

variable {ι E Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [PseudoMetricSpace E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {l : Filter ι} {Y : ι → Ω → E} {Z : Ω → E}

/-- **Convergence in measure implies convergence in distribution along any filter on a proper
space**: when `E` is a proper pseudometric space (for instance `ℝ` or `EuclideanSpace ℝ (Fin d)`),
`TendstoInMeasure P Y l Z` implies `TendstoInDistribution Y l Z (fun _ ↦ P) P` without requiring
`l` to be countably generated or nontrivial (covering in particular `atTop : Filter (Finset α)` for
arbitrary uncountable `α`). -/
theorem tendstoInDistribution_of_tendstoInMeasure_properSpace
    (hY : ∀ i, AEMeasurable (Y i) P) (hZ : AEMeasurable Z P) (h_meas : TendstoInMeasure P Y l Z) :
    TendstoInDistribution Y l Z (fun _ ↦ P) P := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact tendstoInDistribution_of_isEmpty
  · obtain ⟨x₀⟩ := hE
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY hZ).mpr fun f ↦ ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := 2 * ‖f‖ + 1
    have hC_pos : 0 < C := by positivity
    have hf_diff_le (x y : E) : |f x - f y| ≤ C := by
      have hx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
      have hy : |f y| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y
      have hsub : |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      linarith
    let Z' : Ω → E := hZ.mk Z
    have hZZ' : Z =ᵐ[P] Z' := hZ.ae_eq_mk
    have hZ'_meas : Measurable Z' := hZ.measurable_mk
    have h_dist_meas : Measurable (fun ω ↦ dist (Z' ω) x₀) :=
      (continuous_id.dist continuous_const).measurable.comp hZ'_meas
    let A : ℕ → Set Ω := fun n ↦ {ω | dist (Z' ω) x₀ ≤ (n : ℝ)}
    have hA_meas (n : ℕ) : MeasurableSet (A n) := h_dist_meas measurableSet_Iic
    have hA_mono : Monotone A := fun m n hmn ω hω ↦ by
      change dist (Z' ω) x₀ ≤ (n : ℝ)
      exact le_trans hω (Nat.cast_le.mpr hmn)
    have hA_union : ⋃ n : ℕ, A n = Set.univ := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, A]
      exact exists_nat_ge (dist (Z' ω) x₀)
    have hA_tendsto : Tendsto (fun n : ℕ ↦ P (A n)) atTop (𝓝 1) := by
      rw [← measure_univ (μ := P), ← hA_union]
      exact tendsto_measure_iUnion_atTop hA_mono
    have hAc_tendsto : Tendsto (fun n : ℕ ↦ P.real (A n)ᶜ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ P.real (A n)) atTop (𝓝 1) := by
        simpa only [measureReal_def, ENNReal.toReal_one, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hA_tendsto
      have h2 : (fun n : ℕ ↦ P.real (A n)ᶜ) = fun n ↦ 1 - P.real (A n) := by
        ext n
        rw [measureReal_compl (hA_meas n), probReal_univ]
      rw [h2]
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp hAc_tendsto (ε / (4 * C)) (by positivity)).exists
    have hK_lt : P.real (A K)ᶜ < ε / (4 * C) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hK
    have h_ucont : UniformContinuousOn f (Metric.closedBall x₀ ((K : ℝ) + 1)) :=
      (isCompact_closedBall x₀ ((K : ℝ) + 1)).uniformContinuousOn_of_continuous
        f.continuous.continuousOn
    obtain ⟨δ', hδ'_pos, hδ'⟩ :=
      Metric.uniformContinuousOn_iff.mp h_ucont (ε / 4) (by positivity)
    let δ : ℝ := min δ' 1
    have hδ_pos : 0 < δ := lt_min hδ'_pos zero_lt_one
    have hi_meas : ∀ᶠ i in l, P.real {ω | δ ≤ dist (Y i ω) (Z ω)} < ε / (4 * C) :=
      Metric.tendsto_nhds.mp ((tendstoInMeasure_iff_measureReal_dist.mp h_meas) δ hδ_pos)
        (ε / (4 * C)) (by positivity) |>.mono fun i hi ↦ by
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hi
    filter_upwards [hi_meas] with i hi_lt
    let Y' : Ω → E := (hY i).mk (Y i)
    have hYY' : Y i =ᵐ[P] Y' := (hY i).ae_eq_mk
    have hY'_meas : Measurable Y' := (hY i).measurable_mk
    let S₁ : Set Ω := (A K)ᶜ
    let S₂ : Set Ω := {ω | δ ≤ dist (Y' ω) (Z' ω)}
    have hS₁_meas : MeasurableSet S₁ := (hA_meas K).compl
    have hS₂_meas : MeasurableSet S₂ :=
      (hY'_meas.dist hZ'_meas) measurableSet_Ici
    have hS₂_lt : P.real S₂ < ε / (4 * C) := by
      have hcongr : {ω | δ ≤ dist (Y' ω) (Z' ω)} =ᵐ[P] {ω | δ ≤ dist (Y i ω) (Z ω)} := by
        filter_upwards [hYY', hZZ'] with ω hωY hωZ
        rw [hωY, hωZ]
      rwa [show S₂ = {ω | δ ≤ dist (Y' ω) (Z' ω)} from rfl, measureReal_congr hcongr]
    have h_int_Y' : Integrable (fun ω ↦ f (Y' ω)) P :=
      Integrable.of_bound (f.continuous.measurable.comp hY'_meas).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun ω ↦ f.norm_coe_le_norm (Y' ω))
    have h_int_Z' : Integrable (fun ω ↦ f (Z' ω)) P :=
      Integrable.of_bound (f.continuous.measurable.comp hZ'_meas).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun ω ↦ f.norm_coe_le_norm (Z' ω))
    have h_int_abs : Integrable (fun ω ↦ |f (Y' ω) - f (Z' ω)|) P :=
      (h_int_Y'.sub h_int_Z').norm
    have h_int_rhs :
        Integrable (fun ω ↦ ε / 4 + S₁.indicator (fun _ ↦ C) ω + S₂.indicator (fun _ ↦ C) ω) P :=
      ((integrable_const (ε / 4)).add ((integrable_const C).indicator hS₁_meas)).add
        ((integrable_const C).indicator hS₂_meas)
    have h_pt (ω : Ω) :
        |f (Y' ω) - f (Z' ω)| ≤
          ε / 4 + S₁.indicator (fun _ ↦ C) ω + S₂.indicator (fun _ ↦ C) ω := by
      by_cases h1 : ω ∈ S₁
      · have h2_nonneg : 0 ≤ S₂.indicator (fun _ ↦ C) ω :=
          indicator_nonneg (fun _ _ ↦ hC_pos.le) _
        calc
          |f (Y' ω) - f (Z' ω)| ≤ C := hf_diff_le _ _
          _ = S₁.indicator (fun _ ↦ C) ω := (indicator_of_mem h1 (fun _ ↦ C)).symm
          _ ≤ ε / 4 + S₁.indicator (fun _ ↦ C) ω + S₂.indicator (fun _ ↦ C) ω := by
            linarith
      · by_cases h2 : ω ∈ S₂
        · have h1_nonneg : 0 ≤ S₁.indicator (fun _ ↦ C) ω :=
            indicator_nonneg (fun _ _ ↦ hC_pos.le) _
          calc
            |f (Y' ω) - f (Z' ω)| ≤ C := hf_diff_le _ _
            _ = S₂.indicator (fun _ ↦ C) ω := (indicator_of_mem h2 (fun _ ↦ C)).symm
            _ ≤ ε / 4 + S₁.indicator (fun _ ↦ C) ω + S₂.indicator (fun _ ↦ C) ω := by
              linarith
        · have hZ_ball : Z' ω ∈ Metric.closedBall x₀ ((K : ℝ) + 1) := by
            have hle : dist (Z' ω) x₀ ≤ (K : ℝ) := not_lt.mp (by simpa [S₁, A] using h1)
            exact Metric.mem_closedBall.mpr (hle.trans (by linarith))
          have hYZ_lt : dist (Y' ω) (Z' ω) < δ := not_le.mp (by simpa [S₂] using h2)
          have hY_ball : Y' ω ∈ Metric.closedBall x₀ ((K : ℝ) + 1) := by
            have hYZ_le : dist (Y' ω) (Z' ω) ≤ 1 := (hYZ_lt.trans_le (min_le_right _ _)).le
            have hZ_dist : dist (Z' ω) x₀ ≤ (K : ℝ) := not_lt.mp (by simpa [S₁, A] using h1)
            exact Metric.mem_closedBall.mpr
              ((dist_triangle (Y' ω) (Z' ω) x₀).trans (by linarith))
          have h_small : |f (Y' ω) - f (Z' ω)| < ε / 4 := by
            simpa only [Real.dist_eq] using
              hδ' (Y' ω) hY_ball (Z' ω) hZ_ball (hYZ_lt.trans_le (min_le_left _ _))
          rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, add_zero]
          exact h_small.le
    have h_eq_Y : ∫ ω, f (Y i ω) ∂P = ∫ ω, f (Y' ω) ∂P :=
      integral_congr_ae (hYY'.mono fun ω hω ↦ by dsimp only; rw [hω])
    have h_eq_Z : ∫ ω, f (Z ω) ∂P = ∫ ω, f (Z' ω) ∂P :=
      integral_congr_ae (hZZ'.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [Real.dist_eq, h_eq_Y, h_eq_Z, ← integral_sub h_int_Y' h_int_Z']
    calc
      |∫ ω, f (Y' ω) - f (Z' ω) ∂P|
          ≤ ∫ ω, |f (Y' ω) - f (Z' ω)| ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ f (Y' ω) - f (Z' ω))
      _ ≤ ∫ ω, (ε / 4 + S₁.indicator (fun _ ↦ C) ω + S₂.indicator (fun _ ↦ C) ω) ∂P :=
        integral_mono h_int_abs h_int_rhs h_pt
      _ = ε / 4 + C * P.real S₁ + C * P.real S₂ := by
        rw [integral_add (f := fun ω ↦ ε / 4 + S₁.indicator (fun _ ↦ C) ω)
          (g := S₂.indicator (fun _ ↦ C))
          ((integrable_const (ε / 4)).add ((integrable_const C).indicator hS₁_meas))
          ((integrable_const C).indicator hS₂_meas),
          integral_add (f := fun _ ↦ ε / 4) (g := S₁.indicator (fun _ ↦ C))
          (integrable_const (ε / 4)) ((integrable_const C).indicator hS₁_meas),
          integral_const, probReal_univ, one_smul,
          integral_indicator_const C hS₁_meas, integral_indicator_const C hS₂_meas,
          smul_eq_mul, smul_eq_mul]
        ring
      _ < ε / 4 + C * (ε / (4 * C)) + C * (ε / (4 * C)) := by
        gcongr
      _ = 3 * ε / 4 := by field_simp; ring
      _ < ε := by linarith

end ProperSpaceInMeasure

end MeasureTheory

/-! ### Part 2: Infinite Weighted Centered Chi-Square Sums -/

namespace ProbabilityTheory

section CenteredGaussianSq

variable {ι : Type*}

private def centeredGaussianSq (i : ι) (ω : ι → ℝ) : ℝ := (ω i) ^ 2 - 1

private lemma hasLaw_eval_sq_chiSquaredOne (i : ι) :
    HasLaw (fun ω : ι → ℝ ↦ (ω i) ^ 2) (TauCeti.Probability.chiSquaredMeasure 1)
      (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) := by
  have hev : HasLaw (fun ω : ι → ℝ ↦ ω i) (gaussianReal (0 : ℝ) 1)
      (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ι ↦ gaussianReal (0 : ℝ) 1) i).map_eq⟩
  have hsq : HasLaw (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.chiSquaredMeasure 1)
      (gaussianReal (0 : ℝ) 1) :=
    ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_sq⟩
  simpa only [Function.comp_def] using hsq.comp hev

/-- Each centered squared coordinate `ω ↦ (ω i) ^ 2 - 1` belongs to `L²` under the infinite
product standard Gaussian measure `Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1`, for an
arbitrary index type `ι`. -/
theorem memLp_two_centeredGaussianSq (i : ι) :
    MemLp (fun ω : ι → ℝ ↦ (ω i) ^ 2 - 1) 2
      (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) := by
  have hint_rpow : Integrable (fun x : ℝ ↦ x ^ (2 : ℝ))
      (TauCeti.Probability.chiSquaredMeasure 1) :=
    (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff zero_lt_one 2).mpr (by norm_num)
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) := by
    refine hint_rpow.congr ?_
    filter_upwards [TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1] with x hx
    simp
  have hmem_id : MemLp id 2 (TauCeti.Probability.chiSquaredMeasure 1) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint_sq
  rw [← (hasLaw_eval_sq_chiSquaredOne i).map_eq] at hmem_id
  have hmem_sq : MemLp (fun ω : ι → ℝ ↦ (ω i) ^ 2) 2
      (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      ((measurable_pi_apply i).pow_const 2).aemeasurable).mp hmem_id
  exact hmem_sq.sub (memLp_const 1)

private lemma integral_centeredGaussianSq (i : ι) :
    ∫ ω : ι → ℝ, centeredGaussianSq i ω
      ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) = 0 := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have h_int_sq : Integrable (fun ω : ι → ℝ ↦ (ω i) ^ 2) P :=
    ((memLp_two_centeredGaussianSq i).add (memLp_const 1)).integrable one_le_two |>.congr
      (ae_of_all _ fun ω ↦ by simp)
  have h_sq_eq : ∫ ω : ι → ℝ, (ω i) ^ 2 ∂P = 1 := by
    have hmap : ∫ ω : ι → ℝ, (ω i) ^ 2 ∂P =
        ∫ x : ℝ, x ∂(P.map fun ω : ι → ℝ ↦ (ω i) ^ 2) :=
      (integral_map (φ := fun ω : ι → ℝ ↦ (ω i) ^ 2) (f := fun x : ℝ ↦ x)
        ((measurable_pi_apply i).pow_const 2).aemeasurable aestronglyMeasurable_id).symm
    rw [hmap, (hasLaw_eval_sq_chiSquaredOne i).map_eq,
      TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one]
  calc
    ∫ ω : ι → ℝ, centeredGaussianSq i ω ∂P
        = (∫ ω : ι → ℝ, (ω i) ^ 2 ∂P) - ∫ _ : ι → ℝ, (1 : ℝ) ∂P :=
      integral_sub h_int_sq (integrable_const 1)
    _ = 1 - 1 := by rw [h_sq_eq, integral_const, probReal_univ, one_smul]
    _ = 0 := sub_self 1

private lemma integral_centeredGaussianSq_sq (i : ι) :
    ∫ ω : ι → ℝ, centeredGaussianSq i ω ^ 2
      ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) = 2 := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hvar : Var[id; TauCeti.Probability.chiSquaredMeasure 1] = 2 := by
    simpa only [mul_one] using TauCeti.Probability.variance_id_chiSquaredMeasure zero_le_one
  rw [variance_eq_integral aemeasurable_id] at hvar
  have hmean : ∫ x : ℝ, x ∂(TauCeti.Probability.chiSquaredMeasure 1) = 1 :=
    TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one
  change ∫ x : ℝ, (x - ∫ y : ℝ, y ∂(TauCeti.Probability.chiSquaredMeasure 1)) ^ 2
    ∂(TauCeti.Probability.chiSquaredMeasure 1) = 2 at hvar
  rw [hmean] at hvar
  have hmap : ∫ ω : ι → ℝ, ((ω i) ^ 2 - 1) ^ 2 ∂P =
      ∫ x : ℝ, (x - 1) ^ 2 ∂(P.map fun ω : ι → ℝ ↦ (ω i) ^ 2) :=
    (integral_map (φ := fun ω : ι → ℝ ↦ (ω i) ^ 2) (f := fun x : ℝ ↦ (x - 1) ^ 2)
      ((measurable_pi_apply i).pow_const 2).aemeasurable
      ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable).symm
  rw [show centeredGaussianSq i = fun ω ↦ (ω i) ^ 2 - 1 from rfl, hmap,
    (hasLaw_eval_sq_chiSquaredOne i).map_eq]
  exact hvar

private lemma integral_centeredGaussianSq_mul_ne {i j : ι} (hij : i ≠ j) :
    ∫ ω : ι → ℝ, centeredGaussianSq i ω * centeredGaussianSq j ω
      ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) = 0 := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hindep_eval : iIndepFun (fun k (ω : ι → ℝ) ↦ ω k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hindep_sq : IndepFun (centeredGaussianSq i) (centeredGaussianSq j) P :=
    (hindep_eval.indepFun hij).comp (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2 - 1)
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2 - 1)
  rw [hindep_sq.integral_fun_mul_eq_mul_integral
    ((memLp_two_centeredGaussianSq i).aestronglyMeasurable)
    ((memLp_two_centeredGaussianSq j).aestronglyMeasurable)]
  change (∫ ω, centeredGaussianSq i ω ∂P) * (∫ ω, centeredGaussianSq j ω ∂P) = 0
  rw [integral_centeredGaussianSq i, zero_mul]

private noncomputable def weightedChiSqTerm (w : ι → ℝ) (i : ι) :
    Lp ℝ 2 (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) :=
  ((memLp_two_centeredGaussianSq i).const_mul (w i)).toLp (fun ω ↦ w i * ((ω i) ^ 2 - 1))

private lemma weightedChiSqTerm_ae (w : ι → ℝ) (i : ι) :
    (weightedChiSqTerm w i : (ι → ℝ) → ℝ) =ᵐ[Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1]
      fun ω ↦ w i * ((ω i) ^ 2 - 1) :=
  ((memLp_two_centeredGaussianSq i).const_mul (w i)).coeFn_toLp

private lemma inner_weightedChiSqTerm_ne (w : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ⟪weightedChiSqTerm w i, weightedChiSqTerm w j⟫_ℝ = 0 := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  rw [L2.inner_def]
  have hcongr : (fun ω ↦ ⟪(weightedChiSqTerm w i : (ι → ℝ) → ℝ) ω,
      (weightedChiSqTerm w j : (ι → ℝ) → ℝ) ω⟫_ℝ) =ᵐ[P]
      fun ω ↦ (w i * w j) * (centeredGaussianSq i ω * centeredGaussianSq j ω) := by
    filter_upwards [weightedChiSqTerm_ae w i, weightedChiSqTerm_ae w j] with ω hi hj
    rw [hi, hj, RCLike.inner_apply, conj_trivial]
    dsimp [centeredGaussianSq]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, integral_centeredGaussianSq_mul_ne hij,
    mul_zero]

private lemma norm_sq_weightedChiSqTerm (w : ι → ℝ) (i : ι) :
    ‖weightedChiSqTerm w i‖ ^ 2 = 2 * w i ^ 2 := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  rw [weightedChiSqTerm, MemLp.norm_toLp_sq]
  have hcongr : (fun ω : ι → ℝ ↦ ‖w i * ((ω i) ^ 2 - 1)‖ ^ 2) =
      fun ω ↦ w i ^ 2 * centeredGaussianSq i ω ^ 2 := by
    ext ω
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    rfl
  rw [hcongr, integral_const_mul, integral_centeredGaussianSq_sq i]
  ring

private lemma finset_sum_norm_sq_weightedChiSqTerm (w : ι → ℝ) (s : Finset ι) :
    ‖∑ i ∈ s, weightedChiSqTerm w i‖ ^ 2 = 2 * ∑ i ∈ s, w i ^ 2 := by
  have horth : Pairwise fun i j ↦ ⟪weightedChiSqTerm w i, weightedChiSqTerm w j⟫_ℝ = 0 :=
    fun _ _ hij ↦ inner_weightedChiSqTerm_ne w hij
  rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise s)]
  simp_rw [norm_sq_weightedChiSqTerm]
  rw [Finset.mul_sum]

private lemma summable_weightedChiSqTerm {w : ι → ℝ} (hw : Summable (fun i ↦ w i ^ 2)) :
    Summable (weightedChiSqTerm w) := by
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 hw (ε ^ 2 / 2) (by positivity)
  refine ⟨s₀, fun t hdisj ↦ ?_⟩
  have ht_nonneg : 0 ≤ ∑ i ∈ t, w i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ht_lt : ∑ i ∈ t, w i ^ 2 < ε ^ 2 / 2 := by
    simpa only [Real.norm_of_nonneg ht_nonneg] using hs₀ t hdisj
  have hsq_lt : ‖∑ i ∈ t, weightedChiSqTerm w i‖ ^ 2 < ε ^ 2 := by
    rw [finset_sum_norm_sq_weightedChiSqTerm]
    linarith
  nlinarith [norm_nonneg (∑ i ∈ t, weightedChiSqTerm w i)]

end CenteredGaussianSq

section WeightedChiSqSum

variable {ι : Type*}

/-- The $L^2$ infinite weighted centered chi-square sum `∑' i : ι, w i * ((ω i) ^ 2 - 1)` on the
product standard Gaussian space `Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1`, defined as the
function representative of the unconditional `Lp` series `∑' i, weightedChiSqTerm w i`. When
`∑ i, w i ^ 2` diverges, the `tsum` defaults to `0`; all limit theorems below require
`Summable (fun i ↦ w i ^ 2)`. -/
noncomputable def gaussianWeightedChiSqSum (w : ι → ℝ) : (ι → ℝ) → ℝ :=
  ⇑(∑' i : ι, weightedChiSqTerm w i)

/-- Definitional formula for `gaussianWeightedChiSqSum w` as the function representative of the
`Lp` series of `w i * ((ω i) ^ 2 - 1)`. -/
theorem gaussianWeightedChiSqSum_def (w : ι → ℝ) :
    gaussianWeightedChiSqSum w =
      ⇑(∑' i : ι, ((memLp_two_centeredGaussianSq i).const_mul (w i)).toLp
        (fun ω ↦ w i * ((ω i) ^ 2 - 1))) := by
  rw [gaussianWeightedChiSqSum]
  rfl

/-- For every weight function `w : ι → ℝ`, `gaussianWeightedChiSqSum w` belongs to
`L²(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1)`. -/
theorem memLp_two_gaussianWeightedChiSqSum (w : ι → ℝ) :
    MemLp (gaussianWeightedChiSqSum w) 2
      (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) :=
  Lp.memLp _

/-- Under `Summable (fun i ↦ w i ^ 2)`, the infinite weighted centered chi-square sum has mean
zero. -/
theorem integral_gaussianWeightedChiSqSum {w : ι → ℝ} (hw : Summable (fun i ↦ w i ^ 2)) :
    ∫ ω : ι → ℝ, gaussianWeightedChiSqSum w ω
      ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) = 0 := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hone_ae : (oneLp : (ι → ℝ) → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  have h_inner_eq (f : Lp ℝ 2 P) : ⟪oneLp, f⟫_ℝ = ∫ ω, (f : (ι → ℝ) → ℝ) ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae (hone_ae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω, RCLike.inner_apply, conj_trivial, mul_one]
  have hsum : HasSum (weightedChiSqTerm w) (∑' i : ι, weightedChiSqTerm w i) :=
    (summable_weightedChiSqTerm hw).hasSum
  have h_inner_sum : HasSum (fun i : ι ↦ ⟪oneLp, weightedChiSqTerm w i⟫_ℝ)
      ⟪oneLp, ∑' i : ι, weightedChiSqTerm w i⟫_ℝ :=
    hsum.mapL (innerSL ℝ oneLp)
  have h_term_zero (i : ι) : ⟪oneLp, weightedChiSqTerm w i⟫_ℝ = 0 := by
    rw [h_inner_eq]
    have hcongr : (weightedChiSqTerm w i : (ι → ℝ) → ℝ) =ᵐ[P]
        fun ω ↦ w i * centeredGaussianSq i ω := weightedChiSqTerm_ae w i
    rw [integral_congr_ae hcongr, integral_const_mul, integral_centeredGaussianSq i, mul_zero]
  have h_zero : HasSum (fun _ : ι ↦ (0 : ℝ)) 0 := hasSum_zero
  simp_rw [h_term_zero] at h_inner_sum
  rw [gaussianWeightedChiSqSum, ← h_inner_eq]
  exact h_inner_sum.unique h_zero

/-- Under `Summable (fun i ↦ w i ^ 2)`, the infinite weighted centered chi-square sum has second
moment `2 * ∑' i, w i ^ 2`. -/
theorem integral_gaussianWeightedChiSqSum_sq {w : ι → ℝ} (hw : Summable (fun i ↦ w i ^ 2)) :
    ∫ ω : ι → ℝ, gaussianWeightedChiSqSum w ω ^ 2
      ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) = 2 * ∑' i : ι, w i ^ 2 := by
  let U : Lp ℝ 2 (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) :=
    ∑' i : ι, weightedChiSqTerm w i
  have hU_sq : ∫ ω : ι → ℝ, gaussianWeightedChiSqSum w ω ^ 2
      ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) = ‖U‖ ^ 2 := by
    simpa only [gaussianWeightedChiSqSum, Real.norm_eq_abs, sq_abs] using
      Lp.integral_norm_sq_eq_norm_sq U
  have hsum_norm : HasSum (fun i : ι ↦ ‖weightedChiSqTerm w i‖ ^ 2) (‖U‖ ^ 2) :=
    TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
      (fun _ _ hij ↦ inner_weightedChiSqTerm_ne w hij)
      (summable_weightedChiSqTerm hw).hasSum
  have hsum_rhs : HasSum (fun i : ι ↦ 2 * w i ^ 2) (2 * ∑' i : ι, w i ^ 2) :=
    hw.hasSum.mul_left 2
  simp_rw [norm_sq_weightedChiSqTerm] at hsum_norm
  rw [hU_sq]
  exact hsum_norm.unique hsum_rhs

/-- Finite partial sums `∑ i ∈ s, w i * ((ω i) ^ 2 - 1)` converge in `L²` to
`gaussianWeightedChiSqSum w` along `atTop : Filter (Finset ι)` for an arbitrary index type `ι`. -/
theorem tendsto_finset_sum_gaussianWeightedChiSqSum_L2 {w : ι → ℝ}
    (hw : Summable (fun i ↦ w i ^ 2)) :
    Tendsto (fun s : Finset ι ↦
      ∫ ω : ι → ℝ, (∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) ^ 2
        ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1))
      atTop (𝓝 0) := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  let U : Lp ℝ 2 P := ∑' i : ι, weightedChiSqTerm w i
  have hcongr (s : Finset ι) :
      ∫ ω : ι → ℝ, (∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) ^ 2 ∂P =
        ‖(∑ i ∈ s, weightedChiSqTerm w i) - U‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq ((∑ i ∈ s, weightedChiSqTerm w i) - U)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (∑ i ∈ s, weightedChiSqTerm w i) U,
      Lp.coeFn_finsetSum s (weightedChiSqTerm w),
      (ae_ball_iff s.countable_toSet).2 fun i _ ↦ weightedChiSqTerm_ae w i] with
        ω hsub hsum hterm
    rw [hsub, Pi.sub_apply, hsum, Finset.sum_apply, Finset.sum_congr rfl hterm]
    dsimp only [gaussianWeightedChiSqSum, U]
    rw [Real.norm_eq_abs, sq_abs]
  rw [funext hcongr]
  have hhas := (summable_weightedChiSqTerm hw).hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at hhas
  have hsub := hhas.sub (tendsto_const_nhds (x := U))
  rw [sub_self] at hsub
  simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
    hsub.norm.pow 2

/-- Finite partial sums `∑ i ∈ s, w i * ((ω i) ^ 2 - 1)` converge in distribution to
`gaussianWeightedChiSqSum w` along `atTop : Filter (Finset ι)` for an arbitrary (possibly
uncountable) index type `ι`. -/
theorem tendstoInDistribution_finset_sum_gaussianWeightedChiSqSum {w : ι → ℝ}
    (hw : Summable (fun i ↦ w i ^ 2)) :
    TendstoInDistribution (fun (s : Finset ι) (ω : ι → ℝ) ↦ ∑ i ∈ s, w i * ((ω i) ^ 2 - 1))
      atTop (gaussianWeightedChiSqSum w)
      (fun _ ↦ Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1)
      (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hY_meas (s : Finset ι) :
      AEMeasurable (fun ω : ι → ℝ ↦ ∑ i ∈ s, w i * ((ω i) ^ 2 - 1)) P :=
    (Finset.measurable_sum s fun i _ ↦
      measurable_const.mul (((measurable_pi_apply i).pow_const 2).sub_const 1)).aemeasurable
  have hZ_meas : AEMeasurable (gaussianWeightedChiSqSum w) P :=
    (memLp_two_gaussianWeightedChiSqSum w).aestronglyMeasurable.aemeasurable
  refine MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_properSpace hY_meas hZ_meas ?_
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hL2 := tendsto_finset_sum_gaussianWeightedChiSqSum_L2 hw
  have h_le (s : Finset ι) :
      P.real {ω | ε ≤ dist (∑ i ∈ s, w i * ((ω i) ^ 2 - 1)) (gaussianWeightedChiSqSum w ω)} ≤
        (∫ ω, (∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) ^ 2 ∂P) / ε ^ 2 := by
    have hint : Integrable
        (fun ω ↦ (∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) ^ 2) P := by
      have hsub_lp : MemLp
          (fun ω : ι → ℝ ↦ ∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) 2 P :=
        (memLp_finsetSum s fun i _ ↦ (memLp_two_centeredGaussianSq i).const_mul (w i)).sub
          (memLp_two_gaussianWeightedChiSqSum w)
      exact (memLp_two_iff_integrable_sq hsub_lp.aestronglyMeasurable).mp hsub_lp
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint (ε ^ 2)
    have hsub : {ω | ε ≤ dist (∑ i ∈ s, w i * ((ω i) ^ 2 - 1)) (gaussianWeightedChiSqSum w ω)} ⊆
        {ω | ε ^ 2 ≤ (∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) ^ 2} :=
      fun ω hω ↦ by
        rw [mem_ofPred_eq, Real.dist_eq] at hω
        rw [mem_ofPred_eq, ← sq_abs (∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω)]
        exact pow_le_pow_left₀ hε.le hω 2
    have hmul : ε ^ 2 *
        P.real {ω | ε ≤ dist (∑ i ∈ s, w i * ((ω i) ^ 2 - 1)) (gaussianWeightedChiSqSum w ω)} ≤
        ∫ ω, (∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) ^ 2 ∂P :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
        (sq_nonneg ε)).trans hmarkov
    exact (le_div_iff₀' (sq_pos_of_pos hε)).mpr hmul
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) h_le ?_
  simpa only [zero_div] using hL2.div_const (ε ^ 2)

/-- Truncating the weights `w` to a finite subset `s : Finset ι` produces a series agreeing almost
everywhere with the finite sum `∑ i ∈ s, w i * ((ω i) ^ 2 - 1)`. -/
theorem gaussianWeightedChiSqSum_trunc [DecidableEq ι] (w : ι → ℝ) (s : Finset ι) :
    gaussianWeightedChiSqSum (fun i ↦ if i ∈ s then w i else 0) =ᵐ[
      Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1]
      fun ω ↦ ∑ i ∈ s, w i * ((ω i) ^ 2 - 1) := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  let w' : ι → ℝ := fun i ↦ if i ∈ s then w i else 0
  have h_zero {i : ι} (hi : i ∉ s) : weightedChiSqTerm w' i = 0 := by
    rw [weightedChiSqTerm, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [((memLp_two_centeredGaussianSq i).const_mul (w' i)).coeFn_toLp] with ω hω
    rw [hω]
    simp [w', hi]
  have h_mem {i : ι} (hi : i ∈ s) : weightedChiSqTerm w' i = weightedChiSqTerm w i := by
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun ω ↦ ?_)
    simp [w', ite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim]
  have h_tsum : (∑' i : ι, weightedChiSqTerm w' i) = ∑ i ∈ s, weightedChiSqTerm w i := by
    rw [tsum_eq_sum (s := s) (fun i hi ↦ h_zero hi)]
    exact Finset.sum_congr rfl fun i hi ↦ h_mem hi
  filter_upwards [show ((∑' i : ι, weightedChiSqTerm w' i : Lp ℝ 2 P) : (ι → ℝ) → ℝ) =ᵐ[P]
      (∑ i ∈ s, weightedChiSqTerm w i : Lp ℝ 2 P) by rw [h_tsum],
    Lp.coeFn_finsetSum s (weightedChiSqTerm w),
    (ae_ball_iff s.countable_toSet).2 fun i _ ↦ weightedChiSqTerm_ae w i] with
      ω h1 h2 h3
  rw [gaussianWeightedChiSqSum, h1, h2, Finset.sum_apply]
  exact Finset.sum_congr rfl h3

/-- Exact mean-square truncation tail formula: the $L^2$ approximation error of the partial sum
over `s : Finset ι` equals `2 * ∑' i, (if i ∈ s then 0 else w i) ^ 2`. -/
theorem integral_finset_sum_sub_gaussianWeightedChiSqSum_sq [DecidableEq ι] {w : ι → ℝ}
    (hw : Summable (fun i ↦ w i ^ 2)) (s : Finset ι) :
    ∫ ω : ι → ℝ, (∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) ^ 2
      ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) =
      2 * ∑' i : ι, (if i ∈ s then (0 : ℝ) else w i) ^ 2 := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  let w₁ : ι → ℝ := fun i ↦ if i ∈ s then w i else 0
  let w₂ : ι → ℝ := fun i ↦ if i ∈ s then 0 else w i
  have hw₁_sum : Summable (fun i ↦ w₁ i ^ 2) :=
    summable_of_ne_finset_zero (s := s) fun i hi ↦ by simp [w₁, hi]
  have hw₂_sum : Summable (fun i ↦ w₂ i ^ 2) := by
    refine hw.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ ?_
    by_cases hi : i ∈ s <;> simp [w₂, hi, sq_nonneg]
  have hsplit (i : ι) :
      weightedChiSqTerm w i = weightedChiSqTerm w₁ i + weightedChiSqTerm w₂ i := by
    rw [weightedChiSqTerm, weightedChiSqTerm, weightedChiSqTerm, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun ω ↦ ?_)
    by_cases hi : i ∈ s <;> simp [w₁, w₂, hi]
  have h_tsum_split : (∑' i : ι, weightedChiSqTerm w i) =
      (∑' i : ι, weightedChiSqTerm w₁ i) + (∑' i : ι, weightedChiSqTerm w₂ i) := by
    simp_rw [hsplit]
    exact (summable_weightedChiSqTerm hw₁_sum).tsum_add (summable_weightedChiSqTerm hw₂_sum)
  have h_ae : (fun ω : ι → ℝ ↦ ∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) =ᵐ[P]
      fun ω ↦ -(gaussianWeightedChiSqSum w₂ ω) := by
    filter_upwards [gaussianWeightedChiSqSum_trunc w s,
      Lp.coeFn_add (∑' i : ι, weightedChiSqTerm w₁ i) (∑' i : ι, weightedChiSqTerm w₂ i)] with
        ω htr hadd
    have hts : gaussianWeightedChiSqSum w ω =
        gaussianWeightedChiSqSum w₁ ω + gaussianWeightedChiSqSum w₂ ω := by
      dsimp only [gaussianWeightedChiSqSum]
      rw [h_tsum_split]
      exact hadd
    change ∑ i ∈ s, w i * (ω i ^ 2 - 1) - gaussianWeightedChiSqSum w ω =
      -gaussianWeightedChiSqSum w₂ ω
    rw [← htr, hts]
    change gaussianWeightedChiSqSum w₁ ω - (gaussianWeightedChiSqSum w₁ ω +
      gaussianWeightedChiSqSum w₂ ω) = -gaussianWeightedChiSqSum w₂ ω
    ring
  calc
    ∫ ω : ι → ℝ, (∑ i ∈ s, w i * ((ω i) ^ 2 - 1) - gaussianWeightedChiSqSum w ω) ^ 2 ∂P
        = ∫ ω : ι → ℝ, gaussianWeightedChiSqSum w₂ ω ^ 2 ∂P :=
      integral_congr_ae (h_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, neg_sq])
    _ = 2 * ∑' i : ι, w₂ i ^ 2 := integral_gaussianWeightedChiSqSum_sq hw₂_sum

/-- For a finite index type `ι`, `gaussianWeightedChiSqSum w` agrees almost everywhere with the
finite sum `∑ i : ι, w i * ((ω i) ^ 2 - 1)`. -/
theorem gaussianWeightedChiSqSum_fintype [Fintype ι] (w : ι → ℝ) :
    gaussianWeightedChiSqSum w =ᵐ[Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1]
      fun ω ↦ ∑ i : ι, w i * ((ω i) ^ 2 - 1) := by
  classical
  have hw : (fun i : ι ↦ if i ∈ (Finset.univ : Finset ι) then w i else 0) = w := by
    ext i; simp
  simpa only [hw] using gaussianWeightedChiSqSum_trunc w Finset.univ

end WeightedChiSqSum

/-! ### Part 3: Concrete Witnesses -/

section Witnesses

/-- **Positive witness**: for geometric weights `w n = 2⁻¹ ^ n` on `ℕ`, the squared weights are
summable, `gaussianWeightedChiSqSum w` is in `L²` with mean `0` and second moment `8 / 3`. -/
theorem gaussianWeightedChiSqSum_geom_witness :
    let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n
    Summable (fun n ↦ w n ^ 2) ∧
      (∫ ω : ℕ → ℝ, gaussianWeightedChiSqSum w ω
        ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1) = 0) ∧
      (∫ ω : ℕ → ℝ, gaussianWeightedChiSqSum w ω ^ 2
        ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1) = 8 / 3) ∧
      MemLp (gaussianWeightedChiSqSum w) 2
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1) := by
  intro w
  have hw_sq (n : ℕ) : w n ^ 2 = ((4 : ℝ)⁻¹) ^ n := by
    dsimp [w]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hw_sum : Summable (fun n ↦ w n ^ 2) := by
    simp_rw [hw_sq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum : ∑' n : ℕ, w n ^ 2 = 4 / 3 := by
    simp_rw [hw_sq]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hw_sum, integral_gaussianWeightedChiSqSum hw_sum, ?_,
    memLp_two_gaussianWeightedChiSqSum w⟩
  rw [integral_gaussianWeightedChiSqSum_sq hw_sum, htsum]
  norm_num

/-- **Sharpness witness**: for unit weights `w n = 1` on `ℕ`, `∑ n, w n ^ 2` diverges, and the
partial-sum second moment `∫ ω, (∑ n ∈ Finset.range N, ((ω n) ^ 2 - 1)) ^ 2 ∂P` equals `2 * N`
and diverges to `atTop`. -/
theorem not_summable_sq_divergent_gaussianChiSq_witness :
    let w : ℕ → ℝ := fun _ ↦ 1
    ¬ Summable (fun n ↦ w n ^ 2) ∧
      (∀ N : ℕ, ∫ ω : ℕ → ℝ, (∑ n ∈ Finset.range N, ((ω n) ^ 2 - 1)) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1) = 2 * (N : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω : ℕ → ℝ, (∑ n ∈ Finset.range N, ((ω n) ^ 2 - 1)) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1)) atTop atTop := by
  intro w
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1
  have h_not_sum : ¬ Summable (fun n : ℕ ↦ w n ^ 2) := by
    intro h
    have h1 : (fun n : ℕ ↦ w n ^ 2) = fun _ ↦ (1 : ℝ) := by ext n; simp [w]
    rw [h1] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)
  have h_mom (N : ℕ) :
      ∫ ω : ℕ → ℝ, (∑ n ∈ Finset.range N, ((ω n) ^ 2 - 1)) ^ 2 ∂P = 2 * (N : ℝ) := by
    have hcongr : (fun ω : ℕ → ℝ ↦ (∑ n ∈ Finset.range N, ((ω n) ^ 2 - 1)) ^ 2) =ᵐ[P]
        fun ω ↦ ‖(∑ n ∈ Finset.range N, weightedChiSqTerm w n : Lp ℝ 2 P) ω‖ ^ 2 := by
      filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (weightedChiSqTerm w),
        (ae_ball_iff (Finset.range N).countable_toSet).2
          fun n _ ↦ weightedChiSqTerm_ae w n] with ω hsum hterm
      have hterm' : ∀ n ∈ Finset.range N,
          (weightedChiSqTerm w n : (ℕ → ℝ) → ℝ) ω = (ω n) ^ 2 - 1 := fun n hn ↦ by
        simpa [w] using hterm n hn
      rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterm', Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hcongr, Lp.integral_norm_sq_eq_norm_sq,
      finset_sum_norm_sq_weightedChiSqTerm]
    simp [w]
  refine ⟨h_not_sum, h_mom, ?_⟩
  rw [funext h_mom]
  exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two

end Witnesses

end ProbabilityTheory
