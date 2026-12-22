module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.BranchingProcess.Semigroup
public import PaperLib.Probability.MarkovBranching.GeneratingFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Analysis.Asymptotics.Karamata
import PaperLib.Analysis.Asymptotics.KaramataInverse
import PaperLib.Probability.BranchingProcess.Extinction
import PaperLib.Probability.MarkovBranching.BranchingMoments
import PaperLib.Probability.MarkovBranching.Tree
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Invariant Measure Generating Function and Critical Scale Functions

Develops the invariant measure generating function
$U(s) = \int_0^s (f(u) - u)^{-1}\,\mathrm{d}u$ (`ProbabilityTheory.branchingInvariantPGF`) and
transformed scale functions $V(x) = U(1 - x^{-1})$ (`ProbabilityTheory.branchingScaleV`) and
$W = V^{-1}$ (`ProbabilityTheory.branchingScaleW`) for critical continuous-time Markov branching
processes, proving the linearization $U(F(t; s)) = U(s) + \mu t$, the scale inversion
$(1 - F(t; s))^{-1} = W(\mu t + V((1 - s)^{-1}))$, and Karamata regular variation of $V$ and $W$
when $f(s) = s + (1 - s)^{\gamma + 1} L((1 - s)^{-1})$.

## Main declarations

- `ProbabilityTheory.sub_lt_pgf_of_isCritical`, `ProbabilityTheory.branchingInvariantPGF`,
  `ProbabilityTheory.hasDerivWithinAt_branchingInvariantPGF`,
  `ProbabilityTheory.continuousOn_branchingInvariantPGF`,
  `ProbabilityTheory.strictMonoOn_branchingInvariantPGF`,
  `ProbabilityTheory.branchingInvariantPGF_pgf_eq`,
  `ProbabilityTheory.tendsto_branchingInvariantPGF_nhdsLT_one`.
- `ProbabilityTheory.branchingScaleV`, `ProbabilityTheory.branchingScaleW`,
  `ProbabilityTheory.inv_one_sub_continuousBranchingPGF`,
  `ProbabilityTheory.inv_one_sub_continuousBranchingPGF_zero`.
- `ProbabilityTheory.offspringMean_eq_one_of_pgf_rpow`,
  `ProbabilityTheory.lt_one_apply_one_of_pgf_rpow`, `ProbabilityTheory.pos_of_pgf_rpow`,
  `ProbabilityTheory.branchingScaleV_eq_integral`,
  `ProbabilityTheory.isRegularlyVarying_branchingScaleV`,
  `ProbabilityTheory.tendsto_branchingScaleW_atTop`,
  `ProbabilityTheory.isRegularlyVarying_branchingScaleW`.
- `ProbabilityTheory.criticalBinaryPMF`, `ProbabilityTheory.pgf_criticalBinaryPMF`.

## References

* Kosto V. Mitov, Nikolay M. Yanev, *Markov branching process with infinite variance and
  non-homogeneous immigration with infinite mean*, arXiv:2501.03270 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Critical Invariant Measure Generating Function and Scale Inversion -/

section CriticalInvariantAndScale

private lemma hasFiniteOffspringMean_of_offspringMean_eq_one {ν : PMF ℕ}
    (hmean : offspringMean ν.toMeasure = 1) : HasFiniteOffspringMean ν.toMeasure := by
  refine ⟨inferInstance, ?_⟩
  by_contra hnot; rw [offspringMean_def, integral_undef hnot] at hmean; norm_num at hmean

/-- Strict sub-diagonal inequality $s < f(s)$ on $[0, 1)$ when $m(\nu) = 1$ and $\nu(\{1\}) < 1$. -/
theorem sub_lt_pgf_of_isCritical {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    s < TauCeti.Probability.pgf id ν.toMeasure s := by
  have hfin := hasFiniteOffspringMean_of_offspringMean_eq_one hmean
  have hcrit : IsCriticalOffspring ν.toMeasure := ⟨hfin, hmean⟩
  have hext := gwExtinctionProb_eq_one_of_isCriticalOffspring ν.toMeasure (by
    rw [Measure.real, PMF.toMeasure_apply_singleton ν 1 (measurableSet_singleton 1)]
    exact (ENNReal.toReal_strict_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one)
  by_contra! hle; linarith [gwExtinctionProb_le_of_pgf_le ν.toMeasure ⟨hs.1, hs.2.le⟩ hle, hs.2]

/-- Invariant measure generating function $U(s) = \int_0^s (f(u) - u)^{-1}\,\mathrm{d}u$. -/
@[expose] def branchingInvariantPGF (ν : PMF ℕ) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, (TauCeti.Probability.pgf id ν.toMeasure u - u)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.branchingInvariantPGF`. -/
theorem branchingInvariantPGF_def (ν : PMF ℕ) (s : ℝ) :
    branchingInvariantPGF ν s =
      ∫ u in (0 : ℝ)..s, (TauCeti.Probability.pgf id ν.toMeasure u - u)⁻¹ := rfl

/-- Normalization $U(0) = 0$ of `ProbabilityTheory.branchingInvariantPGF`. -/
@[simp, grind =] theorem branchingInvariantPGF_zero (ν : PMF ℕ) :
    branchingInvariantPGF ν 0 = 0 := by simp [branchingInvariantPGF_def]

private lemma continuousOn_inv_pgf_sub {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) :
    ContinuousOn (fun u ↦ (TauCeti.Probability.pgf id ν.toMeasure u - u)⁻¹) (Set.Ico 0 1) :=
  (((continuousOn_pmf_pgf_Icc ν).mono Ico_subset_Icc_self).sub continuousOn_id).inv₀
    fun _ hu ↦ (sub_pos.mpr (sub_lt_pgf_of_isCritical hmean h1 hu)).ne'

private lemma intervalIntegrable_inv_pgf_sub (ν : PMF ℕ) (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (fun u ↦ (TauCeti.Probability.pgf id ν.toMeasure u - u)⁻¹) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (ContinuousOn.integrableOn_Icc
    ((continuousOn_inv_pgf_sub hmean h1).mono
      fun _ (hu : _ ∈ Icc a b) ↦ ⟨ha.trans hu.1, hu.2.trans_lt hb⟩))

/-- Derivative $U'(s) = (f(s) - s)^{-1}$ on $[0, 1)$ in the critical non-degenerate case. -/
theorem hasDerivWithinAt_branchingInvariantPGF {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    HasDerivWithinAt (branchingInvariantPGF ν)
      ((TauCeti.Probability.pgf id ν.toMeasure s - s)⁻¹) (Set.Ico 0 1) s := by
  let b : ℝ := (s + 1) / 2
  have hsb : s < b := by dsimp only [b]; linarith [hs.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith [hs.2]
  have hb_pos : 0 < b := hs.1.trans_lt hsb
  have hg_Icc : ContinuousOn (fun u ↦ (TauCeti.Probability.pgf id ν.toMeasure u - u)⁻¹)
      (Icc 0 b) := (continuousOn_inv_pgf_sub hmean h1).mono fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hb1⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · exact (hasDerivWithinAt_intervalIntegral_Icc_right hb_pos hg_Icc ⟨le_rfl,
    hb_pos⟩).mono Ico_subset_Ici_self
  · exact (hasDerivAt_intervalIntegral_Icc hb_pos hg_Icc ⟨hs_pos, hsb⟩).hasDerivWithinAt

/-- Continuity of `ProbabilityTheory.branchingInvariantPGF` on $[0, 1)$. -/
theorem continuousOn_branchingInvariantPGF {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) : ContinuousOn (branchingInvariantPGF ν) (Set.Ico 0 1) :=
  fun _ hs ↦ (hasDerivWithinAt_branchingInvariantPGF hmean h1 hs).continuousWithinAt

/-- Strict monotonicity of `ProbabilityTheory.branchingInvariantPGF` on $[0, 1)$. -/
theorem strictMonoOn_branchingInvariantPGF {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) : StrictMonoOn (branchingInvariantPGF ν) (Set.Ico 0 1) := by
  let g : ℝ → ℝ := fun u ↦ (TauCeti.Probability.pgf id ν.toMeasure u - u)⁻¹
  intro s₁ hs₁ s₂ hs₂ hlt
  have hsub : Icc s₁ s₂ ⊆ Set.Ico 0 1 := fun _ hu ↦ ⟨hs₁.1.trans hu.1, hu.2.trans_lt hs₂.2⟩
  have hg_pos : ∀ u ∈ Icc s₁ s₂, 0 < g u := fun u hu ↦
    inv_pos.mpr (sub_pos.mpr (sub_lt_pgf_of_isCritical hmean h1 (hsub hu)))
  have h_pos_int : 0 < ∫ u in s₁..s₂, g u :=
    intervalIntegral.integral_pos hlt ((continuousOn_inv_pgf_sub hmean h1).mono hsub)
      (fun u hu ↦ (hg_pos u (Set.Ioc_subset_Icc_self hu)).le)
      ⟨s₁, left_mem_Icc.mpr hlt.le, hg_pos s₁ (left_mem_Icc.mpr hlt.le)⟩
  have h_add := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_pgf_sub ν hmean h1 le_rfl hs₁.1 hs₁.2)
    (intervalIntegrable_inv_pgf_sub ν hmean h1 hs₁.1 hlt.le hs₂.2)
  change branchingInvariantPGF ν s₁ + ∫ u in s₁..s₂, g u = branchingInvariantPGF ν s₂ at h_add
  linarith

/-- Linearization identity $U(F(t; s)) = U(s) + \mu t$ for $t \ge 0$ and $s \in [0, 1)$. -/
theorem branchingInvariantPGF_pgf_eq {μ : ℝ} (hμ : 0 < μ) {ν : PMF ℕ}
    (hmean : offspringMean ν.toMeasure = 1) (h1 : ν 1 < 1) {t : ℝ} (ht : 0 ≤ t)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    branchingInvariantPGF ν (continuousBranchingPGF μ ν t s) =
      branchingInvariantPGF ν s + μ * t := by
  have hfin := hasFiniteOffspringMean_of_offspringMean_eq_one hmean
  let φ : ℝ → ℝ := fun τ ↦ continuousBranchingPGF μ ν τ s
  have hmaps : MapsTo φ (Ici 0) (Set.Ico 0 1) := fun τ hτ ↦
    ⟨continuousBranchingPGF_nonneg μ ν τ hs.1, continuousBranchingPGF_one_time_lt_one hμ ν hτ hs⟩
  have hcomp_cont : ContinuousOn (fun τ ↦ branchingInvariantPGF ν (φ τ)) (Ici 0) :=
    (continuousOn_branchingInvariantPGF hmean h1).comp
      (continuousOn_continuousBranchingPGF hμ ν hfin (Ico_subset_Icc_self hs)) hmaps
  have hcomp_deriv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun x ↦ branchingInvariantPGF ν (φ x)) μ (Ici 0) τ := fun τ hτ ↦ by
    have hU := hasDerivWithinAt_branchingInvariantPGF hmean h1 (hmaps hτ)
    have hφ := hasDerivWithinAt_continuousBranchingPGF hμ ν hfin hτ (Ico_subset_Icc_self hs)
    have hne : TauCeti.Probability.pgf id ν.toMeasure (φ τ) - φ τ ≠ 0 :=
      (sub_pos.mpr (sub_lt_pgf_of_isCritical hmean h1 (hmaps hτ))).ne'
    have hmul : (TauCeti.Probability.pgf id ν.toMeasure (φ τ) - φ τ)⁻¹ *
        (μ * (TauCeti.Probability.pgf id ν.toMeasure (continuousBranchingPGF μ ν τ s) -
          continuousBranchingPGF μ ν τ s)) = μ := by
      dsimp only [φ] at hne ⊢; field_simp [hne]
    exact (hU.comp τ hφ hmaps).congr_deriv (by simpa [smul_eq_mul] using hmul)
  let ψ : ℝ → ℝ := fun τ ↦ branchingInvariantPGF ν s + μ * τ
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hψ_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt ψ μ (Ici 0) τ := fun τ _ ↦ by
    simpa [ψ] using ((hasDerivWithinAt_id τ (Ici 0)).const_mul μ).const_add (branchingInvariantPGF
      ν s)
  have hdiff_eq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
    ((hcomp_cont.mono Icc_subset_Ici_self).sub (hψ_cont.mono Icc_subset_Ici_self))
    (fun τ hτ ↦ ((hcomp_deriv τ hτ.1).mono (Ici_subset_Ici.mpr hτ.1)).sub
      ((hψ_deriv τ hτ.1).mono (Ici_subset_Ici.mpr hτ.1)))
    (by simp [φ, ψ, continuousBranchingPGF_zero_time hμ ν s]) (fun _ _ ↦
      by simp) t ⟨ht, by linarith⟩
  simpa [φ, ψ] using sub_eq_zero.mp hdiff_eq

private lemma tendsto_geom_sum_nhdsLT_one (k : ℕ) :
    Tendsto (fun u : ℝ ↦ ∑ j ∈ Finset.range k, u ^ j) (𝓝[<] 1) (𝓝 (k : ℝ)) := by
  have h_id : Tendsto (fun u : ℝ ↦ u) (𝓝[<] 1) (𝓝 1) := tendsto_id'.mpr nhdsWithin_le_nhds
  induction k with
  | zero => simp
  | succ k ih => simpa [Finset.sum_range_succ] using ih.add (h_id.pow k)

/-- Divergence $\lim_{s \uparrow 1} U(s) = +\infty$ for a critical non-degenerate offspring law. -/
theorem tendsto_branchingInvariantPGF_nhdsLT_one {ν : PMF ℕ}
    (hmean : offspringMean ν.toMeasure = 1) (h1 : ν 1 < 1) :
    Tendsto (branchingInvariantPGF ν) (𝓝[<] 1) atTop := by
  have hfin := hasFiniteOffspringMean_of_offspringMean_eq_one hmean
  let f := TauCeti.Probability.pgf id ν.toMeasure
  let S : ℕ → ℝ → ℝ := fun k u ↦ ∑ j ∈ Finset.range k, u ^ j
  have hratio_lim : Tendsto (fun u : ℝ ↦ (f u - u) / (1 - u)) (𝓝[<] 1) (𝓝 0) := by
    have h_int_lim : Tendsto (fun u : ℝ ↦ ∫ k : ℕ, ((k : ℝ) - S k u) ∂ν.toMeasure)
        (𝓝[<] 1) (𝓝 0) := by
      have h_eq0 : (0 : ℝ) = ∫ k : ℕ, ((k : ℝ) - S k 1) ∂ν.toMeasure := by simp [S]
      rw [h_eq0]
      refine tendsto_integral_filter_of_dominated_convergence (fun k : ℕ ↦ (k : ℝ))
        (Eventually.of_forall fun u ↦ (measurable_of_countable
          (fun k : ℕ ↦ (k : ℝ) - S k u)).aestronglyMeasurable)
        ?_ hfin.integrable_natCast (Eventually.of_forall fun k : ℕ ↦ by
          simpa [S] using (tendsto_const_nhds (x := (k : ℝ))).sub (tendsto_geom_sum_nhdsLT_one k))
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
      refine Eventually.of_forall fun k ↦ ?_
      have h_sum_nn : 0 ≤ S k u := Finset.sum_nonneg fun j _ ↦ pow_nonneg hu.1.le j
      have h_sum_le : S k u ≤ (k : ℝ) := by
        simpa [S] using Finset.sum_le_sum (s := Finset.range k) fun j _ ↦
          pow_le_one₀ hu.1.le hu.2.le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h_sum_le)]; linarith
    refine h_int_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
    have hint_u := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν.toMeasure)
      aemeasurable_id (abs_le.mpr ⟨by linarith [hu.1], hu.2.le⟩)
    have h_int_sub : (∫ k : ℕ, ((k : ℝ) - S k u) ∂ν.toMeasure) =
        ∫ k : ℕ, ((k : ℝ) * (1 - u) - (1 - u ^ k)) / (1 - u) ∂ν.toMeasure := by
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      have hgeom : (1 - u) * S k u = 1 - u ^ k := mul_neg_geom_sum u k
      field_simp [(sub_pos.mpr hu.2).ne']; linarith
    rw [h_int_sub, integral_div]
    have h_num : (∫ k : ℕ, ((k : ℝ) * (1 - u) - (1 - u ^ k)) ∂ν.toMeasure) = f u - u := by
      have hint_u' : Integrable (fun k : ℕ ↦ u ^ k) ν.toMeasure := hint_u
      have h_sub_int : Integrable (fun k : ℕ ↦ 1 - u ^ k) ν.toMeasure :=
        (integrable_const 1).sub hint_u'
      have h1 := integral_sub (hfin.integrable_natCast.mul_const (1 - u)) h_sub_int
      have h2 := integral_sub (integrable_const (1 : ℝ)) hint_u'
      rw [h1, integral_mul_const, ← offspringMean_def, hmean, one_mul, h2,
        integral_const, probReal_univ, one_smul]
      dsimp only [f]; rw [TauCeti.Probability.pgf_def]; ring_nf; rfl
    rw [h_num]
  obtain ⟨a, ha_lt, ha_sub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (hratio_lim.eventually (gt_mem_nhds zero_lt_one))
  let u₀ : ℝ := max a (1 / 2)
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le (by norm_num) (le_max_right a (1 / 2))
  have hu₀_lt : u₀ < 1 := max_lt ha_lt (by norm_num)
  have h_log_lim : Tendsto
      (fun s : ℝ ↦ branchingInvariantPGF ν u₀ + (Real.log (1 - u₀) - Real.log (1 - s)))
      (𝓝[<] 1) atTop := by
    have h_sub_lim : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_mem_nhdsWithin.mono fun s hs ↦ sub_pos.mpr hs⟩
      have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝 ((1 : ℝ) - 1)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id'.mpr nhdsWithin_le_nhds)
      rw [sub_self] at hsub
      exact hsub
    exact ((tendsto_const_nhds (x := branchingInvariantPGF ν u₀ + Real.log (1 - u₀))).add_atTop
      (tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp h_sub_lim))).congr
      fun s ↦ by dsimp only [Function.comp_apply]; ring
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ h_log_lim
  filter_upwards [Ico_mem_nhdsLT hu₀_lt] with s hs
  let g : ℝ → ℝ := fun u ↦ (f u - u)⁻¹
  have hg_int := intervalIntegrable_inv_pgf_sub ν hmean h1 hu₀_pos.le hs.1 hs.2
  have h_split : branchingInvariantPGF ν s = branchingInvariantPGF ν u₀ + ∫ u in u₀..s, g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_pgf_sub ν hmean h1 le_rfl hu₀_pos.le hu₀_lt) hg_int).symm
  have h_inv_int : IntervalIntegrable (fun u : ℝ ↦ (1 - u)⁻¹) volume u₀ s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (ContinuousOn.integrableOn_Icc
      ((continuousOn_const.sub continuousOn_id).inv₀ fun u hu ↦
        (sub_pos.mpr (hu.2.trans_lt hs.2)).ne'))
  have h_log_int : ∫ u in u₀..s, (1 - u)⁻¹ = Real.log (1 - u₀) - Real.log (1 - s) := by
    have h_deriv : ∀ u ∈ uIcc u₀ s, HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 - u)⁻¹ u :=
      fun u hu ↦ by
        rw [uIcc_of_le hs.1] at hu
        exact (((hasDerivAt_id u).const_sub 1).log
          (sub_pos.mpr (hu.2.trans_lt hs.2)).ne').neg.congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_inv_int]; ring
  have h_mono_int : ∫ u in u₀..s, (1 - u)⁻¹ ≤ ∫ u in u₀..s, g u :=
    intervalIntegral.integral_mono_on hs.1 h_inv_int hg_int fun u (hu : u ∈ Icc u₀ s) ↦
      inv_anti₀ (sub_pos.mpr (sub_lt_pgf_of_isCritical hmean h1
        ⟨hu₀_pos.le.trans hu.1, hu.2.trans_lt hs.2⟩))
        ((div_lt_one (sub_pos.mpr (hu.2.trans_lt hs.2))).mp
          (ha_sub ⟨(le_max_left a (1 / 2)).trans hu.1, hu.2.trans_lt hs.2⟩)).le
  linarith

/-- Transformed scale function $V(x) = U(1 - x^{-1})$ for $x \ge 1$. -/
@[expose] def branchingScaleV (ν : PMF ℕ) (x : ℝ) : ℝ := branchingInvariantPGF ν (1 - x⁻¹)

/-- Definitional unfolding of `ProbabilityTheory.branchingScaleV`. -/
theorem branchingScaleV_def (ν : PMF ℕ) (x : ℝ) :
    branchingScaleV ν x = branchingInvariantPGF ν (1 - x⁻¹) := rfl

/-- Normalization $V(1) = 0$ of `ProbabilityTheory.branchingScaleV`. -/
@[simp, grind =] theorem branchingScaleV_one (ν : PMF ℕ) : branchingScaleV ν 1 = 0 := by
  simp [branchingScaleV_def]

private lemma one_sub_inv_mem_Ico {x : ℝ} (hx : 1 ≤ x) : 1 - x⁻¹ ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hx), sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans_le hx))⟩

/-- Strict monotonicity of `ProbabilityTheory.branchingScaleV` on $[1, \infty)$. -/
theorem strictMonoOn_branchingScaleV {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) : StrictMonoOn (branchingScaleV ν) (Ici 1) := fun _ hx₁ _ hx₂ hlt ↦
  strictMonoOn_branchingInvariantPGF hmean h1 (one_sub_inv_mem_Ico hx₁) (one_sub_inv_mem_Ico hx₂)
    (by linarith [inv_strictAnti₀ (zero_lt_one.trans_le hx₁) hlt])

/-- Continuity of `ProbabilityTheory.branchingScaleV` on $[1, \infty)$. -/
theorem continuousOn_branchingScaleV {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) : ContinuousOn (branchingScaleV ν) (Ici 1) :=
  (continuousOn_branchingInvariantPGF hmean h1).comp
    (continuousOn_const.sub (continuousOn_id.inv₀ fun _ hx ↦ (zero_lt_one.trans_le hx).ne'))
    fun _ hx ↦ one_sub_inv_mem_Ico hx

/-- Divergence $\lim_{x \to +\infty} V(x) = +\infty$ in the critical non-degenerate case. -/
theorem tendsto_branchingScaleV_atTop {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) : Tendsto (branchingScaleV ν) atTop atTop :=
  (tendsto_branchingInvariantPGF_nhdsLT_one hmean h1).comp (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ sub_lt_self 1 (inv_pos.mpr hx)⟩)

/-- Inverse scale function $W : [0, \infty) \to [1, \infty)$ of
`ProbabilityTheory.branchingScaleV`. -/
@[expose] def branchingScaleW (ν : PMF ℕ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 1 else (Function.invFun (fun x : Ici (1 : ℝ) ↦ branchingScaleV ν x.val) y).val

/-- Definitional unfolding of `ProbabilityTheory.branchingScaleW`. -/
theorem branchingScaleW_def (ν : PMF ℕ) (y : ℝ) : branchingScaleW ν y =
    if y ≤ 0 then 1 else (Function.invFun (fun x : Ici
        (1 : ℝ) ↦ branchingScaleV ν x.val) y).val := rfl

/-- Evaluation of `ProbabilityTheory.branchingScaleW` on $(-\infty, 0]$. -/
@[simp, grind =] theorem branchingScaleW_of_nonpos (ν : PMF ℕ) {y : ℝ} (hy : y ≤ 0) :
    branchingScaleW ν y = 1 := ite_eq_left hy

/-- Lower bound $1 \le W(y)$ for all $y \in \mathbb{R}$. -/
theorem one_le_branchingScaleW (ν : PMF ℕ) (y : ℝ) : 1 ≤ branchingScaleW ν y := by
  rw [branchingScaleW_def]; split_ifs
  · exact le_rfl
  · exact (Function.invFun (fun x : Ici (1 : ℝ) ↦ branchingScaleV ν x.val) y).property

/-- Left-inverse identity $W(V(x)) = x$ for all $x \ge 1$. -/
theorem branchingScaleW_branchingScaleV {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) {x : ℝ} (hx : 1 ≤ x) : branchingScaleW ν (branchingScaleV ν x) = x := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · simp
  · have hV_pos : 0 < branchingScaleV ν x :=
      (branchingScaleV_one ν) ▸ strictMonoOn_branchingScaleV hmean h1 le_rfl hx hx_gt
    rw [branchingScaleW_def, ite_eq_right hV_pos.not_ge]
    exact congrArg Subtype.val (Function.leftInverse_invFun
      (fun z₁ z₂ h ↦
        Subtype.ext ((strictMonoOn_branchingScaleV hmean h1).injOn z₁.property z₂.property h)) ⟨x,
            hx⟩)

/-- Right-inverse identity $V(W(y)) = y$ for all $y \ge 0$. -/
theorem branchingScaleV_branchingScaleW {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) {y : ℝ} (hy : 0 ≤ y) : branchingScaleV ν (branchingScaleW ν y) = y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · rw [branchingScaleW_def, ite_eq_right hy_pos.not_ge]
    obtain ⟨M, hM1, hMy⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      ((tendsto_branchingScaleV_atTop hmean h1).eventually_ge_atTop y)).exists
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hM1
      ((continuousOn_branchingScaleV hmean h1).mono Icc_subset_Ici_self)
      (by simpa using ⟨hy_pos.le, hMy⟩)
    exact Function.invFun_eq (f := fun z : Ici (1 : ℝ) ↦
      branchingScaleV ν z.val) ⟨⟨x, hx_mem.1⟩, hx_eq⟩

/-- Strict monotonicity of `ProbabilityTheory.branchingScaleW` on $[0, \infty)$. -/
theorem strictMonoOn_branchingScaleW {ν : PMF ℕ} (hmean : offspringMean ν.toMeasure = 1)
    (h1 : ν 1 < 1) : StrictMonoOn (branchingScaleW ν) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt; by_contra! hle
  have hmono := (strictMonoOn_branchingScaleV hmean h1).monotoneOn
    (one_le_branchingScaleW ν y₂) (one_le_branchingScaleW ν y₁) hle
  rw [branchingScaleV_branchingScaleW hmean h1 hy₂,
    branchingScaleV_branchingScaleW hmean h1 hy₁] at hmono
  exact hlt.not_ge hmono

/-- Divergence $\lim_{y \to +\infty} W(y) = +\infty$ in the critical non-degenerate case. -/
theorem tendsto_branchingScaleW_atTop_of_isCritical {ν : PMF ℕ}
    (hmean : offspringMean ν.toMeasure = 1) (h1 : ν 1 < 1) :
    Tendsto (branchingScaleW ν) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  let x₀ : ℝ := max M 1; have hx₀ : 1 ≤ x₀ := le_max_right M 1
  have hVx₀ : 0 ≤ branchingScaleV ν x₀ :=
    (branchingScaleV_one ν) ▸ (strictMonoOn_branchingScaleV hmean h1).monotoneOn le_rfl hx₀ hx₀
  refine ⟨branchingScaleV ν x₀, fun y hy ↦ ?_⟩
  have hW_mono := (strictMonoOn_branchingScaleW hmean h1).monotoneOn hVx₀ (hVx₀.trans hy) hy
  rw [branchingScaleW_branchingScaleV hmean h1 hx₀] at hW_mono
  exact (le_max_left M 1).trans hW_mono

/-- Scale inversion identity $(1 - F(t; s))^{-1} = W(\mu t + V((1 - s)^{-1}))$. -/
theorem inv_one_sub_continuousBranchingPGF {μ : ℝ} (hμ : 0 < μ) {ν : PMF ℕ}
    (hmean : offspringMean ν.toMeasure = 1) (h1 : ν 1 < 1) {t : ℝ} (ht : 0 ≤ t)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    (1 - continuousBranchingPGF μ ν t s)⁻¹ =
      branchingScaleW ν (μ * t + branchingScaleV ν (1 - s)⁻¹) := by
  have hFt_mem : continuousBranchingPGF μ ν t s ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨continuousBranchingPGF_nonneg μ ν t hs.1, continuousBranchingPGF_one_time_lt_one hμ ν ht hs⟩
  have hFt_le : 1 ≤ (1 - continuousBranchingPGF μ ν t s)⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr hFt_mem.2)).mpr (by linarith [hFt_mem.1])
  rw [show branchingScaleV ν (1 - s)⁻¹ = branchingInvariantPGF ν s from by simp
    [branchingScaleV_def],
    add_comm (μ * t), ← branchingInvariantPGF_pgf_eq hμ hmean h1 ht hs,
    show branchingInvariantPGF ν (continuousBranchingPGF μ ν t s) =
      branchingScaleV ν (1 - continuousBranchingPGF μ ν t s)⁻¹ from by simp [branchingScaleV_def],
    branchingScaleW_branchingScaleV hmean h1 hFt_le]

/-- Extinction probability scale identity $(1 - F(t; 0))^{-1} = W(\mu t)$ for $t \ge 0$. -/
theorem inv_one_sub_continuousBranchingPGF_zero {μ : ℝ} (hμ : 0 < μ) {ν : PMF ℕ}
    (hmean : offspringMean ν.toMeasure = 1) (h1 : ν 1 < 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 - continuousBranchingPGF μ ν t 0)⁻¹ = branchingScaleW ν (μ * t) := by
  simpa using inv_one_sub_continuousBranchingPGF hμ hmean h1 ht
    (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Set.Ico 0 1)

end CriticalInvariantAndScale

/-! ### 2. Regularly Varying Tail Regime -/

section RegularlyVaryingTailRegime

private lemma continuousOn_of_pgf_rpow {ν : PMF ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hpgf : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      TauCeti.Probability.pgf id ν.toMeasure s = s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹) :
    ContinuousOn L (Ici 1) := by
  have h_eq : EqOn L (fun x : ℝ ↦ x ^ (γ + 1) *
      (TauCeti.Probability.pgf id ν.toMeasure (1 - x⁻¹) - (1 - x⁻¹))) (Ici 1) := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have h_ev := hpgf (1 - x⁻¹) (one_sub_inv_mem_Ico hx)
    rw [show 1 - (1 - x⁻¹) = x⁻¹ by ring, inv_inv] at h_ev
    have h_mul : x ^ (γ + 1) * (x⁻¹) ^ (γ + 1) = 1 := by
      rw [← Real.mul_rpow hx0.le (inv_nonneg.mpr hx0.le), mul_inv_cancel₀ hx0.ne', Real.one_rpow]
    dsimp only
    calc L x = L x * (x ^ (γ + 1) * (x⁻¹) ^ (γ + 1)) := by rw [h_mul, mul_one]
      _ = x ^ (γ + 1) * (TauCeti.Probability.pgf id ν.toMeasure (1 - x⁻¹) - (1 - x⁻¹)) := by
          rw [h_ev]; ring
  have h_sub : ContinuousOn (fun x : ℝ ↦ 1 - x⁻¹) (Ici 1) :=
    continuousOn_const.sub (continuousOn_id.inv₀ fun x hx ↦ (zero_lt_one.trans_le hx).ne')
  exact ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (zero_lt_one.trans_le hx).ne').mul
    (((continuousOn_pmf_pgf_Icc ν).comp h_sub fun _ hx ↦
      Ico_subset_Icc_self (one_sub_inv_mem_Ico hx)).sub h_sub)).congr h_eq

private lemma integrable_geom_sum_pmf (ν : PMF ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun k : ℕ ↦ ∑ j ∈ Finset.range k, s ^ j) ν.toMeasure := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  refine (integrable_const (1 / (1 - s))).mono'
    (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun k ↦ ?_)
  have h_eq : (∑ j ∈ Finset.range k, s ^ j) = (1 - s ^ k) / (1 - s) :=
    eq_div_of_mul_eq h1s.ne' (by linarith [mul_neg_geom_sum s k])
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs.1 _), h_eq]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hs.1 k)) h1s.le

/-- Under $f(s) = s + (1 - s)^{\gamma + 1} L((1 - s)^{-1})$ on $[0, 1)$ with $\gamma \in (0, 1]$
and slowly varying $L$, the offspring mean equals $1$. -/
theorem offspringMean_eq_one_of_pgf_rpow (ν : PMF ℕ) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (hpgf : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      TauCeti.Probability.pgf id ν.toMeasure s = s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹) :
    offspringMean ν.toMeasure = 1 := by
  let f := TauCeti.Probability.pgf id ν.toMeasure
  let L₁ : ℝ → ℝ := fun x ↦ if 1 ≤ x then L x else 0
  let S : ℕ → ℝ → ℝ := fun k u ↦ ∑ j ∈ Finset.range k, u ^ j
  have hL₁_meas : Measurable L₁ := by
    rw [show L₁ = (Ici (1 : ℝ)).indicator (fun x ↦ L (max x 1)) from by
      ext x; by_cases hx : 1 ≤ x <;> simp [L₁, hx]]
    exact ((continuousOn_of_pgf_rpow hpgf).comp_continuous (continuous_id.max continuous_const)
      fun x ↦ le_max_right x 1).measurable.indicator measurableSet_Ici
  have hL₁ := hL.congr (L₂ := L₁)
    ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ (ite_eq_left hx).symm)
  have h_inv_lim : Tendsto (fun s : ℝ ↦ (1 - s)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_mem_nhdsWithin.mono fun s hs ↦ sub_pos.mpr hs⟩)
    have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝 ((1 : ℝ) - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id'.mpr nhdsWithin_le_nhds)
    rw [sub_self] at hsub
    exact hsub
  have h_term_lim : Tendsto (fun s : ℝ ↦ (1 - s) ^ γ * L (1 - s)⁻¹) (𝓝[<] 1) (𝓝 0) := by
    refine ((hL₁.tendsto_rpow_neg_mul_nhds_zero hL₁_meas hγ.1).comp h_inv_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2; dsimp only [Function.comp_apply, L₁]
    rw [ite_eq_left ((one_le_inv₀ h1s).mpr (by linarith [hs.1])),
      Real.inv_rpow h1s.le, ← Real.rpow_neg h1s.le, neg_neg]
  have h_ratio_lim : Tendsto (fun s : ℝ ↦ (1 - f s) / (1 - s)) (𝓝[<] 1) (𝓝 1) := by
    have hsub : Tendsto (fun s : ℝ ↦ 1 - (1 - s) ^ γ * L (1 - s)⁻¹)
        (𝓝[<] 1) (𝓝 ((1 : ℝ) - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub h_term_lim
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have h_rp : (1 - s) ^ (γ + 1) = (1 - s) * (1 - s) ^ γ := by
      rw [Real.rpow_add_one h1s.ne', mul_comm]
    dsimp only [f]; rw [hpgf s ⟨hs.1.le, hs.2⟩, h_rp]; field_simp [h1s.ne']; ring
  have h_int_formula : ∀ {s : ℝ}, s ∈ Set.Ico (0 : ℝ) 1 →
      (∫ k : ℕ, S k s ∂ν.toMeasure) = (1 - f s) / (1 - s) := fun {s} hs ↦ by
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have h_mul : (1 - s) * (∫ k : ℕ, S k s ∂ν.toMeasure) = 1 - f s := by
      rw [← integral_const_mul, show (fun k : ℕ ↦ (1 - s) * S k s) =
        fun k : ℕ ↦ 1 - s ^ k from funext (mul_neg_geom_sum s)]
      have hint_s : Integrable (fun k : ℕ ↦ s ^ k) ν.toMeasure :=
        TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν.toMeasure)
          aemeasurable_id (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
      have h2 := integral_sub (integrable_const (1 : ℝ)) hint_s
      rw [h2, integral_const, probReal_univ, one_smul]
      dsimp only [f]; rw [TauCeti.Probability.pgf_def]; rfl
    exact eq_div_of_mul_eq h1s.ne' (by linarith)
  let u : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 1)⁻¹
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)),
      sub_lt_self 1 (inv_pos.mpr (by positivity))⟩
  have hu_mono : Monotone u := fun a b hab ↦ by
    dsimp only [u]; linarith [inv_anti₀ (by positivity : (0 : ℝ) < (a : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hab 1 : (a : ℝ) + 1 ≤ (b : ℝ) + 1)]
  have hu_lim : Tendsto u atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))),
      Eventually.of_forall fun n ↦ (hu_mem n).2⟩
  have h_lint_eq : ∀ n : ℕ, (∫⁻ k : ℕ, ENNReal.ofReal (S k (u n)) ∂ν.toMeasure) =
      ENNReal.ofReal ((1 - f (u n)) / (1 - u n)) := fun n ↦ by
    rw [← h_int_formula (hu_mem n), ofReal_integral_eq_lintegral_ofReal
      (integrable_geom_sum_pmf ν (hu_mem n))
      (Eventually.of_forall fun k ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg (hu_mem n).1 j)]
  have h_lint_mono : Monotone (fun (n k : ℕ) ↦ ENNReal.ofReal (S k (u n))) := fun a b hab k ↦
    ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (hu_mem a).1 (hu_mono hab) j)
  have h_lint_sup_k : ∀ k : ℕ, (⨆ n : ℕ, ENNReal.ofReal (S k (u n))) = (k : ℝ≥0∞) := fun k ↦ by
    have h_u1 := hu_lim.mono_right nhdsWithin_le_nhds
    have h_real : Tendsto (fun n : ℕ ↦ S k (u n)) atTop (𝓝 (k : ℝ)) := by
      induction k with
      | zero => simp [S]
      | succ k ih => simpa [S, Finset.sum_range_succ, Nat.cast_add] using ih.add (h_u1.pow k)
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab ↦ h_lint_mono hab k)
      (by simpa only [Function.comp_def, ENNReal.ofReal_natCast] using
        (ENNReal.continuous_ofReal.tendsto (k : ℝ)).comp h_real)
  have h_lint_nat : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν.toMeasure) = 1 := by
    have h_sup_int := lintegral_iSup (μ := ν.toMeasure)
      (fun n : ℕ ↦ measurable_of_countable (fun k : ℕ ↦ ENNReal.ofReal (S k (u n)))) h_lint_mono
    rw [show (fun k : ℕ ↦ ⨆ n : ℕ, ENNReal.ofReal (S k (u n))) =
      fun k : ℕ ↦ (k : ℝ≥0∞) from funext h_lint_sup_k] at h_sup_int
    rw [h_sup_int]; simp_rw [h_lint_eq]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab ↦ by
        rw [← h_lint_eq a, ← h_lint_eq b]; exact lintegral_mono fun k ↦ h_lint_mono hab k)
      (by simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp (h_ratio_lim.comp hu_lim))
  have hint_id : Integrable (fun k : ℕ ↦ (k : ℝ)) ν.toMeasure :=
    ⟨(measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable, by
      rw [HasFiniteIntegral]; simp_rw [Real.eNorm_natCast]; rw [h_lint_nat]
      exact ENNReal.one_lt_top⟩
  rw [offspringMean_def, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun k ↦ Nat.cast_nonneg k) hint_id.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]; rw [h_lint_nat]; simp

/-- Under $f(s) = s + (1 - s)^{\gamma + 1} L((1 - s)^{-1})$ on $[0, 1)$, $\nu(\{1\}) < 1$. -/
theorem lt_one_apply_one_of_pgf_rpow {ν : PMF ℕ} {γ : ℝ} (_hγ : γ ∈ Ioc (0 : ℝ) 1)
    {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (hpgf : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      TauCeti.Probability.pgf id ν.toMeasure s = s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹) :
    ν 1 < 1 := by
  by_contra! hle
  have h1 : ν 1 = 1 := le_antisymm (PMF.coe_le_one ν 1) hle
  have h_zero : ∀ k : ℕ, k ≠ 1 → ν k = 0 := fun k hk ↦ by
    have hle2 : ν 1 + ν k ≤ ∑' n : ℕ, ν n := (Summable.sum_le_tsum ({1, k} : Finset ℕ)
      (fun _ _ ↦
        by positivity) CompleteLattice.summable).trans_eq' (by rw [Finset.sum_pair hk.symm])
    rw [h1, ν.tsum_coe] at hle2
    exact nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using hle2))
  obtain ⟨x, hx1, hx_pos⟩ := ((eventually_ge_atTop (1 : ℝ)).and hL.1).exists
  have hs := one_sub_inv_mem_Ico hx1; have h_ev := hpgf (1 - x⁻¹) hs
  rw [TauCeti.Probability.pgf_eq_tsum ν.toMeasure (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩),
    tsum_eq_single 1 (fun k hk ↦ by
      simp [Measure.real, PMF.toMeasure_apply_singleton ν k (measurableSet_singleton k),
        h_zero k hk])] at h_ev
  have h1_real : ν.toMeasure.real {1} = 1 := by
    simp [Measure.real, PMF.toMeasure_apply_singleton ν 1 (measurableSet_singleton 1), h1]
  rw [h1_real, one_mul, pow_one, show 1 - (1 - x⁻¹) = x⁻¹ by ring, inv_inv] at h_ev
  exact hx_pos.ne' ((mul_eq_zero.mp (by linarith : (x⁻¹) ^ (γ + 1) * L x = 0)).resolve_left
    (Real.rpow_pos_of_pos (inv_pos.mpr (zero_lt_one.trans_le hx1)) _).ne')

/-- Positivity $L(x) > 0$ for all $x \ge 1$ under the regularly varying critical expansion. -/
theorem pos_of_pgf_rpow {ν : PMF ℕ} {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (L : ℝ → ℝ) (hL : Asymptotics.IsSlowlyVarying L)
    (hpgf : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      TauCeti.Probability.pgf id ν.toMeasure s = s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹) :
    ∀ x ≥ (1 : ℝ), 0 < L x := fun x hx ↦ by
  have hs := one_sub_inv_mem_Ico hx
  have hlt := sub_lt_pgf_of_isCritical (offspringMean_eq_one_of_pgf_rpow ν hγ hL hpgf)
    (lt_one_apply_one_of_pgf_rpow hγ hL hpgf) hs
  rw [hpgf (1 - x⁻¹) hs, show 1 - (1 - x⁻¹) = x⁻¹ by ring, inv_inv] at hlt
  exact pos_of_mul_pos_right (by linarith : 0 < (x⁻¹) ^ (γ + 1) * L x)
    (Real.rpow_nonneg (inv_nonneg.mpr (zero_lt_one.trans_le hx).le) _)

/-- Integral representation $V(x) = \int_1^x v^{\gamma - 1} L(v)^{-1}\,\mathrm{d}v$, $x \ge 1$. -/
theorem branchingScaleV_eq_integral (ν : PMF ℕ) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (hpgf : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      TauCeti.Probability.pgf id ν.toMeasure s = s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹)
    {x : ℝ} (hx : 1 ≤ x) :
    branchingScaleV ν x = ∫ v in (1 : ℝ)..x, v ^ (γ - 1) / L v := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb : 0 ≤ 1 - x⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx)
  have hL_cont := continuousOn_of_pgf_rpow hpgf; have hL_pos := pos_of_pgf_rpow hγ L hL hpgf
  let φ : ℝ → ℝ := fun u ↦ (1 - u)⁻¹; let φ' : ℝ → ℝ := fun u ↦ ((1 - u) ^ 2)⁻¹
  let g : ℝ → ℝ := fun v ↦ v ^ (γ - 1) / L v
  have hφ_deriv : ∀ u ∈ uIcc (0 : ℝ) (1 - x⁻¹), HasDerivAt φ (φ' u) u := fun u hu ↦ by
    rw [uIcc_of_le hb] at hu
    exact (((hasDerivAt_id u).const_sub 1).inv (by linarith [hu.2, inv_pos.mpr hx0] :
      0 < 1 - u).ne').congr_deriv (by simp [φ'])
  have hφ'_cont : ContinuousOn φ' (uIcc (0 : ℝ) (1 - x⁻¹)) := by
    rw [uIcc_of_le hb]
    exact ContinuousOn.inv₀ ((continuousOn_const.sub continuousOn_id).pow 2) fun u hu ↦
      pow_ne_zero 2 (by linarith [hu.2, inv_pos.mpr hx0] : 0 < 1 - u).ne'
  have hg_cont : ContinuousOn g (φ '' uIcc (0 : ℝ) (1 - x⁻¹)) := by
    refine (ContinuousOn.div (s := Icc 1 x)
      (continuousOn_id.rpow_const fun v hv ↦ Or.inl (zero_lt_one.trans_le hv.1).ne')
      (hL_cont.mono Icc_subset_Ici_self) fun v hv ↦ (hL_pos v hv.1).ne').mono ?_
    rintro v ⟨u, hu, rfl⟩
    have hm : 0 ≤ u ∧ u ≤ 1 - x⁻¹ :=
      (Set.mem_uIcc.mp hu).elim (fun h ↦ h) fun h ↦ ⟨hb.trans h.1, h.2.trans hb⟩
    have h1u : 0 < 1 - u := by linarith [hm.2, inv_pos.mpr hx0]
    exact ⟨(one_le_inv₀ h1u).mpr (by linarith [hm.1]),
      (inv_le_comm₀ h1u hx0).mpr (by linarith [hm.2])⟩
  have h_cov := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
  rw [show φ 0 = 1 by simp [φ], show φ (1 - x⁻¹) = x by
    change (1 - (1 - x⁻¹))⁻¹ = x; rw [show (1 : ℝ) - (1 - x⁻¹) = x⁻¹ by ring, inv_inv]] at h_cov
  rw [← h_cov, branchingScaleV_def, branchingInvariantPGF_def]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hm : u ∈ Set.Ico (0 : ℝ) 1 := (Set.mem_uIcc.mp hu).elim
    (fun h ↦ ⟨h.1, by linarith [h.2, inv_pos.mpr hx0]⟩)
    fun h ↦ ⟨hb.trans h.1, by linarith [h.2.trans hb, inv_pos.mpr hx0]⟩
  have h1u : 0 < 1 - u := sub_pos.mpr hm.2
  rw [hpgf u hm]
  have h_pow : ((1 - u)⁻¹) ^ (γ - 1) * ((1 - u) ^ 2)⁻¹ = ((1 - u) ^ (γ + 1))⁻¹ := by
    rw [Real.inv_rpow h1u.le, ← mul_inv, ← Real.rpow_natCast (1 - u) 2, ← Real.rpow_add h1u]
    congr 2; ring
  calc (u + (1 - u) ^ (γ + 1) * L (1 - u)⁻¹ - u)⁻¹
      = ((1 - u) ^ (γ + 1))⁻¹ / L (1 - u)⁻¹ := by rw [add_sub_cancel_left, mul_inv, div_eq_mul_inv]
    _ = g (φ u) * φ' u := by rw [← h_pow]; dsimp only [g, φ, φ']; ring

/-- Regular variation of `ProbabilityTheory.branchingScaleV` of index $\gamma$ at $+\infty$. -/
theorem isRegularlyVarying_branchingScaleV (ν : PMF ℕ) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (hpgf : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      TauCeti.Probability.pgf id ν.toMeasure s = s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹) :
    Asymptotics.IsRegularlyVarying (branchingScaleV ν) γ := by
  have hL_cont := continuousOn_of_pgf_rpow hpgf; have hL_pos := pos_of_pgf_rpow hγ L hL hpgf
  let L₁ : ℝ → ℝ := fun v ↦ if 1 ≤ v then (L v)⁻¹ else 0
  have hL₁_meas : Measurable L₁ := by
    rw [show L₁ = (Ici (1 : ℝ)).indicator (fun v ↦ (L (max v 1))⁻¹) from by
      ext v; by_cases hv : 1 ≤ v <;> simp [L₁, hv]]
    exact ((hL_cont.inv₀ fun v hv ↦ (hL_pos v hv).ne').comp_continuous
      (continuous_id.max continuous_const) fun v ↦ le_max_right v 1).measurable.indicator
      measurableSet_Ici
  have hloc : LocallyIntegrableOn (fun v ↦ v ^ (γ - 1) * L₁ v) (Ici 1) volume :=
    ((continuousOn_id.rpow_const fun v hv ↦ Or.inl (zero_lt_one.trans_le hv).ne').mul
      ((hL_cont.inv₀ fun v hv ↦ (hL_pos v hv).ne').congr
        (fun v (hv : 1 ≤ v) ↦ ite_eq_left hv))).locallyIntegrableOn measurableSet_Ici
  have h_kar := (hL.inv.congr ((eventually_ge_atTop (1 : ℝ)).mono
    fun v hv ↦ (ite_eq_left hv).symm)).isEquivalent_integral_rpow_mul hL₁_meas
    (by linarith [hγ.1] : -1 < γ - 1) zero_lt_one hloc
  have h_V_eq : (fun x ↦ ∫ v in (1 : ℝ)..x, v ^ (γ - 1) * L₁ v) =ᶠ[atTop] branchingScaleV ν := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [branchingScaleV_eq_integral ν hγ hL hpgf hx]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_; dsimp only [L₁]
    rw [ite_eq_left ((Set.mem_uIcc.mp hv).elim (fun h ↦ h.1) fun h ↦ hx.trans h.1), div_eq_mul_inv]
  have h_rhs_eq : (fun x ↦ x ^ (γ - 1 + 1) * L₁ x / (γ - 1 + 1)) =ᶠ[atTop]
      fun x ↦ x ^ γ * (γ * L x)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [L₁]; rw [ite_eq_left hx, show γ - 1 + 1 = γ by ring]; ring
  exact ((hL.const_mul hγ.1).inv.rpow_mul γ).of_isEquivalent
    ((h_kar.congr_left h_V_eq).trans h_rhs_eq.isEquivalent)

/-- Divergence $\lim_{y \to +\infty} W(y) = +\infty$ under the regularly varying critical
expansion. -/
theorem tendsto_branchingScaleW_atTop (ν : PMF ℕ) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (hpgf : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      TauCeti.Probability.pgf id ν.toMeasure s = s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹) :
    Tendsto (branchingScaleW ν) atTop atTop :=
  tendsto_branchingScaleW_atTop_of_isCritical
    (offspringMean_eq_one_of_pgf_rpow ν hγ hL hpgf) (lt_one_apply_one_of_pgf_rpow hγ hL hpgf)

/-- Regular variation of `ProbabilityTheory.branchingScaleW` of index $\gamma^{-1}$ at $+\infty$. -/
theorem isRegularlyVarying_branchingScaleW (ν : PMF ℕ) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    {L : ℝ → ℝ} (hL : Asymptotics.IsSlowlyVarying L)
    (hpgf : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      TauCeti.Probability.pgf id ν.toMeasure s = s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹) :
    Asymptotics.IsRegularlyVarying (branchingScaleW ν) γ⁻¹ := by
  have hmean := offspringMean_eq_one_of_pgf_rpow ν hγ hL hpgf
  have h1 := lt_one_apply_one_of_pgf_rpow hγ hL hpgf
  let V₁ : ℝ → ℝ := fun x ↦ if 1 ≤ x then branchingScaleV ν x else 0
  have hV₁_mono : Monotone V₁ := fun x₁ x₂ hx ↦ by
    dsimp only [V₁]; split_ifs with h₁ h₂ h₃
    · exact (strictMonoOn_branchingScaleV hmean h1).monotoneOn h₁ h₂ hx
    · exact absurd (h₁.trans hx) h₂
    · rw [← branchingScaleV_one ν]
      exact (strictMonoOn_branchingScaleV hmean h1).monotoneOn le_rfl h₃ h₃
    · exact le_rfl
  have hinv : Asymptotics.IsAsymptoticInverseAtTop V₁ (branchingScaleW ν) := by
    refine ⟨tendsto_branchingScaleW_atTop ν hγ hL hpgf, EventuallyEq.isEquivalent ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy; dsimp only [V₁, id_eq]
    rw [ite_eq_left (one_le_branchingScaleW ν y), branchingScaleV_branchingScaleW hmean h1 hy]
  simpa only [one_div] using ((isRegularlyVarying_branchingScaleV ν hγ hL hpgf).congr
    ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
      (ite_eq_left hx).symm)).isRegularlyVarying_of_comp_isEquivalent_id
    hV₁_mono.measurable hγ.1 hinv

end RegularlyVaryingTailRegime

/-! ### 3. Critical Binary Offspring Law -/

section CriticalBinaryOffspringLaw

/-- Critical binary offspring law
$\nu_{\mathrm{bin}} = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$. -/
@[expose] def criticalBinaryPMF : PMF ℕ :=
  ⟨fun n ↦ if n = 0 ∨ n = 2 then (2⁻¹ : ℝ≥0∞) else 0, by
    rw [show (1 : ℝ≥0∞) = ∑ n ∈ Finset.range 3, (if n = 0 ∨ n = 2 then (2⁻¹ : ℝ≥0∞) else 0) from
      by simp [Finset.sum_range_succ, ENNReal.inv_two_add_inv_two]]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦
      ite_eq_right (fun h ↦ by simp only [Finset.mem_range, not_lt] at hn; omega)⟩

/-- Pointwise evaluation of `ProbabilityTheory.criticalBinaryPMF`. -/
@[simp, grind =] theorem criticalBinaryPMF_apply (n : ℕ) :
    criticalBinaryPMF n = if n = 0 ∨ n = 2 then (2⁻¹ : ℝ≥0∞) else 0 := rfl

/-- Exact generating function identity for `ProbabilityTheory.criticalBinaryPMF`. -/
theorem pgf_criticalBinaryPMF (s : ℝ) :
    TauCeti.Probability.pgf id criticalBinaryPMF.toMeasure s =
      s + (1 - s) ^ ((1 : ℝ) + 1) * (1 / 2 : ℝ) := by
  have hmeas : criticalBinaryPMF.toMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2 := by
    refine Measure.ext_iff_singleton.mpr fun n ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton n)]
    change (if n = 0 ∨ n = 2 then (2⁻¹ : ℝ≥0∞) else 0) = _
    rcases n with _ | _ | _ | n <;> simp
  rw [TauCeti.Probability.pgf_def, hmeas, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  · simp only [id_eq, pow_zero, pow_succ, one_mul, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num; ring
  · exact (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  · exact (integrable_dirac (by norm_num)).smul_measure (by norm_num)

end CriticalBinaryOffspringLaw

end ProbabilityTheory
