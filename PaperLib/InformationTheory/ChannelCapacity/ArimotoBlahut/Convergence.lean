module

public import PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Basic

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Kullback–Leibler Telescoping, Sublinear and Pre-Approximation Rates, and Asymptotic Convergence

This module establishes the global convergence theory of the Arimoto–Blahut algorithm on finite
alphabets:

1. **Exact Kullback–Leibler telescoping identity** (`discreteKLDiv_arimotoBlahutStep_sub`): for any
   `p_star ∈ optimalInputSet W` and any input distribution `p` with `p_star.support ⊆ p.support`,
   $$
     D_{\mathrm{KL}}(p^* \Vert T_W(p)) - D_{\mathrm{KL}}(p^* \Vert p)
       = -\mathrm{arimotoBlahutGap}\,W\,p - D_{\mathrm{KL}}(p^* W \Vert p W),
   $$
   yielding strict KL descent by `ε` whenever `ε < arimotoBlahutGap W p`
   (`discreteKLDiv_arimotoBlahutStep_lt_sub`).
2. **Arimoto's $O(\log |X| / t)$ sublinear rate** (`arimotoBlahutGap_arimotoBlahutSeq_le_div`,
   `arimotoBlahutGap_uniform_le_log_card_div`): for all $t \ge 1$,
   $$
     0 \le (\log 2)(C(W) - I(p^t, W)) \le \mathrm{arimotoBlahutGap}\,W\,(p^t)
       \le \frac{D_{\mathrm{KL}}(p^* \Vert p^0)}{t} \le \frac{\log |X|}{t}.
   $$
3. **Channel-independent inverse-exponential pre-approximation rate**
   (`arimotoBlahutGap_arimotoBlahutSeq_le_geometric`, `arimotoBlahutGap_uniform_le_geometric`,
   `arimotoBlahutGap_lt_of_nat_floor_le`): prior to reaching an $\varepsilon$-optimal distribution,
   both $D_{\mathrm{KL}}(p^* \Vert p^t)$ and $\mathrm{arimotoBlahutGap}\,W\,(p^t)$ decay at most
   as $\log |X| / c^t$ with $c = \log |X| / (\log |X| - \varepsilon) > 1$, and an
   $\varepsilon$-optimal iterate is reached within $\lfloor \log |X| / \varepsilon \rfloor + 1$
   steps.
4. **Global asymptotic convergence** (`exists_mem_optimalInputSet_tendsto_arimotoBlahutSeq`,
   `tendsto_arimotoBlahutSeq_of_unique`): from any full-support initialization, the sequence
   converges in both `pmfL1Dist` and `discreteKLDiv` to an element of `optimalInputSet W` (and to
   the unique optimizer whenever `optimalInputSet W = {p_star}`).

## Main declarations

- `InformationTheory.discreteKLDiv_arimotoBlahutStep_sub`,
  `InformationTheory.discreteKLDiv_arimotoBlahutStep_le_sub`,
  `InformationTheory.discreteKLDiv_arimotoBlahutStep_lt_sub`,
  `InformationTheory.arimotoBlahutGap_le_discreteKLDiv`,
  `InformationTheory.discreteKLDiv_arimotoBlahutSeq_antitone`.
- `InformationTheory.arimotoBlahutGap_arimotoBlahutSeq_le_div`,
  `InformationTheory.mul_infoCapacity_sub_mul_channelMutualInfo_arimotoBlahutSeq_le_div`,
  `InformationTheory.arimotoBlahutGap_uniform_le_log_card_div`.
- `InformationTheory.discreteKLDiv_arimotoBlahutSeq_le_geometric`,
  `InformationTheory.arimotoBlahutGap_arimotoBlahutSeq_le_geometric`,
  `InformationTheory.arimotoBlahutGap_uniform_le_geometric`,
  `InformationTheory.arimotoBlahutGap_lt_of_nat_floor_le`.
- `InformationTheory.tendsto_channelMutualInfo_arimotoBlahutSeq`,
  `InformationTheory.exists_mem_optimalInputSet_tendsto_arimotoBlahutSeq`,
  `InformationTheory.tendsto_arimotoBlahutSeq_of_unique`.

## References

* Michail Fasoulakis, Konstantinos Varsos, Apostolos Traganitis, *Revisit the Arimoto-Blahut
  algorithm: New Analysis with Approximation*, arXiv:2407.06013 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section VariationalAndPinsker

variable {X Y : Type*}

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private def channelMutualInfoNat [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) : ℝ :=
  Real.log 2 * channelMutualInfo p W

private lemma channelMutualInfoNat_def [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W = Real.log 2 * channelMutualInfo p W := rfl

private lemma channelMutualInfoNat_eq_sub [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      pmfShannonEntropyReal (channelOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) := by
  rw [channelMutualInfoNat_def, channelMutualInfo_def, mul_div_cancel₀ _ log_two_pos.ne']

private lemma channelMutualInfoNat_eq_sum [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      ∑ x : X, ∑ y : Y,
        (p x).toReal * (W x y).toReal *
          Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) := by
  rw [channelMutualInfoNat_def, channelMutualInfo_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.logb]
  have h2 : Real.log 2 ≠ 0 := log_two_pos.ne'
  field_simp

private def infoCapacityNat [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  Real.log 2 * infoCapacity W

private lemma infoCapacityNat_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    infoCapacityNat W = Real.log 2 * infoCapacity W := rfl

private lemma channelMutualInfoNat_le_infoCapacityNat [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) : channelMutualInfoNat p W ≤ infoCapacityNat W :=
  mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity p W) log_two_pos.le

private lemma mem_optimalInputSet_iff_nat [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p : PMF X} : p ∈ optimalInputSet W ↔ channelMutualInfoNat p W = infoCapacityNat W := by
  rw [mem_optimalInputSet_iff, channelMutualInfoNat_def, infoCapacityNat_def,
    mul_right_inj' log_two_pos.ne']

/-- Blahut's variational identity (private helper). -/
private lemma channelMutualInfoNat_eq_sum_discreteKLDiv_sub [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) (q : PMF Y)
    (hq : ∀ x : X, ∀ y : Y, p x ≠ 0 → W x y ≠ 0 → q y ≠ 0) :
    channelMutualInfoNat p W =
      (∑ x : X, (p x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (q y).toReal)) -
        discreteKLDiv (fun y ↦ (channelOutputPMF p W y).toReal) (fun y ↦ (q y).toReal) := by
  rw [channelMutualInfoNat_eq_sum]
  have hsum_x : (∑ x : X, (p x).toReal *
      discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (q y).toReal)) =
      ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal *
        Real.log ((W x y).toReal / (q y).toReal) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm
  have hsum_y : discreteKLDiv (fun y ↦ (channelOutputPMF p W y).toReal) (fun y ↦ (q y).toReal) =
      ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal *
        Real.log ((channelOutputPMF p W y).toReal / (q y).toReal) := by
    rw [discreteKLDiv_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [toReal_channelOutputPMF_apply, Finset.sum_mul]
  rw [hsum_x, hsum_y, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · by_cases hwy : W x y = 0
    · simp [hwy]
    · have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hwy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hwy ((W x).apply_ne_top y)
      have hqy_pos : 0 < (q y).toReal := ENNReal.toReal_pos (hq x y hpx hwy) (q.apply_ne_top y)
      have hpwy_pos : 0 < (channelOutputPMF p W y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact lt_of_lt_of_le (mul_pos hpx_pos hwy_pos)
          (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ x))
      have hlog : Real.log ((W x y).toReal / (q y).toReal) -
          Real.log ((channelOutputPMF p W y).toReal / (q y).toReal) =
          Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) := by
        rw [Real.log_div hwy_pos.ne' hqy_pos.ne', Real.log_div hpwy_pos.ne' hqy_pos.ne',
          Real.log_div hwy_pos.ne' hpwy_pos.ne']
        ring
      rw [← mul_sub, hlog]

private lemma pmf_ac_iff_support_subset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : PMF α) : p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hx ⊢
    intro hqx
    apply hx
    have hq0 : q.toMeasure {x} = 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
    have hp0 := hac hq0
    rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
  · rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hqs x
      have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
      simp [hxs, hpx]
    · simp [hxs]

private lemma toReal_klDiv_pmf_eq_discreteKLDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  have hac : p.toMeasure ≪ q.toMeasure := (pmf_ac_iff_support_subset p q).2 hsub
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite,
    discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hpx : p x = 0
  · have hp_real0 : (p.toMeasure).real {x} = 0 := by
      rw [measureReal_def, p.toMeasure_apply_singleton x (measurableSet_singleton x), hpx,
        ENNReal.toReal_zero]
    simp [hpx, hp_real0]
  · have hq_meas : q.toMeasure {x} ≠ 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
      exact hsub ((p.mem_support_iff x).2 hpx)
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hq_meas (measure_ne_top _ _),
      measureReal_def, measureReal_def,
      p.toMeasure_apply_singleton x (measurableSet_singleton x),
      q.toMeasure_apply_singleton x (measurableSet_singleton x)]

private lemma pmfL1Dist_sq_le_two_mul_discreteKLDiv {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    pmfL1Dist p q ^ 2 ≤ 2 * discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hac : p.toMeasure ≪ q.toMeasure := (pmf_ac_iff_support_subset p q).2 hsub
  have hfin : klDiv p.toMeasure q.toMeasure ≠ ∞ := klDiv_ne_top hac Integrable.of_finite
  have hpinsker := probTvDist_le_sqrt_half_klDiv hfin
  rw [toReal_klDiv_pmf_eq_discreteKLDiv hsub] at hpinsker
  have hl1_eq : pmfL1Dist p q = 2 * probTvDist p.toMeasure q.toMeasure := by
    rw [probTvDist_eq_half_sum_abs p.toMeasure q.toMeasure, pmfL1Dist_def]
    have hsum : (∑ x : α, |(p.toMeasure).real {x} - (q.toMeasure).real {x}|) =
        ∑ x : α, |(p x).toReal - (q x).toReal| :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [measureReal_def, measureReal_def,
          p.toMeasure_apply_singleton x (measurableSet_singleton x),
          q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    rw [hsum]
    ring
  have hkl_nn : 0 ≤ discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      p.sum_toReal_eq_one q.sum_toReal_eq_one fun x hx ↦ by
        have hqx0 : q x = 0 := ((ENNReal.toReal_eq_zero_iff (q x)).1 hx).resolve_right
          (q.apply_ne_top x)
        have hpx0 : p x = 0 := not_ne_iff.1 fun hne ↦
          (q.apply_eq_zero_iff x).1 hqx0 (hsub ((p.mem_support_iff x).2 hne))
        simp [hpx0]
  have hsq : probTvDist p.toMeasure q.toMeasure ^ 2 ≤
      discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) / 2 := by
    calc probTvDist p.toMeasure q.toMeasure ^ 2
        ≤ (√(discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) / 2)) ^ 2 :=
          pow_le_pow_left₀ (probTvDist_nonneg _ _) hpinsker 2
      _ = discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) / 2 :=
          Real.sq_sqrt (by positivity)
  rw [hl1_eq]
  linarith

private lemma pmfL1Dist_le_sqrt_two_mul_discreteKLDiv {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    pmfL1Dist p q ≤ √(2 * discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) := by
  calc pmfL1Dist p q
      = √(pmfL1Dist p q ^ 2) := (Real.sqrt_sq (pmfL1Dist_nonneg p q)).symm
    _ ≤ √(2 * discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) :=
        Real.sqrt_le_sqrt (pmfL1Dist_sq_le_two_mul_discreteKLDiv hsub)

end VariationalAndPinsker

/-! ### Kullback–Leibler telescoping identity and strict descent -/

section TelescopingAndDescent

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Kullback–Leibler telescoping identity**: for any capacity-achieving input distribution
`p_star ∈ optimalInputSet W` and any input distribution `p : PMF X` satisfying
`p_star.support ⊆ p.support`,
$$
  D_{\mathrm{KL}}(p^* \Vert T_W(p)) - D_{\mathrm{KL}}(p^* \Vert p) =
    -\mathrm{arimotoBlahutGap}\,W\,p - D_{\mathrm{KL}}(p^* W \Vert p W).
$$ -/
theorem discreteKLDiv_arimotoBlahutStep_sub {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {p : PMF X} (hsub : p_star.support ⊆ p.support) :
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutStep W p x).toReal) -
        discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p x).toReal) =
      -arimotoBlahutGap W p -
        discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal) := by
  set p' := arimotoBlahutStep W p
  set Z : ℝ := ∑ x : X, arimotoBlahutWeight W p x
  have hZ_pos : 0 < Z := sum_arimotoBlahutWeight_pos W p
  have hp_of_star : ∀ x : X, p_star x ≠ 0 → p x ≠ 0 := fun x hx ↦
    (p.mem_support_iff x).1 (hsub ((p_star.mem_support_iff x).2 hx))
  have hdiff_x :
      discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p' x).toReal) -
        discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p x).toReal) =
      arimotoBlahutAuxCap W p -
        ∑ x : X, (p_star x).toReal *
          discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) := by
    rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ x : X,
        (p_star x).toReal * Real.log ((p_star x).toReal / (p' x).toReal) -
          (p_star x).toReal * Real.log ((p_star x).toReal / (p x).toReal) =
          (p_star x).toReal * Real.log Z -
            (p_star x).toReal *
              discreteKLDiv (fun y ↦ (W x y).toReal)
                (fun y ↦ (channelOutputPMF p W y).toReal) := fun x ↦ by
      by_cases hx : p_star x = 0
      · simp [hx]
      · have hx_p : p x ≠ 0 := hp_of_star x hx
        have hx_p' : p' x ≠ 0 := (arimotoBlahutStep_ne_zero_iff W p x).2 hx_p
        have hpx_star : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
        have hpx : 0 < (p x).toReal := ENNReal.toReal_pos hx_p (p.apply_ne_top x)
        have hpx' : 0 < (p' x).toReal := ENNReal.toReal_pos hx_p' (p'.apply_ne_top x)
        set D_x : ℝ :=
          discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal)
        have hstep : (p' x).toReal = (p x).toReal * Real.exp D_x / Z := by
          rw [toReal_arimotoBlahutStep_apply, arimotoBlahutWeight_def]
        have hlog1 : Real.log ((p_star x).toReal / (p' x).toReal) =
            Real.log (p_star x).toReal - (Real.log (p x).toReal + D_x - Real.log Z) := by
          rw [Real.log_div hpx_star.ne' hpx'.ne', hstep,
            Real.log_div (mul_pos hpx (Real.exp_pos D_x)).ne' hZ_pos.ne',
            Real.log_mul hpx.ne' (Real.exp_pos D_x).ne', Real.log_exp]
        have hlog2 : Real.log ((p_star x).toReal / (p x).toReal) =
            Real.log (p_star x).toReal - Real.log (p x).toReal :=
          Real.log_div hpx_star.ne' hpx.ne'
        rw [hlog1, hlog2]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, p_star.sum_toReal_eq_one, one_mul,
      arimotoBlahutAuxCap_def]
    rfl
  have hmi_decomp :
      (∑ x : X, (p_star x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal)) =
      infoCapacityNat W +
        discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal) := by
    have hq_pos : ∀ x : X, ∀ y : Y, p_star x ≠ 0 → W x y ≠ 0 → channelOutputPMF p W y ≠ 0 := by
      intro x y hx hwy hq0
      have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hp_of_star x hx) (p.apply_ne_top x)
      have hwy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hwy ((W x).apply_ne_top y)
      have hle : (p x).toReal * (W x y).toReal ≤ (channelOutputPMF p W y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
      have h0 : (channelOutputPMF p W y).toReal = 0 := by simp [hq0]
      linarith [mul_pos hpx_pos hwy_pos]
    have hmi := channelMutualInfoNat_eq_sum_discreteKLDiv_sub p_star W (channelOutputPMF p W) hq_pos
    rw [(mem_optimalInputSet_iff_nat).1 hp_opt] at hmi
    linarith
  rw [hdiff_x, hmi_decomp, arimotoBlahutGap_def, infoCapacityNat_def]
  ring

omit [Fintype X] in
/-- Nonnegativity of `discreteKLDiv (p_star W) (p W)` whenever `p_star.support ⊆ p.support`. -/
private lemma discreteKLDiv_output_nonneg {W : DiscreteChannel X Y} {p_star p : PMF X}
    (hsub : p_star.support ⊆ p.support) :
    0 ≤ discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
      (fun y ↦ (channelOutputPMF p W y).toReal) := by
  refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (channelOutputPMF p_star W).sum_toReal_eq_one (channelOutputPMF p W).sum_toReal_eq_one
    fun y hy ↦ ?_
  have hq0 : channelOutputPMF p W y = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 hy).resolve_right ((channelOutputPMF p W).apply_ne_top y)
  have hq_tsum : (∑' x : X, p x * W x y) = 0 := by
    simpa [channelOutputPMF_def, PMF.bind_apply] using hq0
  have hterm0 : ∀ x : X, p_star x * W x y = 0 := fun x ↦ by
    by_cases hx : p_star x = 0
    · simp [hx]
    · have hpx : p x ≠ 0 := (p.mem_support_iff x).1 (hsub ((p_star.mem_support_iff x).2 hx))
      have hprod0 : p x * W x y = 0 := (tsum_eq_zero_iff.1 hq_tsum) x
      have hwy0 : W x y = 0 := (mul_eq_zero.1 hprod0).resolve_left hpx
      simp [hwy0]
  have hstar0 : channelOutputPMF p_star W y = 0 := by
    rw [channelOutputPMF_def, PMF.bind_apply]
    exact tsum_eq_zero_iff.mpr hterm0
  simp [hstar0]

/-- Single-step KL divergence inequality: for `p_star ∈ optimalInputSet W` and `p : PMF X` with
`p_star.support ⊆ p.support`,
`discreteKLDiv p_star (arimotoBlahutStep W p) ≤ discreteKLDiv p_star p - arimotoBlahutGap W p`.
-/
theorem discreteKLDiv_arimotoBlahutStep_le_sub {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {p : PMF X} (hsub : p_star.support ⊆ p.support) :
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutStep W p x).toReal) ≤
      discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p x).toReal) -
        arimotoBlahutGap W p := by
  linarith [discreteKLDiv_arimotoBlahutStep_sub hp_opt hsub,
    discreteKLDiv_output_nonneg (W := W) hsub]

/-- **Strict KL descent by $\varepsilon$**: if `ε < arimotoBlahutGap W p` and
`p_star.support ⊆ p.support`, then
`discreteKLDiv p_star (arimotoBlahutStep W p) < discreteKLDiv p_star p - ε`. -/
theorem discreteKLDiv_arimotoBlahutStep_lt_sub {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {p : PMF X} (hsub : p_star.support ⊆ p.support)
    {ε : ℝ} (hε : ε < arimotoBlahutGap W p) :
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutStep W p x).toReal) <
      discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p x).toReal) - ε := by
  linarith [discreteKLDiv_arimotoBlahutStep_le_sub hp_opt hsub]

/-- Nonnegativity of `discreteKLDiv p_star p` whenever `p_star.support ⊆ p.support`. -/
private lemma discreteKLDiv_input_nonneg {p_star p : PMF X} (hsub : p_star.support ⊆ p.support) :
    0 ≤ discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p x).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p_star.sum_toReal_eq_one p.sum_toReal_eq_one fun x hx ↦ by
      have hp0 : p x = 0 := ((ENNReal.toReal_eq_zero_iff (p x)).1 hx).resolve_right
        (p.apply_ne_top x)
      have hstar0 : p_star x = 0 := not_ne_iff.1 fun hne ↦
        (p.apply_eq_zero_iff x).1 hp0 (hsub ((p_star.mem_support_iff x).2 hne))
      simp [hstar0]

/-- Upper bound `arimotoBlahutGap W p ≤ discreteKLDiv p_star p` whenever
`p_star ∈ optimalInputSet W` and `p_star.support ⊆ p.support`. -/
theorem arimotoBlahutGap_le_discreteKLDiv {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {p : PMF X} (hsub : p_star.support ⊆ p.support) :
    arimotoBlahutGap W p ≤
      discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p x).toReal) := by
  have hsub_step : p_star.support ⊆ (arimotoBlahutStep W p).support :=
    hsub.trans (support_arimotoBlahutStep W p).symm.subset
  linarith [discreteKLDiv_arimotoBlahutStep_le_sub hp_opt hsub,
    discreteKLDiv_input_nonneg hsub_step]

/-- Monotone descent of `discreteKLDiv p_star (arimotoBlahutSeq W p₀ t)` whenever
`p_star ∈ optimalInputSet W` and `p_star.support ⊆ p₀.support`. -/
theorem discreteKLDiv_arimotoBlahutSeq_antitone {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X} (hsub : p_star.support ⊆ p₀.support) :
    Antitone (fun t ↦
      discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) :=
  antitone_nat_of_succ_le fun t ↦ by
    have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support :=
      hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset
    rw [arimotoBlahutSeq_succ]
    linarith [discreteKLDiv_arimotoBlahutStep_le_sub hp_opt hsub_t,
      arimotoBlahutGap_nonneg W (arimotoBlahutSeq W p₀ t)]

end TelescopingAndDescent

/-! ### Arimoto's sublinear $O(\log |X| / t)$ convergence rate -/

section SublinearRate

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma discreteKLDiv_uniformFintype_right [Nonempty X] (p : PMF X) :
    discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (PMF.uniformFintype X x).toReal) =
      Real.log (Fintype.card X) - pmfShannonEntropyReal p := by
  rw [discreteKLDiv_eq_sum, pmfShannonEntropyReal_def]
  have hterm : ∀ x : X,
      (p x).toReal * Real.log ((p x).toReal / (PMF.uniformFintype X x).toReal) =
        (p x).toReal * Real.log (Fintype.card X) - Real.negMulLog (p x).toReal := fun x ↦ by
    by_cases hx : p x = 0
    · simp [hx]
    · have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
      have hu_eq : (PMF.uniformFintype X x).toReal = (Fintype.card X : ℝ)⁻¹ := by
        simp [PMF.uniformFintype_apply]
      rw [hu_eq, div_inv_eq_mul, Real.log_mul hpx_pos.ne' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
        Real.negMulLog]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

private lemma discreteKLDiv_uniformFintype_right_le [Nonempty X] (p : PMF X) :
    discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (PMF.uniformFintype X x).toReal) ≤
      Real.log (Fintype.card X) := by
  rw [discreteKLDiv_uniformFintype_right]
  linarith [pmfShannonEntropyReal_nonneg p]

/-- **Arimoto's $O(1/t)$ sublinear rate for `arimotoBlahutGap`** from any initialization `p₀`
satisfying `p_star.support ⊆ p₀.support`: for all `t ≥ 1`,
`arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) ≤ discreteKLDiv p_star p₀ / t`. -/
theorem arimotoBlahutGap_arimotoBlahutSeq_le_div {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X} (hsub : p_star.support ⊆ p₀.support)
    {t : ℕ} (ht : 1 ≤ t) :
    arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) ≤
      discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) / t := by
  let d : ℕ → ℝ := fun s ↦
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ s x).toReal)
  have hstep : ∀ s : ℕ, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) ≤ d s - d (s + 1) :=
    fun s ↦ by
      have hsub_s : p_star.support ⊆ (arimotoBlahutSeq W p₀ s).support :=
        hsub.trans (support_arimotoBlahutSeq W p₀ s).symm.subset
      have hle := discreteKLDiv_arimotoBlahutStep_le_sub hp_opt hsub_s
      dsimp only [d]
      rw [arimotoBlahutSeq_succ]
      linarith
  have hsum_le : (∑ s ∈ Finset.range t, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s)) ≤
      d 0 - d t := by
    calc (∑ s ∈ Finset.range t, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s))
        ≤ ∑ s ∈ Finset.range t, (d s - d (s + 1)) :=
          Finset.sum_le_sum fun s _ ↦ hstep s
      _ = d 0 - d t := Finset.sum_range_sub' d t
  have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support :=
    hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset
  have hdt_nn : 0 ≤ d t := discreteKLDiv_input_nonneg hsub_t
  have hconst_le : (t : ℝ) * arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) ≤
      ∑ s ∈ Finset.range t, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) := by
    have hpt : ∀ s ∈ Finset.range t,
        arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) ≤
          arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) := fun s hs ↦
      arimotoBlahutGap_antitone W p₀ (Finset.mem_range.1 hs).le
    calc (t : ℝ) * arimotoBlahutGap W (arimotoBlahutSeq W p₀ t)
        = ∑ _s ∈ Finset.range t, arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range t, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) :=
          Finset.sum_le_sum hpt
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 ht
  rw [le_div_iff₀ ht_pos]
  dsimp only [d] at hsum_le hdt_nn
  rw [arimotoBlahutSeq_zero] at hsum_le
  linarith

/-- **Arimoto's $O(1/t)$ sublinear rate for mutual information** from any initialization `p₀`
satisfying `p_star.support ⊆ p₀.support`: for all `t ≥ 1`,
`Real.log 2 * infoCapacity W - Real.log 2 * channelMutualInfo (arimotoBlahutSeq W p₀ t) W ≤
  discreteKLDiv p_star p₀ / t`. -/
theorem mul_infoCapacity_sub_mul_channelMutualInfo_arimotoBlahutSeq_le_div
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W)
    {p₀ : PMF X} (hsub : p_star.support ⊆ p₀.support) {t : ℕ} (ht : 1 ≤ t) :
    Real.log 2 * infoCapacity W -
        Real.log 2 * channelMutualInfo (arimotoBlahutSeq W p₀ t) W ≤
      discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) / t := by
  change infoCapacityNat W - channelMutualInfoNat (arimotoBlahutSeq W p₀ t) W ≤
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) / t
  let d : ℕ → ℝ := fun s ↦
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ s x).toReal)
  have hstep : ∀ s : ℕ, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) ≤ d s - d (s + 1) :=
    fun s ↦ by
      have hsub_s : p_star.support ⊆ (arimotoBlahutSeq W p₀ s).support :=
        hsub.trans (support_arimotoBlahutSeq W p₀ s).symm.subset
      have hle := discreteKLDiv_arimotoBlahutStep_le_sub hp_opt hsub_s
      dsimp only [d]
      rw [arimotoBlahutSeq_succ]
      linarith
  have hsum_le : (∑ s ∈ Finset.range t, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s)) ≤
      d 0 - d t := by
    calc (∑ s ∈ Finset.range t, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s))
        ≤ ∑ s ∈ Finset.range t, (d s - d (s + 1)) :=
          Finset.sum_le_sum fun s _ ↦ hstep s
      _ = d 0 - d t := Finset.sum_range_sub' d t
  have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support :=
    hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset
  have hdt_nn : 0 ≤ d t := discreteKLDiv_input_nonneg hsub_t
  have hconst_le :
      (t : ℝ) * (infoCapacityNat W - channelMutualInfoNat (arimotoBlahutSeq W p₀ t) W) ≤
        ∑ s ∈ Finset.range t, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) := by
    have hpt : ∀ s ∈ Finset.range t,
        infoCapacityNat W - channelMutualInfoNat (arimotoBlahutSeq W p₀ t) W ≤
          arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) := fun s hs ↦ by
      have hmi_mono :
          channelMutualInfoNat (arimotoBlahutSeq W p₀ (s + 1)) W ≤
            channelMutualInfoNat (arimotoBlahutSeq W p₀ t) W :=
        mul_le_mul_of_nonneg_left
          (channelMutualInfo_arimotoBlahutSeq_monotone W p₀
            (Nat.succ_le_of_lt (Finset.mem_range.1 hs)))
          log_two_pos.le
      have hstep_gap :
          infoCapacityNat W - channelMutualInfoNat (arimotoBlahutSeq W p₀ (s + 1)) W ≤
            arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) := by
        rw [arimotoBlahutSeq_succ]
        exact mul_infoCapacity_sub_mul_channelMutualInfo_step_le W (arimotoBlahutSeq W p₀ s)
      linarith
    calc (t : ℝ) * (infoCapacityNat W - channelMutualInfoNat (arimotoBlahutSeq W p₀ t) W)
        = ∑ _s ∈ Finset.range t,
            (infoCapacityNat W - channelMutualInfoNat (arimotoBlahutSeq W p₀ t) W) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range t, arimotoBlahutGap W (arimotoBlahutSeq W p₀ s) :=
          Finset.sum_le_sum hpt
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 ht
  rw [le_div_iff₀ ht_pos]
  dsimp only [d] at hsum_le hdt_nn
  rw [arimotoBlahutSeq_zero] at hsum_le
  linarith

/-- **Arimoto's $O(\log |X| / t)$ sublinear rate from uniform initialization**: for any channel `W`
on a nonempty finite alphabet `X`, `p_star ∈ optimalInputSet W`, and integer `t ≥ 1`,
$$
  \mathrm{arimotoBlahutGap}\,W\,(p^t) \le \frac{\log |X| - H_{\mathbb{R}}(p^*)}{t} \le
    \frac{\log |X|}{t}.
$$ -/
theorem arimotoBlahutGap_uniform_le_log_card_div [Nonempty X] (W : DiscreteChannel X Y)
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {t : ℕ} (ht : 1 ≤ t) :
    arimotoBlahutGap W (arimotoBlahutSeq W (PMF.uniformFintype X) t) ≤
      Real.log (Fintype.card X) / t := by
  have hsub : p_star.support ⊆ (PMF.uniformFintype X).support := by simp
  have h1 := arimotoBlahutGap_arimotoBlahutSeq_le_div hp_opt hsub ht
  have h2 := discreteKLDiv_uniformFintype_right_le p_star
  exact h1.trans (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg t))

end SublinearRate

/-! ### Channel-independent inverse-exponential pre-approximation rate -/

section GeometricApproxRate

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Inverse-exponential KL contraction on the pre-approximation prefix**: if
`p_star ∈ optimalInputSet W`, `p_star.support ⊆ p₀.support`, `discreteKLDiv p_star p₀ ≤ D_bound`,
and `0 < ε < D_bound`, then setting `c := D_bound / (D_bound - ε) > 1`, every integer `t : ℕ`
satisfying `∀ s < t, ε ≤ arimotoBlahutGap W (arimotoBlahutSeq W p₀ s)` obeys
$$
  D_{\mathrm{KL}}(p^* \Vert p^t) \le \frac{D_{\mathrm{bound}}}{c^t}.
$$ -/
theorem discreteKLDiv_arimotoBlahutSeq_le_geometric {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X} (hsub : p_star.support ⊆ p₀.support)
    {D_bound ε : ℝ} (hD : discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) ≤
      D_bound)
    (hε_pos : 0 < ε) (hε_lt : ε < D_bound) (t : ℕ)
    (hpre : ∀ s < t, ε ≤ arimotoBlahutGap W (arimotoBlahutSeq W p₀ s)) :
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤
      D_bound / (D_bound / (D_bound - ε)) ^ t := by
  set c : ℝ := D_bound / (D_bound - ε)
  have hD_pos : 0 < D_bound := hε_pos.trans hε_lt
  have hden_pos : 0 < D_bound - ε := sub_pos.mpr hε_lt
  have hc_gt_one : 1 < c := (one_lt_div hden_pos).mpr (by linarith)
  induction t with
  | zero =>
    simpa using hD
  | succ t ih =>
    have ih' := ih fun s hs ↦ hpre s (Nat.lt_succ_of_lt hs)
    have hgap_ge : ε ≤ arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) :=
      hpre t (Nat.lt_succ_self t)
    have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support :=
      hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset
    have hd_nn : 0 ≤
        discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) :=
      discreteKLDiv_input_nonneg hsub_t
    have hd_le_D :
        discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤
          D_bound := by
      have hc_pow_ge : 1 ≤ c ^ t := one_le_pow₀ hc_gt_one.le
      exact ih'.trans (div_le_self hD_pos.le hc_pow_ge)
    have hstep := discreteKLDiv_arimotoBlahutStep_le_sub hp_opt hsub_t
    rw [← arimotoBlahutSeq_succ] at hstep
    have heps_ge :
        (ε / D_bound) *
          discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤
          ε := by
      calc (ε / D_bound) *
            discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)
          ≤ (ε / D_bound) * D_bound :=
            mul_le_mul_of_nonneg_left hd_le_D (div_nonneg hε_pos.le hD_pos.le)
        _ = ε := div_mul_cancel₀ ε hD_pos.ne'
    have hcontr :
        discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ (t + 1) x).toReal) ≤
          c⁻¹ *
            discreteKLDiv (fun x ↦ (p_star x).toReal)
              (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) := by
      have hc_inv : c⁻¹ = 1 - ε / D_bound := by
        dsimp only [c]
        field_simp [hD_pos.ne', hden_pos.ne']
      rw [hc_inv]
      linarith
    calc discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ (t + 1) x).toReal)
        ≤ c⁻¹ *
            discreteKLDiv (fun x ↦ (p_star x).toReal)
              (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) := hcontr
      _ ≤ c⁻¹ * (D_bound / c ^ t) := mul_le_mul_of_nonneg_left ih' (inv_nonneg.mpr (by positivity))
      _ = D_bound / c ^ (t + 1) := by rw [pow_succ']; ring

/-- **Inverse-exponential optimality-gap bound on the pre-approximation prefix**: under the
hypotheses of `discreteKLDiv_arimotoBlahutSeq_le_geometric`, every `t : ℕ` with
`∀ s < t, ε ≤ arimotoBlahutGap W (arimotoBlahutSeq W p₀ s)` satisfies
`arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) ≤ D_bound / c ^ t`. -/
theorem arimotoBlahutGap_arimotoBlahutSeq_le_geometric {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X}
    (hsub : p_star.support ⊆ p₀.support) {D_bound ε : ℝ}
    (hD : discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) ≤ D_bound)
    (hε_pos : 0 < ε) (hε_lt : ε < D_bound) (t : ℕ)
    (hpre : ∀ s < t, ε ≤ arimotoBlahutGap W (arimotoBlahutSeq W p₀ s)) :
    arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) ≤
      D_bound / (D_bound / (D_bound - ε)) ^ t := by
  have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support :=
    hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset
  exact (arimotoBlahutGap_le_discreteKLDiv hp_opt hsub_t).trans
    (discreteKLDiv_arimotoBlahutSeq_le_geometric hp_opt hsub hD hε_pos hε_lt t hpre)

/-- **Channel-independent inverse-exponential pre-approximation rate from uniform initialization**:
for any discrete channel `W : DiscreteChannel X Y` on a nonempty finite alphabet `X`, any
`0 < ε < Real.log (Fintype.card X)`, and `c := Real.log (Fintype.card X) /
(Real.log (Fintype.card X) - ε) > 1`, every `t : ℕ` prior to reaching an `ε`-optimal iterate
(i.e. `∀ s < t, ε ≤ arimotoBlahutGap W (arimotoBlahutSeq W (PMF.uniformFintype X) s)`) satisfies
$$
  \mathrm{arimotoBlahutGap}\,W\,(p^t) \le \frac{\log |X|}{c^t}.
$$ -/
theorem arimotoBlahutGap_uniform_le_geometric [Nonempty X] (W : DiscreteChannel X Y)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < Real.log (Fintype.card X)) (t : ℕ)
    (hpre : ∀ s < t, ε ≤ arimotoBlahutGap W (arimotoBlahutSeq W (PMF.uniformFintype X) s)) :
    arimotoBlahutGap W (arimotoBlahutSeq W (PMF.uniformFintype X) t) ≤
      Real.log (Fintype.card X) /
        (Real.log (Fintype.card X) / (Real.log (Fintype.card X) - ε)) ^ t := by
  obtain ⟨p_star, hp_opt⟩ := optimalInputSet_nonempty W
  have hsub : p_star.support ⊆ (PMF.uniformFintype X).support := by simp
  exact arimotoBlahutGap_arimotoBlahutSeq_le_geometric hp_opt hsub
    (discreteKLDiv_uniformFintype_right_le p_star) hε_pos hε_lt t hpre

/-- **Finite hitting-time bound for $\varepsilon$-optimality**: if `p_star ∈ optimalInputSet W`,
`p_star.support ⊆ p₀.support`, `discreteKLDiv p_star p₀ ≤ D_bound`, and `0 < ε`, then
`arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) < ε` for all
`t ≥ Nat.floor (D_bound / ε) + 1`. -/
theorem arimotoBlahutGap_lt_of_nat_floor_le {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X} (hsub : p_star.support ⊆ p₀.support)
    {D_bound ε : ℝ}
    (hD : discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) ≤ D_bound)
    (hε_pos : 0 < ε) {t : ℕ} (ht : Nat.floor (D_bound / ε) + 1 ≤ t) :
    arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) < ε := by
  have hT_pos : 1 ≤ Nat.floor (D_bound / ε) + 1 := Nat.le_add_left 1 _
  have hdiv_le := arimotoBlahutGap_arimotoBlahutSeq_le_div hp_opt hsub (hT_pos.trans ht)
  have hlt_nat : D_bound / ε < (Nat.floor (D_bound / ε) + 1 : ℕ) := by
    push_cast
    exact Nat.lt_floor_add_one (D_bound / ε)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (hT_pos.trans ht)
  have ht_gt : D_bound / ε < t :=
    hlt_nat.trans_le (by exact_mod_cast ht)
  have hD_lt : D_bound < ε * t := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε_pos).1 ht_gt
  have hkl_lt : discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) < ε * t :=
    hD.trans_lt hD_lt
  have hdiv_lt :
      discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) / t < ε :=
    (div_lt_iff₀ ht_pos).2 hkl_lt
  exact hdiv_le.trans_lt hdiv_lt

end GeometricApproxRate

/-! ### Global asymptotic convergence -/

section AsymptoticConvergence

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Asymptotic convergence of mutual information and optimality gap**: if
`p_star ∈ optimalInputSet W` and `p_star.support ⊆ p₀.support`, then
`channelMutualInfo (arimotoBlahutSeq W p₀ t) W → infoCapacity W` and
`arimotoBlahutGap W (arimotoBlahutSeq W p₀ t) → 0` as `t → ∞`. -/
theorem tendsto_channelMutualInfo_arimotoBlahutSeq {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X}
    (hsub : p_star.support ⊆ p₀.support) :
    Tendsto (fun t ↦ channelMutualInfo (arimotoBlahutSeq W p₀ t) W)
      atTop (𝓝 (infoCapacity W)) ∧
      Tendsto (fun t ↦ arimotoBlahutGap W (arimotoBlahutSeq W p₀ t)) atTop (𝓝 0) := by
  set D₀ : ℝ := discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal)
  have hgap_tendsto :
      Tendsto (fun t ↦ arimotoBlahutGap W (arimotoBlahutSeq W p₀ t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.floor (D₀ / ε) + 1, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (arimotoBlahutGap_nonneg W _)]
    exact arimotoBlahutGap_lt_of_nat_floor_le hp_opt hsub le_rfl hε ht
  have hmi_nat_tendsto :
      Tendsto (fun t ↦ channelMutualInfoNat (arimotoBlahutSeq W p₀ t) W)
        atTop (𝓝 (infoCapacityNat W)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.floor (D₀ / ε) + 2, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := Nat.lt_of_lt_of_le (Nat.succ_pos _) ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 ht_pos)
    have hk_ge : Nat.floor (D₀ / ε) + 1 ≤ k := Nat.succ_le_succ_iff.1 ht
    have hle1 : 0 ≤ infoCapacityNat W - channelMutualInfoNat (arimotoBlahutSeq W p₀ (k + 1)) W :=
      sub_nonneg.mpr (channelMutualInfoNat_le_infoCapacityNat _ W)
    have hle2 :
        infoCapacityNat W - channelMutualInfoNat (arimotoBlahutSeq W p₀ (k + 1)) W ≤
          arimotoBlahutGap W (arimotoBlahutSeq W p₀ k) := by
      rw [arimotoBlahutSeq_succ]
      exact mul_infoCapacity_sub_mul_channelMutualInfo_step_le W (arimotoBlahutSeq W p₀ k)
    have hlt3 : arimotoBlahutGap W (arimotoBlahutSeq W p₀ k) < ε :=
      arimotoBlahutGap_lt_of_nat_floor_le hp_opt hsub le_rfl hε hk_ge
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hle1]
    exact hle2.trans_lt hlt3
  have hmi_tendsto :
      Tendsto (fun t ↦ channelMutualInfo (arimotoBlahutSeq W p₀ t) W)
        atTop (𝓝 (infoCapacity W)) := by
    have hmul := (tendsto_const_nhds (x := (Real.log 2)⁻¹)).mul hmi_nat_tendsto
    simpa [channelMutualInfoNat_def, infoCapacityNat_def, inv_mul_cancel_left₀ log_two_pos.ne']
      using hmul
  exact ⟨hmi_tendsto, hgap_tendsto⟩

private lemma exists_subseq_tendsto_pmf {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X} (hsub : p_star.support ⊆ p₀.support) :
    ∃ (p_bar : PMF X) (φ : ℕ → ℕ),
      p_bar ∈ optimalInputSet W ∧
      StrictMono φ ∧
      ∀ x : X, Tendsto (fun k ↦ (arimotoBlahutSeq W p₀ (φ k) x).toReal)
        atTop (𝓝 (p_bar x).toReal) := by
  let w : ℕ → (X → ℝ) := fun t x ↦ (arimotoBlahutSeq W p₀ t x).toReal
  have hw_mem : ∀ t : ℕ, w t ∈ Set.Icc (0 : X → ℝ) 1 := fun t ↦
    ⟨fun _ ↦ ENNReal.toReal_nonneg,
      fun x ↦ ENNReal.toReal_mono ENNReal.one_ne_top ((arimotoBlahutSeq W p₀ t).coe_le_one x)⟩
  obtain ⟨w_bar, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hw_mem
  have hw_bar_nn : ∀ x : X, 0 ≤ w_bar x := fun x ↦
    ge_of_tendsto ((continuous_apply x).continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have hw_bar_sum : ∑ x : X, w_bar x = 1 := by
    have hsum_cont : Continuous (fun v : X → ℝ ↦ ∑ x : X, v x) := by fun_prop
    have hsum_tendsto : Tendsto (fun k ↦ ∑ x : X, w (φ k) x) atTop (𝓝 (∑ x : X, w_bar x)) :=
      hsum_cont.continuousAt.tendsto.comp hφ_lim
    have hconst : (fun k : ℕ ↦ ∑ x : X, w (φ k) x) = fun _ ↦ 1 := funext fun k ↦
      (arimotoBlahutSeq W p₀ (φ k)).sum_toReal_eq_one
    rw [hconst] at hsum_tendsto
    exact (tendsto_const_nhds_iff.1 hsum_tendsto).symm
  let p_bar : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (w_bar x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw_bar_nn x, hw_bar_sum, ENNReal.ofReal_one])
  have hp_bar_toReal : ∀ x : X, (p_bar x).toReal = w_bar x := fun x ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_bar_nn x)]
  let Φ : (X → ℝ) → ℝ := fun v ↦
    (∑ y : Y, Real.negMulLog (∑ x : X, v x * (W x y).toReal)) -
      ∑ x : X, v x * pmfShannonEntropyReal (W x)
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  have hΦ_pmf : ∀ p : PMF X, Φ (fun x ↦ (p x).toReal) = channelMutualInfoNat p W := fun p ↦ by
    dsimp [Φ]
    rw [channelMutualInfoNat_eq_sub, pmfShannonEntropyReal_def]
    simp_rw [← toReal_channelOutputPMF_apply]
  have hΦ_lim : Tendsto (fun k ↦ Φ (w (φ k))) atTop (𝓝 (Φ w_bar)) :=
    hΦ_cont.continuousAt.tendsto.comp hφ_lim
  have hmi_lim := ((tendsto_channelMutualInfo_arimotoBlahutSeq hp_opt hsub).1.const_mul
    (Real.log 2)).comp hφ_mono.tendsto_atTop
  have hΦ_eq_seq : (fun k ↦ Φ (w (φ k))) =
      (fun t ↦ channelMutualInfoNat (arimotoBlahutSeq W p₀ t) W) ∘ φ :=
    funext fun k ↦ hΦ_pmf (arimotoBlahutSeq W p₀ (φ k))
  rw [hΦ_eq_seq] at hΦ_lim
  have hp_bar_mi : channelMutualInfoNat p_bar W = infoCapacityNat W := by
    have heq : Φ w_bar = channelMutualInfoNat p_bar W := by
      have hw_eq : w_bar = fun x ↦ (p_bar x).toReal := funext fun x ↦ (hp_bar_toReal x).symm
      rw [hw_eq, hΦ_pmf p_bar]
    exact heq.symm.trans (tendsto_nhds_unique hΦ_lim hmi_lim)
  refine ⟨p_bar, φ, (mem_optimalInputSet_iff_nat).2 hp_bar_mi, hφ_mono, fun x ↦ ?_⟩
  rw [hp_bar_toReal]
  exact (continuous_apply x).continuousAt.tendsto.comp hφ_lim

private lemma tendsto_kl_and_l1_of_subseq {W : DiscreteChannel X Y} {p_bar p₀ : PMF X}
    (hp_bar_opt : p_bar ∈ optimalInputSet W) (hsub : p_bar.support ⊆ p₀.support)
    {φ : ℕ → ℕ}
    (hφ_lim : ∀ x : X, Tendsto (fun k ↦ (arimotoBlahutSeq W p₀ (φ k) x).toReal)
      atTop (𝓝 (p_bar x).toReal)) :
    Tendsto (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_bar) atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        discreteKLDiv (fun x ↦ (p_bar x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal))
        atTop (𝓝 0) := by
  let d : ℕ → ℝ := fun t ↦
    discreteKLDiv (fun x ↦ (p_bar x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)
  have hd_anti : Antitone d := discreteKLDiv_arimotoBlahutSeq_antitone hp_bar_opt hsub
  have hd_nn : ∀ t : ℕ, 0 ≤ d t := fun t ↦
    discreteKLDiv_input_nonneg (hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset)
  have hd_sub_lim : Tendsto (fun k ↦ d (φ k)) atTop (𝓝 0) := by
    have hterm : ∀ x : X,
        Tendsto (fun k ↦ (p_bar x).toReal *
          Real.log ((p_bar x).toReal / (arimotoBlahutSeq W p₀ (φ k) x).toReal))
          atTop (𝓝 0) := fun x ↦ by
      by_cases hx : p_bar x = 0
      · simp [hx]
      · have hpx_pos : 0 < (p_bar x).toReal := ENNReal.toReal_pos hx (p_bar.apply_ne_top x)
        have hcont : ContinuousAt
            (fun r : ℝ ↦ (p_bar x).toReal * Real.log ((p_bar x).toReal / r))
            (p_bar x).toReal := by
          refine ContinuousAt.mul continuousAt_const (ContinuousAt.log ?_ (by positivity))
          exact continuousAt_const.div continuousAt_id hpx_pos.ne'
        have h0 : (p_bar x).toReal * Real.log ((p_bar x).toReal / (p_bar x).toReal) = 0 := by
          simp [div_self hpx_pos.ne']
        have hlim := hcont.tendsto.comp (hφ_lim x)
        rw [h0] at hlim
        exact hlim
    have hsum_lim :
        Tendsto (fun k ↦ ∑ x : X, (p_bar x).toReal *
          Real.log ((p_bar x).toReal / (arimotoBlahutSeq W p₀ (φ k) x).toReal))
          atTop (𝓝 0) := by
      have hind : ∀ s : Finset X,
          Tendsto (fun k ↦ ∑ x ∈ s, (p_bar x).toReal *
            Real.log ((p_bar x).toReal / (arimotoBlahutSeq W p₀ (φ k) x).toReal))
            atTop (𝓝 0) := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hxs ih =>
          simp_rw [Finset.sum_insert hxs]
          simpa using (hterm x).add ih
      exact hind Finset.univ
    simpa [d, discreteKLDiv_eq_sum] using hsum_lim
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hd_sub_lim ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hd_sub_lim ε hε
    refine ⟨φ K, fun t ht ↦ ?_⟩
    have hle1 : d t ≤ d (φ K) := hd_anti ht
    have hlt2 : d (φ K) < ε := by
      have hk := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn (φ K))] at hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn t)]
    exact hle1.trans_lt hlt2
  have hl1_lim : Tendsto (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_bar) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t ↦ √(2 * d t)) atTop (𝓝 0) := by
      have h0 : √(2 * (0 : ℝ)) = 0 := by simp
      rw [← h0]
      exact (Real.continuous_sqrt.comp
        (continuous_const.mul continuous_id)).continuousAt.tendsto.comp hd_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun t ↦ pmfL1Dist_nonneg _ _) (fun t ↦ ?_)
    rw [pmfL1Dist_comm]
    exact pmfL1Dist_le_sqrt_two_mul_discreteKLDiv
      (hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset)
  exact ⟨hl1_lim, hd_lim⟩

/-- **Asymptotic convergence to the capacity-achieving input distribution** when
`optimalInputSet W = {p_star}` is a singleton and `p_star.support ⊆ p₀.support` (in particular
for any full-support initialization `p₀.support = Set.univ`):
$$
  \lim_{t \to \infty} \mathrm{pmfL1Dist}(p^t, p^*) = 0 \qquad \text{and} \qquad
  \lim_{t \to \infty} D_{\mathrm{KL}}(p^* \Vert p^t) = 0.
$$ -/
theorem tendsto_arimotoBlahutSeq_of_unique {W : DiscreteChannel X Y} {p_star : PMF X}
    (huniq : optimalInputSet W = {p_star}) {p₀ : PMF X} (hsub : p_star.support ⊆ p₀.support) :
    Tendsto (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal))
        atTop (𝓝 0) := by
  have hp_opt : p_star ∈ optimalInputSet W := by rw [huniq]; exact Set.mem_singleton p_star
  obtain ⟨p_bar, φ, hp_bar_opt, _, hφ_lim⟩ := exists_subseq_tendsto_pmf hp_opt hsub
  have hp_bar_eq : p_bar = p_star := by
    rw [huniq] at hp_bar_opt
    exact Set.mem_singleton_iff.1 hp_bar_opt
  subst hp_bar_eq
  exact tendsto_kl_and_l1_of_subseq hp_opt hsub hφ_lim

/-- **Asymptotic convergence to a capacity-achieving input distribution** from any full-support
initialization `p₀.support = Set.univ`: there exists `p_bar ∈ optimalInputSet W` such that
`pmfL1Dist (arimotoBlahutSeq W p₀ t) p_bar → 0` and
`discreteKLDiv p_bar (arimotoBlahutSeq W p₀ t) → 0` as `t → ∞`. -/
theorem exists_mem_optimalInputSet_tendsto_arimotoBlahutSeq [Nonempty X]
    (W : DiscreteChannel X Y) {p₀ : PMF X} (hp₀ : p₀.support = Set.univ) :
    ∃ p_bar ∈ optimalInputSet W,
      Tendsto (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_bar) atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        discreteKLDiv (fun x ↦ (p_bar x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal))
        atTop (𝓝 0) := by
  obtain ⟨p_star, hp_opt⟩ := optimalInputSet_nonempty W
  have hsub : p_star.support ⊆ p₀.support := by simp [hp₀]
  obtain ⟨p_bar, φ, hp_bar_opt, _, hφ_lim⟩ := exists_subseq_tendsto_pmf hp_opt hsub
  have hsub_bar : p_bar.support ⊆ p₀.support := by simp [hp₀]
  obtain ⟨hl1_lim, hd_lim⟩ := tendsto_kl_and_l1_of_subseq hp_bar_opt hsub_bar hφ_lim
  exact ⟨p_bar, hp_bar_opt, hl1_lim, hd_lim⟩

end AsymptoticConvergence

end InformationTheory

end
