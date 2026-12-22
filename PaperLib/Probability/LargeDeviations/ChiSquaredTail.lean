module

public import PaperLib.Probability.LargeDeviations.CramerRate
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.LargeDeviations.Cramer
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Data.EReal.Operations

/-!
# Large Deviations and Thin-Shell Asymptotics for Chi-Squared Distributions

Exact Cramér rate function for the chi-squared family $\chi^2(k)$ ($k > 0$), logarithmic Cramér
upper and lower tail limits for $\chi^2(k)$ as $k \to \infty$, explicit Stirling bounds and peak
density estimates for the chi-squared probability density function, exact thin-shell probability
asymptotics on intervals $[n - c, n]$, and concrete evaluation witnesses at $x = 1$, $x = 2$, and
$x = 1/2$.

## Main declarations

- `ProbabilityTheory.mem_interior_integrableExpSet_id_chiSquaredMeasure`,
  `ProbabilityTheory.mem_interior_integrableExpSet_id_chiSquaredMeasure_one`,
  `ProbabilityTheory.cramerRate_chiSquaredMeasure`,
  `ProbabilityTheory.cramerRate_chiSquaredMeasure_of_nonpos`,
  `ProbabilityTheory.cramerRate_chiSquaredMeasure_one`,
  `ProbabilityTheory.cramerRate_chiSquaredMeasure_one_of_nonpos`.
- `ProbabilityTheory.tendsto_log_chiSquaredMeasure_Ioi`,
  `ProbabilityTheory.tendsto_log_chiSquaredMeasure_Ici`,
  `ProbabilityTheory.tendsto_log_chiSquaredMeasure_Iio`,
  `ProbabilityTheory.tendsto_log_chiSquaredMeasure_Iic`.
- `ProbabilityTheory.chiSquaredMeasure_real_eq_setIntegral`,
  `ProbabilityTheory.abs_log_chiSquaredPDFReal_self_mul_le`,
  `ProbabilityTheory.tendsto_chiSquaredPDFReal_self_mul_sqrt`,
  `ProbabilityTheory.chiSquaredPDFReal_le_of_two_lt`,
  `ProbabilityTheory.chiSquaredPDFReal_le_of_three_le`,
  `ProbabilityTheory.tendsto_chiSquaredMeasure_Icc_asymp`.
- `ProbabilityTheory.cramerRate_chiSquaredMeasure_one_one`,
  `ProbabilityTheory.cramerRate_chiSquaredMeasure_one_two`,
  `ProbabilityTheory.cramerRate_chiSquaredMeasure_one_two_pos`,
  `ProbabilityTheory.cramerRate_chiSquaredMeasure_one_half`,
  `ProbabilityTheory.cramerRate_chiSquaredMeasure_one_half_pos`.

## References

* Yihan Zhang, Shashank Vatedka, *Multiple Packing: Lower and Upper Bounds*, arXiv:2211.04406
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Exact Cramér rate function of chi-squared distributions -/

section ChiSquaredRate

/-- Zero lies in the interior of the exponential-moment domain of `chiSquaredMeasure k` for every
`k > 0`. -/
theorem mem_interior_integrableExpSet_id_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    (0 : ℝ) ∈ interior (integrableExpSet id (chiSquaredMeasure k)) := by
  rw [integrableExpSet_id_chiSquaredMeasure hk, isOpen_Iio.interior_eq]
  norm_num

/-- Zero lies in the interior of the exponential-moment domain of `chiSquaredMeasure 1`. -/
theorem mem_interior_integrableExpSet_id_chiSquaredMeasure_one :
    (0 : ℝ) ∈ interior (integrableExpSet id (chiSquaredMeasure 1)) :=
  mem_interior_integrableExpSet_id_chiSquaredMeasure one_pos

/-- Exact Cramér rate function of `chiSquaredMeasure k` for `k > 0` and `x > 0`:
`cramerRate id (chiSquaredMeasure k) x = ENNReal.ofReal ((x - k - k * log (x / k)) / 2)`. -/
theorem cramerRate_chiSquaredMeasure {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    cramerRate id (chiSquaredMeasure k) x =
      ENNReal.ofReal ((x - k - k * Real.log (x / k)) / 2) := by
  rw [cramerRate_def, integrableExpSet_id_chiSquaredMeasure hk]
  have ht₀_lt : (1 - k / x) / 2 < 1 / 2 := by linarith [div_pos hk hx]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨(1 - k / x) / 2, ht₀_lt, ?_⟩)
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t < 2⁻¹ := by simpa [one_div] using ht
    dsimp only
    rw [cgf_id_chiSquaredMeasure hk.le ht']
    refine ENNReal.ofReal_le_ofReal ?_
    have h1t : 0 < 1 - 2 * t := by linarith
    have hxk : 0 < x / k := div_pos hx hk
    have hlog := Real.log_le_sub_one_of_pos (mul_pos h1t hxk)
    rw [Real.log_mul h1t.ne' hxk.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (half_pos hk).le
    have hlin : k / 2 * ((1 - 2 * t) * (x / k) - 1) = x / 2 - t * x - k / 2 := by
      field_simp [hk.ne']
    linarith
  · have ht₀' : (1 - k / x) / 2 < 2⁻¹ := by simpa [one_div] using ht₀_lt
    dsimp only
    rw [cgf_id_chiSquaredMeasure hk.le ht₀',
      show 1 - 2 * ((1 - k / x) / 2) = k / x by ring,
      show k / x = (x / k)⁻¹ from (inv_div x k).symm, Real.log_inv]
    congr 1
    field_simp [hx.ne']

/-- The Cramér rate function of `chiSquaredMeasure k` (`k > 0`) equals `⊤` at every `x ≤ 0`. -/
theorem cramerRate_chiSquaredMeasure_of_nonpos {k x : ℝ} (hk : 0 < k) (hx : x ≤ 0) :
    cramerRate id (chiSquaredMeasure k) x = ⊤ := by
  rw [cramerRate_def, integrableExpSet_id_chiSquaredMeasure hk]
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  lift b to ℝ≥0 using hb.ne_top
  set t : ℝ := -Real.exp (2 * (b : ℝ) / k + 1)
  have ht_neg : t < 0 := neg_lt_zero.mpr (Real.exp_pos _)
  have ht_mem : t ∈ Iio (1 / 2 : ℝ) := by simp only [mem_Iio]; linarith
  have ht' : t < 2⁻¹ := by linarith
  refine lt_sSup_iff.mpr ⟨ENNReal.ofReal (t * x - cgf id (chiSquaredMeasure k) t),
    ⟨t, ht_mem, rfl⟩, ?_⟩
  rw [cgf_id_chiSquaredMeasure hk.le ht', ← ENNReal.ofReal_coe_nnreal]
  have htx : 0 ≤ t * x := mul_nonneg_of_nonpos_of_nonpos ht_neg.le hx
  have h1t : Real.exp (2 * (b : ℝ) / k + 1) < 1 - 2 * t := by
    dsimp only [t]
    linarith [Real.exp_pos (2 * (b : ℝ) / k + 1)]
  have hlog : 2 * (b : ℝ) / k + 1 < Real.log (1 - 2 * t) := by
    calc
      2 * (b : ℝ) / k + 1 = Real.log (Real.exp (2 * (b : ℝ) / k + 1)) := (Real.log_exp _).symm
      _ < Real.log (1 - 2 * t) := Real.log_lt_log (Real.exp_pos _) h1t
  have hmul : (b : ℝ) + k / 2 < k / 2 * Real.log (1 - 2 * t) := by
    have h := mul_lt_mul_of_pos_left hlog (half_pos hk)
    have heq : k / 2 * (2 * (b : ℝ) / k + 1) = (b : ℝ) + k / 2 := by field_simp [hk.ne']
    linarith
  have hgt : (b : ℝ) < t * x - -(k / 2) * Real.log (1 - 2 * t) := by linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt b.coe_nonneg hgt)).mpr hgt

/-- Exact Cramér rate function of `chiSquaredMeasure 1` for `x > 0`:
`cramerRate id (chiSquaredMeasure 1) x = ENNReal.ofReal ((x - 1 - log x) / 2)`. -/
theorem cramerRate_chiSquaredMeasure_one {x : ℝ} (hx : 0 < x) :
    cramerRate id (chiSquaredMeasure 1) x = ENNReal.ofReal ((x - 1 - Real.log x) / 2) := by
  simpa using cramerRate_chiSquaredMeasure one_pos hx

/-- The Cramér rate function of `chiSquaredMeasure 1` equals `⊤` at every `x ≤ 0`. -/
theorem cramerRate_chiSquaredMeasure_one_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    cramerRate id (chiSquaredMeasure 1) x = ⊤ :=
  cramerRate_chiSquaredMeasure_of_nonpos one_pos hx

end ChiSquaredRate

/-! ### Exact Cramér upper and lower tail limits for chi-squared laws -/

section ChiSquaredTails

private lemma chiSquaredMeasure_Ioi_eq_Ici {k : ℝ} (hk : 0 < k) (a : ℝ) :
    chiSquaredMeasure k (Ioi a) = chiSquaredMeasure k (Ici a) := by
  have h : Ici a = Ioi a ∪ {a} := by ext x; simp [le_iff_lt_or_eq]
  rw [h, measure_union (disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton a),
    chiSquaredMeasure_singleton hk, add_zero]

private lemma chiSquaredMeasure_Iio_eq_Iic {k : ℝ} (hk : 0 < k) (a : ℝ) :
    chiSquaredMeasure k (Iio a) = chiSquaredMeasure k (Iic a) := by
  have h : Iic a = Iio a ∪ {a} := by ext x; simp [le_iff_lt_or_eq]
  rw [h, measure_union (disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton a),
    chiSquaredMeasure_singleton hk, add_zero]

private lemma continuousAt_cramerRate_chiSquaredMeasure_one {x : ℝ} (hx : 0 < x) :
    ContinuousAt (cramerRate id (chiSquaredMeasure 1)) x := by
  have hev : cramerRate id (chiSquaredMeasure 1) =ᶠ[𝓝 x]
      fun y ↦ ENNReal.ofReal ((y - 1 - Real.log y) / 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using cramerRate_chiSquaredMeasure_one hy
  refine ContinuousAt.congr ?_ hev.symm
  exact ENNReal.continuous_ofReal.continuousAt.comp
    (((continuousAt_id.sub continuousAt_const).sub (continuousAt_log hx.ne')).div_const 2)

private lemma sInf_cramerRate_chiSquaredMeasure_one_Ici {δ : ℝ} (hδ : 0 < δ) :
    sInf (cramerRate id (chiSquaredMeasure 1) '' Ici (1 + δ)) =
      ENNReal.ofReal ((δ - Real.log (1 + δ)) / 2) := by
  have _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hint : Integrable (id : ℝ → ℝ) (chiSquaredMeasure 1) :=
    integrable_of_mem_interior_integrableExpSet
      mem_interior_integrableExpSet_id_chiSquaredMeasure_one
  have hmean : ∫ x, id x ∂chiSquaredMeasure 1 = 1 := by simp
  have hval : cramerRate id (chiSquaredMeasure 1) (1 + δ) =
      ENNReal.ofReal ((δ - Real.log (1 + δ)) / 2) := by
    rw [cramerRate_chiSquaredMeasure_one (by linarith)]
    congr 2; ring
  rw [← hval]
  refine le_antisymm (sInf_le ⟨1 + δ, le_rfl, rfl⟩) (le_sInf ?_)
  rintro _ ⟨x, hx, rfl⟩
  refine monotoneOn_cramerRate_Ici hint ?_ ?_ hx
  · rw [mem_Ici, hmean]; linarith
  · rw [mem_Ici, hmean]; linarith [mem_Ici.mp hx]

private lemma sInf_cramerRate_chiSquaredMeasure_one_Ioi {δ : ℝ} (hδ : 0 < δ) :
    sInf (cramerRate id (chiSquaredMeasure 1) '' Ioi (1 + δ)) =
      ENNReal.ofReal ((δ - Real.log (1 + δ)) / 2) := by
  have hval : cramerRate id (chiSquaredMeasure 1) (1 + δ) =
      ENNReal.ofReal ((δ - Real.log (1 + δ)) / 2) := by
    rw [cramerRate_chiSquaredMeasure_one (by linarith)]
    congr 2; ring
  refine le_antisymm ?_ ?_
  · rw [← hval]
    refine le_of_forall_gt fun b hb ↦ ?_
    have hcont := continuousAt_cramerRate_chiSquaredMeasure_one (by linarith : 0 < 1 + δ)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hb))
    have hx_mem : 1 + δ + ε / 2 ∈ Ioi (1 + δ) := by simp only [mem_Ioi]; linarith
    have hx_lt : cramerRate id (chiSquaredMeasure 1) (1 + δ + ε / 2) < b := by
      refine hball ?_
      rw [Real.dist_eq, show 1 + δ + ε / 2 - (1 + δ) = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith
    exact lt_of_le_of_lt (sInf_le (mem_image_of_mem _ hx_mem)) hx_lt
  · rw [← sInf_cramerRate_chiSquaredMeasure_one_Ici hδ]
    exact sInf_le_sInf (image_mono Ioi_subset_Ici_self)

private lemma sInf_cramerRate_chiSquaredMeasure_one_Iic {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    sInf (cramerRate id (chiSquaredMeasure 1) '' Iic (1 - δ)) =
      ENNReal.ofReal ((-δ - Real.log (1 - δ)) / 2) := by
  have _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hint : Integrable (id : ℝ → ℝ) (chiSquaredMeasure 1) :=
    integrable_of_mem_interior_integrableExpSet
      mem_interior_integrableExpSet_id_chiSquaredMeasure_one
  have hmean : ∫ x, id x ∂chiSquaredMeasure 1 = 1 := by simp
  have hval : cramerRate id (chiSquaredMeasure 1) (1 - δ) =
      ENNReal.ofReal ((-δ - Real.log (1 - δ)) / 2) := by
    rw [cramerRate_chiSquaredMeasure_one (by linarith)]
    congr 2; ring
  rw [← hval]
  refine le_antisymm (sInf_le ⟨1 - δ, le_rfl, rfl⟩) (le_sInf ?_)
  rintro _ ⟨x, hx, rfl⟩
  refine antitoneOn_cramerRate_Iic hint ?_ ?_ hx
  · rw [mem_Iic, hmean]; linarith [mem_Iic.mp hx]
  · rw [mem_Iic, hmean]; linarith

private lemma sInf_cramerRate_chiSquaredMeasure_one_Iio {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    sInf (cramerRate id (chiSquaredMeasure 1) '' Iio (1 - δ)) =
      ENNReal.ofReal ((-δ - Real.log (1 - δ)) / 2) := by
  have hval : cramerRate id (chiSquaredMeasure 1) (1 - δ) =
      ENNReal.ofReal ((-δ - Real.log (1 - δ)) / 2) := by
    rw [cramerRate_chiSquaredMeasure_one (by linarith)]
    congr 2; ring
  refine le_antisymm ?_ ?_
  · rw [← hval]
    refine le_of_forall_gt fun b hb ↦ ?_
    have hcont := continuousAt_cramerRate_chiSquaredMeasure_one (by linarith : 0 < 1 - δ)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hb))
    have hx_mem : 1 - δ - ε / 2 ∈ Iio (1 - δ) := by simp only [mem_Iio]; linarith
    have hx_lt : cramerRate id (chiSquaredMeasure 1) (1 - δ - ε / 2) < b := by
      refine hball ?_
      rw [Real.dist_eq, show 1 - δ - ε / 2 - (1 - δ) = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith
    exact lt_of_le_of_lt (sInf_le (mem_image_of_mem _ hx_mem)) hx_lt
  · rw [← sInf_cramerRate_chiSquaredMeasure_one_Iic hδ0 hδ1]
    exact sInf_le_sInf (image_mono Iio_subset_Iic_self)

private lemma iid_infinitePi_chiSquaredMeasure_one :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ chiSquaredMeasure 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      Integrable (X 0) P ∧ cramerRate (X 0) P = cramerRate id (chiSquaredMeasure 1) ∧
      ∀ n : ℕ, P.map (fun ω ↦ ∑ k ∈ Finset.range (n + 1), X k ω) =
        chiSquaredMeasure ((n + 1 : ℕ) : ℝ) := by
  have _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ chiSquaredMeasure 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hmap (k : ℕ) : P.map (X k) = chiSquaredMeasure 1 :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ chiSquaredMeasure 1) k
  have hindep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k)]
    simp [P, X, hmap]
  have hident (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hmap k, hmap 0]⟩
  have hmeas0 : Measurable (X 0) := measurable_pi_apply 0
  have hX0_int : Integrable (X 0) P :=
    (integrable_map_measure (μ := P) aestronglyMeasurable_id hmeas0.aemeasurable).mp (by
      rw [hmap 0]
      exact integrable_of_mem_interior_integrableExpSet
        mem_interior_integrableExpSet_id_chiSquaredMeasure_one)
  have hrate : cramerRate (X 0) P = cramerRate id (chiSquaredMeasure 1) := by
    rw [← cramerRate_id_map hmeas0.aemeasurable, hmap 0]
  have hsum (n : ℕ) :
      P.map (fun ω ↦ ∑ k ∈ Finset.range (n + 1), X k ω) =
        chiSquaredMeasure ((n + 1 : ℕ) : ℝ) := by
    have hlaw : ∀ i : Fin (n + 1), HasLaw (X i.val) (chiSquaredMeasure 1) P :=
      fun i ↦ ⟨(measurable_pi_apply i.val).aemeasurable, hmap i.val⟩
    have h := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared
      (hindep.precomp Fin.val_injective) hlaw
    have hfn : (fun ω ↦ ∑ i : Fin (n + 1), X i.val ω) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1), X k ω := by
      ext ω
      exact Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) (n + 1)
    have hdeg : (∑ _ : Fin (n + 1), (1 : ℝ)) = ((n + 1 : ℕ) : ℝ) := by simp
    rw [hfn, hdeg] at h
    exact h.map_eq
  exact ⟨inferInstance, hindep, hident, hX0_int, hrate, hsum⟩

private lemma map_empiricalMean_chiSquaredMeasure_one (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ chiSquaredMeasure 1)
    (P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k)) S =
      chiSquaredMeasure ((n + 1 : ℕ) : ℝ) ((fun s : ℝ ↦ ((n + 1 : ℝ))⁻¹ * s) ⁻¹' S) := by
  obtain ⟨_, _, _, _, _, hsum⟩ := iid_infinitePi_chiSquaredMeasure_one
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ chiSquaredMeasure 1)
  have hmeas_sum : Measurable (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range (n + 1), ω k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have hmeas_mul : Measurable (fun s : ℝ ↦ ((n + 1 : ℝ))⁻¹ * s) := measurable_const_mul _
  change (P.map ((fun s : ℝ ↦ ((n + 1 : ℝ))⁻¹ * s) ∘
    fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range (n + 1), ω k)) S = _
  rw [← Measure.map_map hmeas_mul hmeas_sum, hsum n, Measure.map_apply hmeas_mul hS]

private lemma tendsto_inv_mul_log_real_of_ereal_bounds {μ : ℕ → ℝ≥0∞} {L : ℝ}
    (hμ_top : ∀ n, μ n ≠ ⊤)
    (hlimsup : limsup (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n)) atTop ≤
      (L : EReal))
    (hliminf : (L : EReal) ≤
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n)) atTop) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) * Real.log (μ n).toReal) atTop (𝓝 L) := by
  have h_tend :
      Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n))
        atTop (𝓝 (L : EReal)) :=
    tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
  have hev : ∀ᶠ n : ℕ in atTop,
      (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n) =
        ((((n + 1 : ℝ)⁻¹ * Real.log (μ n).toReal : ℝ)) : EReal) := by
    filter_upwards [h_tend.eventually
      (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith : L - 1 < L)))] with n hn
    have hμ0 : μ n ≠ 0 := by
      intro h0
      have hpos : (0 : EReal) < (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
        EReal.coe_pos.mpr (inv_pos.mpr (by positivity))
      rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos hpos] at hn
      exact not_lt_of_ge (EReal.bot_lt_coe _).le hn
    rw [ENNReal.log_pos_real hμ0 (hμ_top n), ← EReal.coe_mul]
  exact EReal.tendsto_coe.mp (h_tend.congr' hev)

/-- **Exact Cramér upper-tail limit (open ray)** for `chiSquaredMeasure k`:
for every `δ > 0`, `k⁻¹ * log P(χ²(k) > (1 + δ) k) → (-δ + log (1 + δ)) / 2`. -/
theorem tendsto_log_chiSquaredMeasure_Ioi {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log ((chiSquaredMeasure k).real (Ioi ((1 + δ) * (k : ℝ)))))
      atTop (𝓝 ((-δ + Real.log (1 + δ)) / 2)) := by
  obtain ⟨hprob, hindep, hident, hX0_int, hrate, _⟩ := iid_infinitePi_chiSquaredMeasure_one
  have hI_nonneg : 0 ≤ (δ - Real.log (1 + δ)) / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)]
  have hneg_coe : -((ENNReal.ofReal ((δ - Real.log (1 + δ)) / 2) : ℝ≥0∞) : EReal) =
      (((-δ + Real.log (1 + δ)) / 2 : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hI_nonneg, ← EReal.coe_neg]
    congr 1; ring
  have hIoi_eq (n : ℕ) :
      (Measure.infinitePi (fun _ : ℕ ↦ chiSquaredMeasure 1) |>.map
        (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k)) (Ioi (1 + δ)) =
        chiSquaredMeasure ((n + 1 : ℕ) : ℝ) (Ioi ((1 + δ) * ((n + 1 : ℕ) : ℝ))) := by
    rw [map_empiricalMean_chiSquaredMeasure_one n measurableSet_Ioi]
    congr 1; ext s
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [mem_preimage, mem_Ioi, Nat.cast_add, Nat.cast_one]
    rw [inv_mul_eq_div, lt_div_iff₀ hn]
  have hIci_eq (n : ℕ) :
      (Measure.infinitePi (fun _ : ℕ ↦ chiSquaredMeasure 1) |>.map
        (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k)) (Ici (1 + δ)) =
        chiSquaredMeasure ((n + 1 : ℕ) : ℝ) (Ioi ((1 + δ) * ((n + 1 : ℕ) : ℝ))) := by
    rw [map_empiricalMean_chiSquaredMeasure_one n measurableSet_Ici]
    have hpre : (fun s : ℝ ↦ ((n + 1 : ℝ))⁻¹ * s) ⁻¹' Ici (1 + δ) =
        Ici ((1 + δ) * ((n + 1 : ℕ) : ℝ)) := by
      ext s
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [mem_preimage, mem_Ici, Nat.cast_add, Nat.cast_one]
      rw [inv_mul_eq_div, le_div_iff₀ hn]
    rw [hpre, ← chiSquaredMeasure_Ioi_eq_Ici (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
  have hlimsup := limsup_empiricalMean_isClosed_le hindep hident hX0_int
    (isClosed_Ici (a := 1 + δ))
  have hliminf := le_liminf_empiricalMean_isOpen hindep hident (isOpen_Ioi (a := 1 + δ))
  simp_rw [hIci_eq, hrate, sInf_cramerRate_chiSquaredMeasure_one_Ici hδ, hneg_coe] at hlimsup
  simp_rw [hIoi_eq, hrate, sInf_cramerRate_chiSquaredMeasure_one_Ioi hδ, hneg_coe] at hliminf
  have hshift := tendsto_inv_mul_log_real_of_ereal_bounds
    (fun n ↦ by
      have _ : IsProbabilityMeasure (chiSquaredMeasure ((n + 1 : ℕ) : ℝ)) :=
        isProbabilityMeasure_chiSquaredMeasure (by positivity)
      exact measure_ne_top _ _)
    hlimsup hliminf
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hshift.congr fun n ↦ ?_
  simp [Measure.real, Nat.cast_add, Nat.cast_one]

/-- **Exact Cramér upper-tail limit (closed ray)** for `chiSquaredMeasure k`:
for every `δ > 0`, `k⁻¹ * log P(χ²(k) ≥ (1 + δ) k) → (-δ + log (1 + δ)) / 2`. -/
theorem tendsto_log_chiSquaredMeasure_Ici {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log ((chiSquaredMeasure k).real (Ici ((1 + δ) * (k : ℝ)))))
      atTop (𝓝 ((-δ + Real.log (1 + δ)) / 2)) := by
  refine (tendsto_log_chiSquaredMeasure_Ioi hδ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [Measure.real, chiSquaredMeasure_Ioi_eq_Ici hk_pos]

/-- **Exact Cramér lower-tail limit (open ray)** for `chiSquaredMeasure k`:
for every `0 < δ < 1`, `k⁻¹ * log P(χ²(k) < (1 - δ) k) → (δ + log (1 - δ)) / 2`. -/
theorem tendsto_log_chiSquaredMeasure_Iio {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log ((chiSquaredMeasure k).real (Iio ((1 - δ) * (k : ℝ)))))
      atTop (𝓝 ((δ + Real.log (1 - δ)) / 2)) := by
  obtain ⟨hprob, hindep, hident, hX0_int, hrate, _⟩ := iid_infinitePi_chiSquaredMeasure_one
  have hI_nonneg : 0 ≤ (-δ - Real.log (1 - δ)) / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - δ)]
  have hneg_coe : -((ENNReal.ofReal ((-δ - Real.log (1 - δ)) / 2) : ℝ≥0∞) : EReal) =
      (((δ + Real.log (1 - δ)) / 2 : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hI_nonneg, ← EReal.coe_neg]
    congr 1; ring
  have hIio_eq (n : ℕ) :
      (Measure.infinitePi (fun _ : ℕ ↦ chiSquaredMeasure 1) |>.map
        (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k)) (Iio (1 - δ)) =
        chiSquaredMeasure ((n + 1 : ℕ) : ℝ) (Iio ((1 - δ) * ((n + 1 : ℕ) : ℝ))) := by
    rw [map_empiricalMean_chiSquaredMeasure_one n measurableSet_Iio]
    congr 1; ext s
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [mem_preimage, mem_Iio, Nat.cast_add, Nat.cast_one]
    rw [inv_mul_eq_div, div_lt_iff₀ hn]
  have hIic_eq (n : ℕ) :
      (Measure.infinitePi (fun _ : ℕ ↦ chiSquaredMeasure 1) |>.map
        (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k)) (Iic (1 - δ)) =
        chiSquaredMeasure ((n + 1 : ℕ) : ℝ) (Iio ((1 - δ) * ((n + 1 : ℕ) : ℝ))) := by
    rw [map_empiricalMean_chiSquaredMeasure_one n measurableSet_Iic]
    have hpre : (fun s : ℝ ↦ ((n + 1 : ℝ))⁻¹ * s) ⁻¹' Iic (1 - δ) =
        Iic ((1 - δ) * ((n + 1 : ℕ) : ℝ)) := by
      ext s
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [mem_preimage, mem_Iic, Nat.cast_add, Nat.cast_one]
      rw [inv_mul_eq_div, div_le_iff₀ hn]
    rw [hpre, ← chiSquaredMeasure_Iio_eq_Iic (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
  have hlimsup := limsup_empiricalMean_isClosed_le hindep hident hX0_int
    (isClosed_Iic (a := 1 - δ))
  have hliminf := le_liminf_empiricalMean_isOpen hindep hident (isOpen_Iio (a := 1 - δ))
  simp_rw [hIic_eq, hrate, sInf_cramerRate_chiSquaredMeasure_one_Iic hδ0 hδ1, hneg_coe] at hlimsup
  simp_rw [hIio_eq, hrate, sInf_cramerRate_chiSquaredMeasure_one_Iio hδ0 hδ1, hneg_coe] at hliminf
  have hshift := tendsto_inv_mul_log_real_of_ereal_bounds
    (fun n ↦ by
      have _ : IsProbabilityMeasure (chiSquaredMeasure ((n + 1 : ℕ) : ℝ)) :=
        isProbabilityMeasure_chiSquaredMeasure (by positivity)
      exact measure_ne_top _ _)
    hlimsup hliminf
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hshift.congr fun n ↦ ?_
  simp [Measure.real, Nat.cast_add, Nat.cast_one]

/-- **Exact Cramér lower-tail limit (closed ray)** for `chiSquaredMeasure k`:
for every `0 < δ < 1`, `k⁻¹ * log P(χ²(k) ≤ (1 - δ) k) → (δ + log (1 - δ)) / 2`. -/
theorem tendsto_log_chiSquaredMeasure_Iic {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log ((chiSquaredMeasure k).real (Iic ((1 - δ) * (k : ℝ)))))
      atTop (𝓝 ((δ + Real.log (1 - δ)) / 2)) := by
  refine (tendsto_log_chiSquaredMeasure_Iio hδ0 hδ1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [Measure.real, chiSquaredMeasure_Iio_eq_Iic hk_pos]

end ChiSquaredTails

/-! ### Stirling density asymptotics, peak bounds, and thin-shell probabilities -/

section ThinShellAsymptotics

private lemma chiSquaredPDFReal_pos {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    0 < chiSquaredPDFReal k x := by
  rw [chiSquaredPDFReal_of_nonneg hx.le]
  exact div_pos (mul_pos (rpow_pos_of_pos hx _) (exp_pos _))
    (mul_pos (rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (half_pos hk)))

private lemma integrableOn_chiSquaredPDFReal {k : ℝ} (hk : 0 < k) {s : Set ℝ}
    (hs : MeasurableSet s) : IntegrableOn (chiSquaredPDFReal k) s volume := by
  have _ : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk.le
  refine ⟨(measurable_chiSquaredPDFReal k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ chiSquaredPDFReal_nonneg hk.le x)]
  have hlint : ∫⁻ x in s, ENNReal.ofReal (chiSquaredPDFReal k x) = chiSquaredMeasure k s := by
    rw [chiSquaredMeasure_eq_withDensity hk, withDensity_apply _ hs]
    simp_rw [chiSquaredPDF_eq_ofReal]
  rw [hlint]
  exact measure_lt_top (chiSquaredMeasure k) s

/-- For `k > 0` and any measurable set `s ⊆ ℝ`, `(chiSquaredMeasure k).real s` equals the
Lebesgue set integral of `chiSquaredPDFReal k` over `s`. -/
theorem chiSquaredMeasure_real_eq_setIntegral {k : ℝ} (hk : 0 < k) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (chiSquaredMeasure k).real s = ∫ x in s, chiSquaredPDFReal k x := by
  have hlint : ∫⁻ x in s, ENNReal.ofReal (chiSquaredPDFReal k x) = chiSquaredMeasure k s := by
    rw [chiSquaredMeasure_eq_withDensity hk, withDensity_apply _ hs]
    simp_rw [chiSquaredPDF_eq_ofReal]
  have hofReal := ofReal_integral_eq_lintegral_ofReal (integrableOn_chiSquaredPDFReal hk hs)
    (ae_of_all _ fun x ↦ chiSquaredPDFReal_nonneg hk.le x)
  rw [hlint] at hofReal
  have hnonneg : 0 ≤ ∫ x in s, chiSquaredPDFReal k x :=
    setIntegral_nonneg hs fun x _ ↦ chiSquaredPDFReal_nonneg hk.le x
  rw [Measure.real, ← hofReal, ENNReal.toReal_ofReal hnonneg]

private lemma abs_log_real_Gamma_sub_stirling_le {u : ℝ} (hu : 0 < u) :
    |Real.log (Real.Gamma u) -
      ((u - 1 / 2) * Real.log u - u + Real.log (2 * π) / 2)| ≤ 2 / u := by
  have h := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (z := (u : ℂ))
    (by simpa using hu.le) (Complex.ofReal_ne_zero.mpr hu.ne')
  rw [TauCeti.stirlingRemainder_ofReal hu, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg hu.le] at h
  exact h.le.trans (by rw [div_le_div_iff₀ (by positivity) hu]; linarith)

/-- Explicit non-asymptotic Stirling error bound for the chi-squared density at `x = k > 0`:
`|log (chiSquaredPDFReal k k * (2 * √(π * k)))| ≤ 4 / k`. -/
theorem abs_log_chiSquaredPDFReal_self_mul_le {k : ℝ} (hk : 0 < k) :
    |Real.log (chiSquaredPDFReal k k * (2 * Real.sqrt (Real.pi * k)))| ≤ 4 / k := by
  set u : ℝ := k / 2
  have hu : 0 < u := half_pos hk
  have hk_eq : k = 2 * u := by dsimp only [u]; ring
  have hG_pos : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu
  have hpdf_pos : 0 < chiSquaredPDFReal k k := chiSquaredPDFReal_pos hk hk
  have hsqrt_pos : 0 < 2 * Real.sqrt (Real.pi * k) := by positivity
  have hlog_pdf : Real.log (chiSquaredPDFReal k k) =
      (u - 1) * Real.log u - Real.log 2 - u - Real.log (Real.Gamma u) := by
    rw [chiSquaredPDFReal_of_nonneg hk.le,
      Real.log_div (mul_pos (rpow_pos_of_pos hk _) (exp_pos _)).ne'
        (mul_pos (rpow_pos_of_pos two_pos _) hG_pos).ne',
      Real.log_mul (rpow_pos_of_pos hk _).ne' (exp_pos _).ne',
      Real.log_mul (rpow_pos_of_pos two_pos _).ne' hG_pos.ne',
      Real.log_rpow hk, Real.log_exp, Real.log_rpow two_pos]
    have hku : k / 2 = u := rfl
    rw [neg_div, hku, hk_eq, Real.log_mul two_ne_zero hu.ne']
    ring
  have hlog_sqrt : Real.log (2 * Real.sqrt (Real.pi * k)) =
      Real.log 2 + Real.log (2 * Real.pi) / 2 + Real.log u / 2 := by
    rw [Real.log_mul two_ne_zero (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hk)).ne',
      Real.log_sqrt (mul_pos Real.pi_pos hk).le, hk_eq,
      show Real.pi * (2 * u) = (2 * Real.pi) * u by ring,
      Real.log_mul (mul_pos two_pos Real.pi_pos).ne' hu.ne']
    ring
  have hlog_eq : Real.log (chiSquaredPDFReal k k * (2 * Real.sqrt (Real.pi * k))) =
      -(Real.log (Real.Gamma u) -
        ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2)) := by
    rw [Real.log_mul hpdf_pos.ne' hsqrt_pos.ne', hlog_pdf, hlog_sqrt]
    ring
  rw [hlog_eq, abs_neg]
  exact (abs_log_real_Gamma_sub_stirling_le hu).trans_eq (by
    dsimp only [u]; field_simp [hk.ne']; norm_num)

/-- Asymptotic formula for the chi-squared density at its mean `x = n`:
`chiSquaredPDFReal n n * (2 * √(π * n)) → 1` as `n → ∞`. -/
theorem tendsto_chiSquaredPDFReal_self_mul_sqrt :
    Tendsto (fun n : ℕ ↦ chiSquaredPDFReal n n * (2 * Real.sqrt (Real.pi * (n : ℝ))))
      atTop (𝓝 1) := by
  have hlog_zero :
      Tendsto (fun n : ℕ ↦ Real.log (chiSquaredPDFReal n n * (2 * Real.sqrt (Real.pi * (n : ℝ)))))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simpa [Real.norm_eq_abs] using abs_log_chiSquaredPDFReal_self_mul_le hn_pos
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog_zero
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact Real.exp_log (mul_pos (chiSquaredPDFReal_pos hn_pos hn_pos) (by positivity))

private lemma chiSquaredPDFReal_ratio {k x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    chiSquaredPDFReal k x =
      chiSquaredPDFReal k y * ((x / y) ^ (k / 2 - 1) * Real.exp ((y - x) / 2)) := by
  rw [chiSquaredPDFReal_of_nonneg hx.le, chiSquaredPDFReal_of_nonneg hy.le]
  have hden_pos : 0 < 2 ^ (k / 2) * Real.Gamma (k / 2) :=
    mul_pos (rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (half_pos hk))
  have hrpow : y ^ (k / 2 - 1) * (x / y) ^ (k / 2 - 1) = x ^ (k / 2 - 1) := by
    rw [← Real.mul_rpow hy.le (div_nonneg hx.le hy.le), mul_div_cancel₀ _ hy.ne']
  have hexp : Real.exp (-y / 2) * Real.exp ((y - x) / 2) = Real.exp (-x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    x ^ (k / 2 - 1) * Real.exp (-x / 2) / (2 ^ (k / 2) * Real.Gamma (k / 2))
      = (y ^ (k / 2 - 1) * (x / y) ^ (k / 2 - 1)) *
          (Real.exp (-y / 2) * Real.exp ((y - x) / 2)) / (2 ^ (k / 2) * Real.Gamma (k / 2)) := by
        rw [hrpow, hexp]
    _ = y ^ (k / 2 - 1) * Real.exp (-y / 2) / (2 ^ (k / 2) * Real.Gamma (k / 2)) *
          ((x / y) ^ (k / 2 - 1) * Real.exp ((y - x) / 2)) := by
        field_simp [hden_pos.ne']

/-- Uniform upper bound on the chi-squared density for `k > 2`: for every `x : ℝ`,
`chiSquaredPDFReal k x ≤ exp (6 / k) / (2 * √(π * k))`. -/
theorem chiSquaredPDFReal_le_of_two_lt {k : ℝ} (hk : 2 < k) (x : ℝ) :
    chiSquaredPDFReal k x ≤ Real.exp (6 / k) / (2 * Real.sqrt (Real.pi * k)) := by
  have hk0 : 0 < k := by linarith
  have hsqrt_pos : 0 < 2 * Real.sqrt (Real.pi * k) := by positivity
  by_cases hx : x ≤ 0
  · rcases hx.eq_or_lt with rfl | hx_neg
    · rw [chiSquaredPDFReal_of_nonneg le_rfl,
        Real.zero_rpow (by linarith : k / 2 - 1 ≠ 0), zero_mul, zero_div]
      positivity
    · rw [chiSquaredPDFReal_of_neg hx_neg]
      positivity
  · push Not at hx
    have hmode_pos : 0 < k - 2 := by linarith
    have hpdf_k_pos : 0 < chiSquaredPDFReal k k := chiSquaredPDFReal_pos hk0 hk0
    have hpdf_mode_pos : 0 < chiSquaredPDFReal k (k - 2) := chiSquaredPDFReal_pos hk0 hmode_pos
    have hle_mode : chiSquaredPDFReal k x ≤ chiSquaredPDFReal k (k - 2) := by
      rw [chiSquaredPDFReal_ratio hk0 hx hmode_pos]
      refine mul_le_of_le_one_right hpdf_mode_pos.le ?_
      rw [Real.rpow_def_of_pos (div_pos hx hmode_pos), ← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      have hlog := Real.log_le_sub_one_of_pos (div_pos hx hmode_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ k / 2 - 1)
      have hlin : (k / 2 - 1) * (x / (k - 2) - 1) = -((k - 2 - x) / 2) := by
        field_simp [hmode_pos.ne']; ring
      linarith
    have hmode_le_k : chiSquaredPDFReal k (k - 2) ≤ Real.exp (2 / k) * chiSquaredPDFReal k k := by
      rw [chiSquaredPDFReal_ratio hk0 hmode_pos hk0, mul_comm (chiSquaredPDFReal k k)]
      refine mul_le_mul_of_nonneg_right ?_ hpdf_k_pos.le
      rw [Real.rpow_def_of_pos (div_pos hmode_pos hk0), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlog := Real.log_le_sub_one_of_pos (div_pos hmode_pos hk0)
      have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ k / 2 - 1)
      have hlin : (k / 2 - 1) * ((k - 2) / k - 1) + (k - (k - 2)) / 2 = 2 / k := by
        field_simp [hk0.ne']; ring
      linarith
    have hk_le : chiSquaredPDFReal k k ≤ Real.exp (4 / k) / (2 * Real.sqrt (Real.pi * k)) := by
      have h1 := Real.exp_le_exp.mpr (abs_le.mp (abs_log_chiSquaredPDFReal_self_mul_le hk0)).2
      rw [Real.exp_log (mul_pos hpdf_k_pos hsqrt_pos)] at h1
      exact (le_div_iff₀ hsqrt_pos).mpr h1
    calc
      chiSquaredPDFReal k x ≤ chiSquaredPDFReal k (k - 2) := hle_mode
      _ ≤ Real.exp (2 / k) * chiSquaredPDFReal k k := hmode_le_k
      _ ≤ Real.exp (2 / k) * (Real.exp (4 / k) / (2 * Real.sqrt (Real.pi * k))) :=
        mul_le_mul_of_nonneg_left hk_le (Real.exp_pos _).le
      _ = Real.exp (6 / k) / (2 * Real.sqrt (Real.pi * k)) := by
        rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring

/-- Uniform constant-factor upper bound on the chi-squared density for `k ≥ 3`:
for every `x : ℝ`, `chiSquaredPDFReal k x ≤ exp 2 / (2 * √(π * k))`. -/
theorem chiSquaredPDFReal_le_of_three_le {k : ℝ} (hk : 3 ≤ k) (x : ℝ) :
    chiSquaredPDFReal k x ≤ Real.exp 2 / (2 * Real.sqrt (Real.pi * k)) := by
  refine (chiSquaredPDFReal_le_of_two_lt (by linarith) x).trans ?_
  gcongr
  rw [div_le_iff₀ (by linarith : 0 < k)]
  linarith

private lemma sub_two_mul_sq_le_log_one_add {t : ℝ} (ht : -1 / 2 ≤ t) :
    t - 2 * t ^ 2 ≤ Real.log (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
  rw [Real.log_inv] at hlog
  have halg : 0 ≤ (1 - (1 + t)⁻¹) - (t - 2 * t ^ 2) := by
    have heq : (1 - (1 + t)⁻¹) - (t - 2 * t ^ 2) = t ^ 2 * (2 * t + 1) / (1 + t) := by
      field_simp [h1t.ne']; ring
    rw [heq]
    exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) h1t.le
  linarith

private lemma chiSquaredPDFReal_Icc_bounds {c n x : ℝ} (hn2 : 2 ≤ n) (hnc : 2 * c ≤ n)
    (hx : x ∈ Icc (n - c) n) :
    Real.exp (-(c ^ 2) / n) * chiSquaredPDFReal n n ≤ chiSquaredPDFReal n x ∧
      chiSquaredPDFReal n x ≤ Real.exp (c / n) * chiSquaredPDFReal n n := by
  have hn_pos : 0 < n := by linarith
  have hx_pos : 0 < x := by linarith [hx.1]
  have hpdf_nn : 0 ≤ chiSquaredPDFReal n n := chiSquaredPDFReal_nonneg hn_pos.le n
  rw [chiSquaredPDFReal_ratio hn_pos hx_pos hn_pos, mul_comm (chiSquaredPDFReal n n)]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hpdf_nn
    rw [Real.rpow_def_of_pos (div_pos hx_pos hn_pos), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    set t : ℝ := (x - n) / n
    have ht_nonpos : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hn_pos.le
    have ht_ge : -c / n ≤ t := by rw [div_le_div_iff_of_pos_right hn_pos]; linarith [hx.1]
    have ht_half : -1 / 2 ≤ t := le_trans (by rw [le_div_iff₀ hn_pos]; linarith) ht_ge
    have h1t : x / n = 1 + t := by dsimp only [t]; field_simp [hn_pos.ne']; ring
    have hlog := sub_two_mul_sq_le_log_one_add ht_half
    have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ n / 2 - 1)
    have hnx : (n - x) / 2 = -(n / 2 * t) := by dsimp only [t]; field_simp [hn_pos.ne']; ring
    have ht_sq : t ^ 2 ≤ (c / n) ^ 2 := by
      have habs : |t| ≤ c / n := by
        rw [abs_of_nonpos ht_nonpos]
        rw [neg_div] at ht_ge
        linarith
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) habs 2
    have hnt_sq : n * t ^ 2 ≤ c ^ 2 / n := by
      calc
        n * t ^ 2 ≤ n * (c / n) ^ 2 := mul_le_mul_of_nonneg_left ht_sq hn_pos.le
        _ = c ^ 2 / n := by field_simp [hn_pos.ne']
    have hexp_alg : (n / 2 - 1) * (t - 2 * t ^ 2) + -(n / 2 * t) =
        -t - n * t ^ 2 + 2 * t ^ 2 := by ring
    have htsq_nn : 0 ≤ t ^ 2 := sq_nonneg t
    rw [h1t, hnx, neg_div]
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ hpdf_nn
    rw [Real.rpow_def_of_pos (div_pos hx_pos hn_pos), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx_pos hn_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ n / 2 - 1)
    have hlin : (n / 2 - 1) * (x / n - 1) + (n - x) / 2 = (n - x) / n := by
      field_simp [hn_pos.ne']; ring
    have hle : (n - x) / n ≤ c / n :=
      div_le_div_of_nonneg_right (by linarith [hx.1]) hn_pos.le
    linarith

/-- **Exact thin-shell chi-squared probability asymptotics**: for every fixed width `c > 0`,
`P(χ²(n) ∈ [n - c, n]) / (c / (2 * √(π * n))) → 1` as `n → ∞`. -/
theorem tendsto_chiSquaredMeasure_Icc_asymp {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦
        (chiSquaredMeasure n).real (Icc ((n : ℝ) - c) (n : ℝ)) /
          (c / (2 * Real.sqrt (Real.pi * (n : ℝ)))))
      atTop (𝓝 1) := by
  have h_lower_lim :
      Tendsto
        (fun n : ℕ ↦
          Real.exp (-(c ^ 2) / (n : ℝ)) *
            (chiSquaredPDFReal n n * (2 * Real.sqrt (Real.pi * (n : ℝ)))))
        atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ -(c ^ 2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Real.exp_zero, one_mul] using
      ((Real.continuous_exp.tendsto 0).comp h0).mul tendsto_chiSquaredPDFReal_self_mul_sqrt
  have h_upper_lim :
      Tendsto
        (fun n : ℕ ↦
          Real.exp (c / (n : ℝ)) *
            (chiSquaredPDFReal n n * (2 * Real.sqrt (Real.pi * (n : ℝ)))))
        atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Real.exp_zero, one_mul] using
      ((Real.continuous_exp.tendsto 0).comp h0).mul tendsto_chiSquaredPDFReal_self_mul_sqrt
  have h_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c ^ 2) / (n : ℝ)) *
        (chiSquaredPDFReal n n * (2 * Real.sqrt (Real.pi * (n : ℝ)))) ≤
        (chiSquaredMeasure n).real (Icc ((n : ℝ) - c) (n : ℝ)) /
          (c / (2 * Real.sqrt (Real.pi * (n : ℝ)))) ∧
      (chiSquaredMeasure n).real (Icc ((n : ℝ) - c) (n : ℝ)) /
        (c / (2 * Real.sqrt (Real.pi * (n : ℝ)))) ≤
        Real.exp (c / (n : ℝ)) *
          (chiSquaredPDFReal n n * (2 * Real.sqrt (Real.pi * (n : ℝ)))) := by
    filter_upwards [eventually_ge_atTop (max ⌈2 * c⌉₊ 2)] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
    have hnc : 2 * c ≤ (n : ℝ) :=
      (Nat.le_ceil (2 * c)).trans (by exact_mod_cast (le_max_left _ _).trans hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsqrt_pos : 0 < 2 * Real.sqrt (Real.pi * (n : ℝ)) := by positivity
    have hden_pos : 0 < c / (2 * Real.sqrt (Real.pi * (n : ℝ))) := div_pos hc hsqrt_pos
    have hint_pdf := integrableOn_chiSquaredPDFReal hn_pos
      (s := Icc ((n : ℝ) - c) (n : ℝ)) measurableSet_Icc
    have hvol : volume.real (Icc ((n : ℝ) - c) (n : ℝ)) = c := by
      rw [Measure.real, Real.volume_Icc, show (n : ℝ) - ((n : ℝ) - c) = c by ring,
        ENNReal.toReal_ofReal hc.le]
    have h_low := setIntegral_mono_on (integrableOn_const (by simp)) hint_pdf measurableSet_Icc
      fun x hx ↦ (chiSquaredPDFReal_Icc_bounds hn2 hnc hx).1
    have h_high := setIntegral_mono_on hint_pdf (integrableOn_const (by simp)) measurableSet_Icc
      fun x hx ↦ (chiSquaredPDFReal_Icc_bounds hn2 hnc hx).2
    rw [setIntegral_const, smul_eq_mul, hvol] at h_low h_high
    rw [chiSquaredMeasure_real_eq_setIntegral hn_pos measurableSet_Icc,
      le_div_iff₀ hden_pos, div_le_iff₀ hden_pos]
    constructor
    · calc
        Real.exp (-(c ^ 2) / (n : ℝ)) *
            (chiSquaredPDFReal n n * (2 * Real.sqrt (Real.pi * (n : ℝ)))) *
            (c / (2 * Real.sqrt (Real.pi * (n : ℝ))))
          = c * (Real.exp (-(c ^ 2) / (n : ℝ)) * chiSquaredPDFReal n n) := by
            field_simp [hsqrt_pos.ne']
        _ ≤ ∫ x in Icc ((n : ℝ) - c) (n : ℝ), chiSquaredPDFReal n x := h_low
    · calc
        ∫ x in Icc ((n : ℝ) - c) (n : ℝ), chiSquaredPDFReal n x
          ≤ c * (Real.exp (c / (n : ℝ)) * chiSquaredPDFReal n n) := h_high
        _ = Real.exp (c / (n : ℝ)) *
              (chiSquaredPDFReal n n * (2 * Real.sqrt (Real.pi * (n : ℝ)))) *
              (c / (2 * Real.sqrt (Real.pi * (n : ℝ)))) := by
            field_simp [hsqrt_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_lim h_upper_lim
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

end ThinShellAsymptotics

/-! ### Concrete evaluation witnesses -/

section Witnesses

/-- At the mean `x = 1`, the Cramér rate function of `chiSquaredMeasure 1` vanishes. -/
theorem cramerRate_chiSquaredMeasure_one_one :
    cramerRate id (chiSquaredMeasure 1) 1 = 0 := by
  rw [cramerRate_chiSquaredMeasure_one one_pos]
  simp

/-- At `x = 2`, the Cramér rate function of `chiSquaredMeasure 1` equals
`ENNReal.ofReal ((1 - log 2) / 2)`. -/
theorem cramerRate_chiSquaredMeasure_one_two :
    cramerRate id (chiSquaredMeasure 1) 2 = ENNReal.ofReal ((1 - Real.log 2) / 2) := by
  rw [cramerRate_chiSquaredMeasure_one two_pos]
  norm_num

/-- At `x = 2`, the Cramér rate function of `chiSquaredMeasure 1` is strictly positive. -/
theorem cramerRate_chiSquaredMeasure_one_two_pos :
    0 < cramerRate id (chiSquaredMeasure 1) 2 := by
  have _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  refine cramerRate_pos_of_ne_integral mem_interior_integrableExpSet_id_chiSquaredMeasure_one ?_
  have hmean : ∫ x, id x ∂chiSquaredMeasure 1 = 1 := by simp
  rw [hmean]
  norm_num

/-- At `x = 1 / 2`, the Cramér rate function of `chiSquaredMeasure 1` equals
`ENNReal.ofReal ((log 2 - 1 / 2) / 2)`. -/
theorem cramerRate_chiSquaredMeasure_one_half :
    cramerRate id (chiSquaredMeasure 1) (1 / 2) = ENNReal.ofReal ((Real.log 2 - 1 / 2) / 2) := by
  rw [cramerRate_chiSquaredMeasure_one (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
  congr 1
  ring

/-- At `x = 1 / 2`, the Cramér rate function of `chiSquaredMeasure 1` is strictly positive. -/
theorem cramerRate_chiSquaredMeasure_one_half_pos :
    0 < cramerRate id (chiSquaredMeasure 1) (1 / 2) := by
  have _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  refine cramerRate_pos_of_ne_integral mem_interior_integrableExpSet_id_chiSquaredMeasure_one ?_
  have hmean : ∫ x, id x ∂chiSquaredMeasure 1 = 1 := by simp
  rw [hmean]
  norm_num

end Witnesses

end ProbabilityTheory
