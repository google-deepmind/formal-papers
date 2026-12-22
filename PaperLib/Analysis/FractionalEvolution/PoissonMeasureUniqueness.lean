module

public import PaperLib.Analysis.FractionalEvolution.PoissonHeatEvolution

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.Compact

/-!
# Measure Uniqueness for Poisson–Radon Integrals

Approximation-to-the-identity limit for continuous compactly supported test functions
$\varphi \in C_{\mathrm{c}}(\mathbb{R})$ against the Cauchy–Poisson kernel and Borel measure
uniqueness (`FractionalEvolution.eq_of_poissonMeasureIntegral_eq`) on the strip
$S_T = \mathbb{R} \times (0, T)$ ($T > 0$).

## Main declarations

* `FractionalEvolution.eq_of_poissonMeasureIntegral_eq`: if two locally finite Borel measures on
  $\mathbb{R}$ with finite $(1 + y^2)^{-1}$ moment produce identical Poisson–Radon integrals on
  $S_T$ ($T > 0$), then the two measures coincide.

## References

* Mateusz Dembny, Mikołaj Sierżęga, *Geometric aspects of the Harnack Inequality for a nonlocal
  heat equation*, arXiv:2506.08187 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal NNReal

namespace FractionalEvolution

/-- **Measure uniqueness for Poisson–Radon integrals**: if two locally finite Borel measures with
finite `(1 + y ^ 2)⁻¹` moment have the same Poisson–Radon integral on `S_T` (`T > 0`), then they
coincide. -/
theorem eq_of_poissonMeasureIntegral_eq {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂]
    (hμ₁ : Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ₁)
    (hμ₂ : Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ₂)
    {T : ℝ} (hT : 0 < T)
    (heq : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      poissonMeasureIntegral μ₁ t x = poissonMeasureIntegral μ₂ t x) :
    μ₁ = μ₂ := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  obtain ⟨R, _, hKR⟩ := φ.hasCompactSupport.isBounded.exists_pos_norm_le
  have hphi_zero : ∀ x : ℝ, R < |x| → φ x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem : x ∈ tsupport (φ : ℝ → ℝ) := subset_tsupport _ hne
    have : |x| ≤ R := by simpa [Real.norm_eq_abs] using hKR x hmem
    linarith
  have hM₀ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) φ.continuous.continuousOn
  let Mφ : ℝ := max (Classical.choose hM₀) 0
  have hM₀_spec := Classical.choose_spec hM₀
  have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
  have hphi_bdd : ∀ x : ℝ, |φ x| ≤ Mφ := by
    intro x
    by_cases hx : |x| ≤ R
    · have hmem : x ∈ Set.Icc (-R) R := abs_le.mp hx
      exact le_trans (by simpa [Real.norm_eq_abs] using hM₀_spec x hmem) (le_max_left _ _)
    · rw [hphi_zero x (not_le.mp hx), abs_zero]; exact hMφ_nn
  have hphi_int : Integrable (φ : ℝ → ℝ) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hG_prod_gen : ∀ (μ : Measure ℝ), Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ →
      ∀ {t : ℝ}, 0 < t →
        Integrable (fun p : ℝ × ℝ ↦ cauchyPoissonHeatKernel t (p.1 - p.2) * φ p.1)
          (volume.prod μ) := by
    intro μ hμ_int t ht
    let G : ℝ × ℝ → ℝ := fun (x, y) ↦ cauchyPoissonHeatKernel t (x - y) * φ x
    have _ : SigmaFinite μ := sigmaFinite_of_integrable_inv_one_add_sq hμ_int
    have hG_strong : StronglyMeasurable G :=
      (((continuous_cauchyPoissonHeatKernel t).comp (by fun_prop)).mul
        (φ.continuous.comp continuous_fst)).stronglyMeasurable
    have hG_meas : AEStronglyMeasurable G (volume.prod μ) := hG_strong.aestronglyMeasurable
    have hG_int_x : ∀ y : ℝ, Integrable (fun x : ℝ ↦ G (x, y)) volume := fun y ↦
      (((integrable_cauchyPoissonHeatKernel ht).comp_sub_right y).bdd_mul
        φ.continuous.aestronglyMeasurable (.of_forall fun x ↦ hphi_bdd x)).congr
        (.of_forall fun x ↦ mul_comm _ _)
    refine (integrable_prod_iff' hG_meas).mpr ⟨.of_forall hG_int_x, ?_⟩
    refine (hμ_int.const_mul
      ((2 * (1 + R ^ 2) * max t t⁻¹ / Real.pi) * (∫ x : ℝ, |φ x|))).mono' ?_
      (.of_forall fun y ↦ ?_)
    · exact hG_strong.norm.integral_prod_left'.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hpt : ∀ x : ℝ, ‖G (x, y)‖ ≤
          (2 * (1 + R ^ 2) * max t t⁻¹ / Real.pi) * (1 + y ^ 2)⁻¹ * |φ x| := by
        intro x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cauchyPoissonHeatKernel_nonneg _ _)]
        by_cases hxR : R < |x|
        · rw [hphi_zero x hxR, abs_zero, mul_zero, mul_zero]
        · have hx_le : |x| ≤ R := not_lt.mp hxR
          have hxsq : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
          have hker := cauchyPoissonHeatKernel_le_inv_one_add_sq ht x y
          have hcx : 2 * (1 + x ^ 2) * max t t⁻¹ / Real.pi ≤
              2 * (1 + R ^ 2) * max t t⁻¹ / Real.pi := by
            have h1 : 1 + x ^ 2 ≤ 1 + R ^ 2 := by linarith
            have hm : 0 ≤ max t t⁻¹ := le_max_of_le_left ht.le
            gcongr
          exact mul_le_mul_of_nonneg_right
            (hker.trans (mul_le_mul_of_nonneg_right hcx (by positivity))) (abs_nonneg _)
      exact (integral_mono (hG_int_x y).norm (hphi_int.abs.const_mul _) hpt).trans_eq
        (by rw [integral_const_mul]; ring)
  have hconv_pt : ∀ y : ℝ, Tendsto (fun t : ℝ ↦ ∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x)
      (𝓝[>] 0) (𝓝 (φ y)) := by
    intro y
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (φ.continuous.continuousAt (x := y))
      (ε / 2) (half_pos hε)
    have hdelta_tail : ∃ δt > 0, ∀ t : ℝ, 0 < t → t < δt →
        (4 * (Mφ + 1)) * (t / (Real.pi * δ)) < ε / 2 := by
      refine ⟨(ε / 2) * Real.pi * δ / (4 * (Mφ + 1)) / 2, by positivity, fun t _ hlt ↦ ?_⟩
      calc (4 * (Mφ + 1)) * (t / (Real.pi * δ))
        _ = t * (4 * (Mφ + 1)) / (Real.pi * δ) := by ring
        _ < ((ε / 2) * Real.pi * δ / (4 * (Mφ + 1)) / 2) * (4 * (Mφ + 1)) / (Real.pi * δ) := by
            gcongr
        _ = ε / 4 := by
            have hne : (4 * (Mφ + 1) : ℝ) ≠ 0 := by positivity
            field_simp [hδpos.ne', Real.pi_ne_zero, hne]
            ring
        _ < ε / 2 := by linarith
    obtain ⟨δt, hδt_pos, hδt⟩ := hdelta_tail
    refine ⟨δt, hδt_pos, fun t ht_mem ht_dist ↦ ?_⟩
    have ht : 0 < t := ht_mem
    have ht_lt : t < δt := by simpa [Real.dist_eq, abs_of_pos ht] using ht_dist
    have hker_int : Integrable (fun x : ℝ ↦ cauchyPoissonHeatKernel t (x - y)) :=
      (integrable_cauchyPoissonHeatKernel ht).comp_sub_right y
    have hker_mass : ∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) = 1 := by
      rw [integral_sub_right_eq_self (μ := volume) (cauchyPoissonHeatKernel t) y,
        integral_cauchyPoissonHeatKernel ht]
    have hprod_int : Integrable (fun x : ℝ ↦ cauchyPoissonHeatKernel t (x - y) * φ x) :=
      (hker_int.bdd_mul φ.continuous.aestronglyMeasurable (.of_forall fun x ↦ hphi_bdd x)).congr
        (.of_forall fun x ↦ mul_comm _ _)
    have hdiff_eq : (∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x) - φ y =
        ∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * (φ x - φ y) := by
      have h1 : (∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ y) = φ y := by
        rw [integral_mul_const, hker_mass, one_mul]
      have hsub_int : (∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x) -
          (∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ y) =
          ∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * (φ x - φ y) := by
        rw [← integral_sub hprod_int (hker_int.mul_const _)]
        refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
      rw [← hsub_int, h1]
    rw [Real.dist_eq, hdiff_eq]
    have hnorm_le : |∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * (φ x - φ y)| ≤
        ∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * |φ x - φ y| := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cauchyPoissonHeatKernel_nonneg _ _)]))
    let env : ℝ → ℝ := fun x ↦
      (ε / 2) * cauchyPoissonHeatKernel t (x - y) +
        (2 * Mφ) * Set.indicator {x : ℝ | δ ≤ |x - y|}
          (fun x ↦ cauchyPoissonHeatKernel t (x - y)) x
    have hpt : ∀ x : ℝ, cauchyPoissonHeatKernel t (x - y) * |φ x - φ y| ≤ env x := by
      intro x
      dsimp [env]
      by_cases hx : |x - y| < δ
      · have hxφ : |φ x - φ y| < ε / 2 := by
          simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq] using hx)
        have h1 : cauchyPoissonHeatKernel t (x - y) * |φ x - φ y| ≤
            (ε / 2) * cauchyPoissonHeatKernel t (x - y) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hxφ.le (cauchyPoissonHeatKernel_nonneg _ _)
        have h2 : 0 ≤ (2 * Mφ) * Set.indicator {x : ℝ | δ ≤ |x - y|}
            (fun x ↦ cauchyPoissonHeatKernel t (x - y)) x :=
          mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ ↦ cauchyPoissonHeatKernel_nonneg _ _) x)
        linarith
      · have hmem : x ∈ {x : ℝ | δ ≤ |x - y|} := not_lt.mp hx
        rw [Set.indicator_of_mem hmem]
        have hφ2 : |φ x - φ y| ≤ 2 * Mφ :=
          (abs_sub _ _).trans (by linarith [hphi_bdd x, hphi_bdd y])
        have h1 : cauchyPoissonHeatKernel t (x - y) * |φ x - φ y| ≤
            (2 * Mφ) * cauchyPoissonHeatKernel t (x - y) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hφ2 (cauchyPoissonHeatKernel_nonneg _ _)
        have h2 : 0 ≤ (ε / 2) * cauchyPoissonHeatKernel t (x - y) :=
          mul_nonneg (half_pos hε).le (cauchyPoissonHeatKernel_nonneg _ _)
        linarith
    have hmeas_set : MeasurableSet {x : ℝ | δ ≤ |x - y|} :=
      measurableSet_le measurable_const
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    have henv_int : Integrable env :=
      (hker_int.const_mul (ε / 2)).add ((hker_int.indicator hmeas_set).const_mul (2 * Mφ))
    have hint_diff : Integrable (fun x : ℝ ↦ cauchyPoissonHeatKernel t (x - y) * |φ x - φ y|) :=
      (hker_int.bdd_mul (φ.continuous.sub continuous_const).abs.aestronglyMeasurable
        (.of_forall fun x ↦ by
          change ‖|φ x - φ y|‖ ≤ 2 * Mφ
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact (abs_sub _ _).trans (by linarith [hphi_bdd x, hphi_bdd y]))).congr
        (.of_forall fun x ↦ mul_comm _ _)
    have hmono := (integral_mono hint_diff henv_int hpt).trans_eq
      (integral_add (hker_int.const_mul _) ((hker_int.indicator hmeas_set).const_mul _))
    rw [integral_const_mul, hker_mass, mul_one, integral_const_mul,
      integral_indicator hmeas_set] at hmono
    have htail_val : ∫ x in {x : ℝ | δ ≤ |x - y|}, cauchyPoissonHeatKernel t (x - y) ≤
        2 * t / (Real.pi * δ) := by
      have htr : ∫ x in {x : ℝ | δ ≤ |x - y|}, cauchyPoissonHeatKernel t (x - y) =
          ∫ z in {z : ℝ | δ ≤ |z|}, cauchyPoissonHeatKernel t z := by
        have hmp := (measurePreserving_sub_right (volume : Measure ℝ) y).setIntegral_preimage_emb
          (Homeomorph.subRight y).measurableEmbedding (cauchyPoissonHeatKernel t)
          {z : ℝ | δ ≤ |z|}
        simpa [Set.preimage] using hmp
      rw [htr]
      have hsplit : {z : ℝ | δ ≤ |z|} = Iic (-δ) ∪ Ici δ := by
        ext z; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs']
      have hdisj : Disjoint (Iic (-δ)) (Ici δ) := by
        rw [Set.disjoint_iff]
        intro z hz
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici] at hz
        linarith [hz.1, hz.2]
      rw [hsplit, setIntegral_union hdisj measurableSet_Ici
        (integrable_cauchyPoissonHeatKernel ht).integrableOn
        (integrable_cauchyPoissonHeatKernel ht).integrableOn]
      have hsymm : ∫ z in Iic (-δ), cauchyPoissonHeatKernel t z =
          ∫ z in Ici δ, cauchyPoissonHeatKernel t z := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding (cauchyPoissonHeatKernel t) (Ici δ)
        have hpre : Neg.neg ⁻¹' Ici δ = Iic (-δ) := by ext z; simp
        rw [hpre] at hmp
        rw [← hmp]
        refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦
          (cauchyPoissonHeatKernel_neg t z).symm
      rw [hsymm, ← two_mul]
      have hbd_tail : ∫ z in Ici δ, cauchyPoissonHeatKernel t z ≤ t / (Real.pi * δ) := by
        have hpt_tail : ∀ z ∈ Ici δ,
            cauchyPoissonHeatKernel t z ≤ (t / Real.pi) * z ^ (-2 : ℝ) := by
          intro z hz
          have hz_pos : 0 < z := hδpos.trans_le hz
          rw [cauchyPoissonHeatKernel_real_of_pos ht, Real.rpow_neg hz_pos.le, Real.rpow_two,
            ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hpi_t : 0 ≤ t * Real.pi := by positivity
          nlinarith [sq_nonneg t]
        have hint_pow : IntegrableOn (fun z : ℝ ↦ (t / Real.pi) * z ^ (-2 : ℝ)) (Ioi δ) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδpos).const_mul _
        have hint_lhs : IntegrableOn (cauchyPoissonHeatKernel t) (Ioi δ) :=
          (integrable_cauchyPoissonHeatKernel ht).integrableOn
        rw [integral_Ici_eq_integral_Ioi]
        have hmono_tail := setIntegral_mono_on hint_lhs hint_pow measurableSet_Ioi fun z hz ↦
          hpt_tail z hz.out.le
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδpos]
          at hmono_tail
        have hpow_eval : (t / Real.pi) * (-δ ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1)) =
            t / (Real.pi * δ) := by
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
          field_simp [Real.pi_ne_zero, hδpos.ne']
        linarith
      calc 2 * ∫ z in Ici δ, cauchyPoissonHeatKernel t z
        _ ≤ 2 * (t / (Real.pi * δ)) := mul_le_mul_of_nonneg_left hbd_tail zero_le_two
        _ = 2 * t / (Real.pi * δ) := by ring
    have htail_bd : (2 * Mφ) * ∫ x in {x : ℝ | δ ≤ |x - y|}, cauchyPoissonHeatKernel t (x - y) ≤
        (4 * (Mφ + 1)) * (t / (Real.pi * δ)) := by
      have h1 := mul_le_mul_of_nonneg_left htail_val (by positivity : 0 ≤ 2 * Mφ)
      have h2 : (2 * Mφ) * (2 * t / (Real.pi * δ)) = (4 * Mφ) * (t / (Real.pi * δ)) := by ring
      have h3 : (4 * Mφ) * (t / (Real.pi * δ)) ≤ (4 * (Mφ + 1)) * (t / (Real.pi * δ)) := by
        have hnn : 0 ≤ t / (Real.pi * δ) := by positivity
        nlinarith [hMφ_nn]
      linarith
    have hdt_lt := hδt t ht ht_lt
    linarith
  have hfubini : ∀ (μ : Measure ℝ), Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ →
      ∀ {t : ℝ}, 0 < t →
        (∫ x : ℝ, φ x * poissonMeasureIntegral μ t x) =
          ∫ y : ℝ, (∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x) ∂μ := by
    intro μ hμ_int t ht
    have _ : SigmaFinite μ := sigmaFinite_of_integrable_inv_one_add_sq hμ_int
    have hswap := integral_integral_swap
      (f := fun x y ↦ cauchyPoissonHeatKernel t (x - y) * φ x) (hG_prod_gen μ hμ_int ht)
    rw [← hswap]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_mul_const, poissonMeasureIntegral_def, mul_comm]
  have hdom_lim : ∀ (μ : Measure ℝ), Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ →
      Tendsto (fun t : ℝ ↦ ∫ y : ℝ, (∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x) ∂μ)
        (𝓝[>] 0) (𝓝 (∫ y : ℝ, φ y ∂μ)) := by
    intro μ hμ_int
    have _ : SigmaFinite μ := sigmaFinite_of_integrable_inv_one_add_sq hμ_int
    let C₀ : ℝ := Mφ * (1 + (R + 1) ^ 2) +
      (4 * (1 + R ^ 2) / Real.pi) * (∫ x : ℝ, |φ x|) + 1
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ ↦ C₀ * (1 + y ^ 2)⁻¹) ?_ ?_ (hμ_int.const_mul C₀) ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hT one_pos)] with t ht
      exact (hG_prod_gen μ hμ_int ht.1).integral_prod_right.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hT one_pos)] with t ht
      have ht_pos : 0 < t := ht.1
      have ht_le1 : t ≤ 1 := ht.2.le.trans (min_le_right T 1)
      refine .of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs]
      have hker_int : Integrable (fun x : ℝ ↦ cauchyPoissonHeatKernel t (x - y)) :=
        (integrable_cauchyPoissonHeatKernel ht_pos).comp_sub_right y
      have hker_mass : ∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) = 1 := by
        rw [integral_sub_right_eq_self (μ := volume) (cauchyPoissonHeatKernel t) y,
          integral_cauchyPoissonHeatKernel ht_pos]
      have hprod_int : Integrable (fun x : ℝ ↦ cauchyPoissonHeatKernel t (x - y) * φ x) :=
        (hker_int.bdd_mul φ.continuous.aestronglyMeasurable (.of_forall fun x ↦ hphi_bdd x)).congr
          (.of_forall fun x ↦ mul_comm _ _)
      by_cases hy : |y| ≤ R + 1
      · have hle_phi : |∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x| ≤ Mφ := by
          rw [← Real.norm_eq_abs]
          calc ‖∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x‖
            _ ≤ ∫ x : ℝ, ‖cauchyPoissonHeatKernel t (x - y) * φ x‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * Mφ := by
                refine integral_mono hprod_int.norm (hker_int.mul_const _) fun x ↦ ?_
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cauchyPoissonHeatKernel_nonneg _ _)]
                exact mul_le_mul_of_nonneg_left (hphi_bdd x) (cauchyPoissonHeatKernel_nonneg _ _)
            _ = Mφ := by rw [integral_mul_const, hker_mass, one_mul]
        have hy_sq : 1 + y ^ 2 ≤ 1 + (R + 1) ^ 2 := by
          have : y ^ 2 ≤ (R + 1) ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
          linarith
        have h1_le : Mφ ≤ Mφ * (1 + (R + 1) ^ 2) * (1 + y ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hy_sq hMφ_nn
        have hC0 : Mφ * (1 + (R + 1) ^ 2) ≤ C₀ := by
          dsimp [C₀]; linarith [show 0 ≤ (4 * (1 + R ^ 2) / Real.pi) * (∫ x : ℝ, |φ x|) + 1 by
            exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _))
              zero_le_one]
        exact hle_phi.trans (h1_le.trans (mul_le_mul_of_nonneg_right hC0 (by positivity)))
      · have hyR : R + 1 < |y| := lt_of_not_ge hy
        have hpt : ∀ x : ℝ, ‖cauchyPoissonHeatKernel t (x - y) * φ x‖ ≤
            ((4 * (1 + R ^ 2) / Real.pi) * (1 + y ^ 2)⁻¹) * |φ x| := by
          intro x
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cauchyPoissonHeatKernel_nonneg _ _)]
          by_cases hxR : R < |x|
          · rw [hphi_zero x hxR, abs_zero, mul_zero, mul_zero]
          · have hx_le : |x| ≤ R := not_lt.mp hxR
            have hxy_ge1 : 1 ≤ |x - y| := by
              have htri := abs_sub_abs_le_abs_sub y x
              rw [abs_sub_comm] at htri
              linarith
            have hxy_sq : 1 + (x - y) ^ 2 ≤ 2 * (x - y) ^ 2 := by
              have : 1 ≤ (x - y) ^ 2 := by rw [← sq_abs (x - y)]; nlinarith
              linarith
            have h1y : 1 + y ^ 2 ≤ 2 * (1 + R ^ 2) * (1 + (x - y) ^ 2) := by
              have hxy : y ^ 2 ≤ 2 * (x ^ 2 + (x - y) ^ 2) := by nlinarith [sq_nonneg (2 * x - y)]
              have hxsq : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
              nlinarith [sq_nonneg (x - y)]
            have hker_bd : cauchyPoissonHeatKernel t (x - y) ≤
                (4 * (1 + R ^ 2) / Real.pi) * (1 + y ^ 2)⁻¹ := by
              rw [cauchyPoissonHeatKernel_real_of_pos ht_pos]
              have hxy_pos : 0 < (x - y) ^ 2 := by rw [← sq_abs (x - y)]; positivity
              calc t / (Real.pi * (t ^ 2 + (x - y) ^ 2))
                _ ≤ 1 / (Real.pi * (x - y) ^ 2) := by
                    have h1 : t * (Real.pi * (x - y) ^ 2) ≤
                        1 * (Real.pi * (t ^ 2 + (x - y) ^ 2)) := by
                      have h2 : t * (x - y) ^ 2 ≤ 1 * (t ^ 2 + (x - y) ^ 2) := by
                        nlinarith [sq_nonneg (x - y), sq_nonneg t]
                      have := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
                      linarith
                    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr h1
                _ ≤ (4 * (1 + R ^ 2) / Real.pi) * (1 + y ^ 2)⁻¹ := by
                    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
                    have h1' : 1 + y ^ 2 ≤ 4 * (1 + R ^ 2) * (x - y) ^ 2 := by
                      calc 1 + y ^ 2 ≤ 2 * (1 + R ^ 2) * (1 + (x - y) ^ 2) := h1y
                        _ ≤ 2 * (1 + R ^ 2) * (2 * (x - y) ^ 2) :=
                            mul_le_mul_of_nonneg_left hxy_sq (by positivity)
                        _ = 4 * (1 + R ^ 2) * (x - y) ^ 2 := by ring
                    have := mul_le_mul_of_nonneg_left h1' Real.pi_pos.le
                    linarith
            exact mul_le_mul_of_nonneg_right hker_bd (abs_nonneg _)
        have hle_out : |∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x| ≤
            (4 * (1 + R ^ 2) / Real.pi * (∫ x : ℝ, |φ x|)) * (1 + y ^ 2)⁻¹ := by
          rw [← Real.norm_eq_abs]
          calc ‖∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x‖
            _ ≤ ∫ x : ℝ, ‖cauchyPoissonHeatKernel t (x - y) * φ x‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ x : ℝ, ((4 * (1 + R ^ 2) / Real.pi) * (1 + y ^ 2)⁻¹) * |φ x| :=
                integral_mono hprod_int.norm (hphi_int.abs.const_mul _) hpt
            _ = (4 * (1 + R ^ 2) / Real.pi * (∫ x : ℝ, |φ x|)) * (1 + y ^ 2)⁻¹ := by
                rw [integral_const_mul]; ring
        have hC0 : 4 * (1 + R ^ 2) / Real.pi * (∫ x : ℝ, |φ x|) ≤ C₀ := by
          dsimp [C₀]; linarith [mul_nonneg hMφ_nn (by positivity : 0 ≤ 1 + (R + 1) ^ 2)]
        exact hle_out.trans (mul_le_mul_of_nonneg_right hC0 (by positivity))
    · exact .of_forall hconv_pt
  have hL1 := hdom_lim μ₁ hμ₁
  have hL2 := hdom_lim μ₂ hμ₂
  have heq_f : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫ y : ℝ, (∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x) ∂μ₁) =
        ∫ y : ℝ, (∫ x : ℝ, cauchyPoissonHeatKernel t (x - y) * φ x) ∂μ₂ := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    rw [← hfubini μ₁ hμ₁ ht.1, ← hfubini μ₂ hμ₂ ht.1]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [heq x t ht]
  exact tendsto_nhds_unique (hL1.congr' heq_f) hL2

end FractionalEvolution
