module

public import PaperLib.Probability.RandomWalk.BarrierWalk.CauchyExceedance
public import PaperLib.Probability.RandomWalk.BarrierWalk.SlowlyVaryingMean

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf

/-!
# Barrier Jump Count Limit Theorem in the Asymmetric Cauchy Domain

Formalizes Iksanov and Möhle (2008), Theorem 1.4 for `ProbabilityTheory.barrierJumpCount` of a
barrier random walk on `ℕ` with i.i.d. positive integer steps satisfying
`P(ξ₀ ≥ n) ~ ℓ(n) / n` (arbitrary slowly varying `ℓ`, no measurability binder), together with
concrete positive, infinite-expectation, and first-order counterexample witnesses on
`cauchyTailIIDMeasure`, under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.tendstoInMeasure_walkUndershoot_div_cauchyScale`: convergence in probability
  of `walkUndershoot ξ n / c(b(n))` to `0`.
* `ProbabilityTheory.tendstoInMeasure_barrierJumpCount_sub_walkExceedTime_div`: convergence in
  probability of `(barrierJumpCount ξ n - walkExceedTime ξ n) / a(n)` to `0`.
* `ProbabilityTheory.tendstoInDistribution_barrierJumpCount_cauchyDomain`,
  `ProbabilityTheory.tendsto_charFun_barrierJumpCount_cauchyDomain`: Iksanov–Möhle (2008)
  Theorem 1.4 distributional and characteristic-function convergence for `barrierJumpCount`.
* `ProbabilityTheory.not_integrable_cauchyTailIID_eval_zero`,
  `ProbabilityTheory.tendstoInDistribution_cauchyTailIID_barrierJumpCount`,
  `ProbabilityTheory.not_tendstoInDistribution_cauchyTailIID_barrierJumpCount_unshifted`:
  infinite-expectation, positive, and unshifted first-order counterexample witnesses on
  `cauchyTailIIDMeasure`.

## References

* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, CUP, 1987.
* A. Iksanov and M. Möhle, *On the number of jumps of random walks with a barrier*, Advances in
  Applied Probability **40** (2008), 206–228.
* Laura Eslava, Sergio I. López, Marco L. Ortiz, *A degree-biased cutting process for random
  recursive trees*, arXiv:2408.05168 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Real
open scoped Asymptotics BigOperators ENNReal Interval Topology

namespace ProbabilityTheory

private lemma equiv_div_one {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (h : u ~[l] v) (hv : ∀ᶠ i in l, v i ≠ 0) :
    Tendsto (fun i ↦ u i / v i) l (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one hv).mp h

private lemma measurable_natCast_affine {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ}
    (hf : Measurable f) (a b : ℝ) : Measurable (fun ω ↦ ((f ω : ℝ) - a) / b) :=
  (((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp hf).sub_const a).div_const b

private lemma tendsto_nat_of_cast {f : ℕ → ℕ}
    (hf : Tendsto (fun n ↦ (f n : ℝ)) atTop atTop) : Tendsto f atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_ge_atTop (M : ℝ))
    exact ⟨N, fun n hn ↦ Nat.cast_le.mp (hN n hn)⟩

private lemma measureReal_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma measureReal_le_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : s ≤ᵐ[P] t) : P.real s ≤ P.real t := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae h)

private lemma antitone_tailLt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℕ) : Antitone (fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) :=
  fun _ _ hab ↦ measureReal_mono fun _ h ↦ lt_of_le_of_lt hab h

private lemma tendsto_floor_add_div_atTop {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) (a : ℝ) :
    Tendsto (fun i ↦ ((⌊f i⌋₊ : ℝ) + a) / f i) l (𝓝 1) := by
  have h_lo : Tendsto (fun i ↦ 1 + (a - 1) * (f i)⁻¹) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp hf).const_mul (a - 1))
  have h_hi : Tendsto (fun i ↦ 1 + a * (f i)⁻¹) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp hf).const_mul a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi
    (hf.eventually_gt_atTop 0 |>.mono fun i hi ↦ ?_)
    (hf.eventually_gt_atTop 0 |>.mono fun i hi ↦ ?_)
  · have h1 : 1 + (a - 1) * (f i)⁻¹ = (f i + a - 1) / f i := by field_simp [hi.ne']; ring
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (f i)]) hi.le
  · have h1 : 1 + a * (f i)⁻¹ = (f i + a) / f i := by field_simp [hi.ne']
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith [Nat.floor_le hi.le]) hi.le

private lemma tendsto_floor_two_mul_div {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) :
    Tendsto (fun i ↦ (⌊2 * f i⌋₊ : ℝ) / f i) l (𝓝 2) := by
  have h1 :=
    (tendsto_floor_add_div_atTop (hf.const_mul_atTop (by norm_num : (0 : ℝ) < 2)) 0).const_mul 2
  rw [mul_one] at h1
  exact h1.congr' (hf.eventually_gt_atTop 0 |>.mono fun i hi ↦ by
    dsimp only [id_eq]; rw [add_zero]; field_simp [hi.ne'])

/-! ### 1. Undershoot Negligibility and Coupling Difference -/

section UndershootAndCoupling

private lemma sum_Icc_renewalWeight_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {n A B N : ℕ} (hB : B ≤ n) (hN : B + 1 ≤ N) :
    ∑ j ∈ Finset.Icc A B, renewalWeight P ξ (n - j) ≤
      ∫ ω, (walkExceedTime ξ N ω : ℝ) ∂P := by
  rcases lt_or_ge B A with hBA | hAB
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
  · have himg : ∑ j ∈ Finset.Icc A B, renewalWeight P ξ (n - j) =
        ∑ t ∈ (Finset.Icc A B).image (fun j ↦ n - j), renewalWeight P ξ t :=
      (Finset.sum_image fun x hx y hy _ ↦ by
        have hx' := (Finset.mem_Icc.mp hx).2.trans hB
        have hy' := (Finset.mem_Icc.mp hy).2.trans hB
        omega).symm
    have hsub : (Finset.Icc A B).image (fun j ↦ n - j) ⊆ Finset.Ico (n - B) (n - A + 1) := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
      rcases Finset.mem_Icc.mp hj with ⟨hAj, hjB⟩
      exact Finset.mem_Ico.mpr ⟨Nat.sub_le_sub_left hjB n, by omega⟩
    have hIco : ∑ t ∈ Finset.Ico (n - B) (n - A + 1), renewalWeight P ξ t =
        renewalSum P ξ (n - A + 1) - renewalSum P ξ (n - B) := by
      rw [renewalSum_def, renewalSum_def, eq_sub_iff_add_eq']
      exact Finset.sum_range_add_sum_Ico _ (by omega)
    rw [himg]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      renewalWeight_nonneg P ξ _).trans ?_
    rw [hIco, integral_walkExceedTime_eq_renewalSum hmeas hid hpos (by omega : 1 ≤ N)]
    exact (renewalSum_sub_le hmeas hindep hid hpos (by omega)).trans
      (monotone_renewalSum P ξ (by omega))

private lemma tendsto_walkExceedTime_gt_floor_two_mul_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {b c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    {s : ℕ → ℕ} (hs_top : Tendsto s atTop atTop)
    (hb_s_top : Tendsto (fun k ↦ b (s k : ℝ)) atTop atTop) {L_m : ℝ → ℝ}
    (hL_m : Asymptotics.IsSlowlyVarying L_m)
    (hm_int : (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, P.real {ω | y < (ξ 0 ω : ℝ)}) ~[atTop] L_m) :
    Tendsto (fun k ↦ P.real {ω | ⌊2 * b (s k : ℝ)⌋₊ < walkExceedTime ξ (s k) ω}) atTop (𝓝 0) := by
  have hc_top := tendsto_cauchyScale_atTop hℓ htail hc_lim
  let φ : ℝ → ℝ := cauchyDrift P (ξ 0) c
  let m_star : ℝ → ℝ := fun u ↦ ∫ y in (0 : ℝ)..u, P.real {ω | y < (ξ 0 ω : ℝ)}
  let K : ℕ → ℕ := fun k ↦ ⌊2 * b (s k : ℝ)⌋₊
  have hK_div : Tendsto (fun k ↦ (K k : ℝ) / b (s k : ℝ)) atTop (𝓝 2) :=
    tendsto_floor_two_mul_div hb_s_top
  have hK_top : Tendsto K atTop atTop := tendsto_nat_of_cast <| tendsto_atTop_mono
    (fun k ↦ show 2 * b (s k : ℝ) + -1 ≤ (K k : ℝ) by
      dsimp [K]; linarith [Nat.lt_floor_add_one (2 * b (s k : ℝ))])
    ((hb_s_top.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  have h_φ_pos_ev : ∀ᶠ x : ℝ in atTop, 0 < φ x := (eventually_gt_atTop (0 : ℝ)).mp
    ((hc_top.eventually (hm_int.eventually_pos hL_m.eventually_pos)).mono fun _ hm hx ↦ by
      dsimp only [φ]; rw [cauchyDrift_apply]; exact mul_pos hx hm)
  have h_φ_div_c : Tendsto (fun x : ℝ ↦ φ x / c x) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_cauchyScale_div_phi hℓ htail hc_lim, (hc_top.eventually_gt_atTop 0).mp
        (h_φ_pos_ev.mono fun _ hφ hc ↦ by
          dsimp only [φ] at hφ; rw [cauchyDrift_apply] at hφ; exact div_pos hc hφ)⟩)).congr
      fun _ ↦ by dsimp only [Function.comp_apply, φ]; rw [cauchyDrift_apply, inv_div]
  have h_s_le : ∀ᶠ k in atTop, (s k : ℝ) ≤ (4 / 7 : ℝ) * φ (K k : ℝ) := by
    have hφ_rat := equiv_div_one (hb_phi.comp_tendsto (tendsto_natCast_atTop_atTop.comp hs_top))
      ((tendsto_natCast_atTop_atTop.comp hs_top).eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne')
    filter_upwards [hb_s_top.eventually (eventually_cauchyScale_le_floor_two_mul hℓ htail hc_lim),
      hb_s_top.eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop.comp hs_top).eventually_gt_atTop 0,
      hK_div.eventually (lt_mem_nhds (by norm_num : (19 / 10 : ℝ) < 2)),
      hφ_rat.eventually (lt_mem_nhds (by norm_num : (19 / 20 : ℝ) < 1))]
      with k hck hb_pos hs0 hK2 hφ1
    dsimp only [Function.comp_apply, Pi.div_apply, id_eq] at hck hs0 hφ1
    have hm_mono : m_star (c (b (s k : ℝ))) ≤ m_star (c (K k : ℝ)) := by
      dsimp only [m_star]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((antitone_tailLt P (ξ 0)).intervalIntegrable (μ := volume) (b := c (b (s k : ℝ))))
        ((antitone_tailLt P (ξ 0)).intervalIntegrable (μ := volume)
          (a := c (b (s k : ℝ))) (b := c (K k : ℝ)))]
      linarith [intervalIntegral.integral_nonneg (μ := volume)
        (f := fun y ↦ P.real {ω | y < (ξ 0 ω : ℝ)}) hck fun _ _ ↦ measureReal_nonneg]
    have h1 : (K k : ℝ) / b (s k : ℝ) * φ (b (s k : ℝ)) ≤ φ (K k : ℝ) := by
      dsimp only [φ]; rw [cauchyDrift_apply, cauchyDrift_apply]
      calc (K k : ℝ) / b (s k : ℝ) * (b (s k : ℝ) * m_star (c (b (s k : ℝ))))
          = (K k : ℝ) * m_star (c (b (s k : ℝ))) := by field_simp [hb_pos.ne']
        _ ≤ (K k : ℝ) * m_star (c (K k : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_mono (Nat.cast_nonneg _)
    have h2 : (19 / 20 : ℝ) * (s k : ℝ) ≤ φ (b (s k : ℝ)) :=
      ((lt_div_iff₀ (Nat.cast_pos.mpr hs0)).mp hφ1).le
    nlinarith [hK2.le, Nat.cast_nonneg (α := ℝ) (s k)]
  have h_arg_neg_inf : Tendsto (fun k ↦ ((s k : ℝ) - φ (K k : ℝ) +
      Real.eulerMascheroniConstant * c (K k : ℝ)) / c (K k : ℝ)) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_
      (((h_φ_div_c.comp (tendsto_natCast_atTop_atTop.comp hK_top)).const_mul_atTop_of_neg
        (by norm_num : (-(3 / 7 : ℝ)) < 0)).atBot_add
        (tendsto_const_nhds (x := Real.eulerMascheroniConstant)))
    filter_upwards [h_s_le, (hc_top.comp (tendsto_natCast_atTop_atTop.comp
      hK_top)).eventually_gt_atTop 0] with k hsk hck
    dsimp only [Function.comp_apply] at hck ⊢
    have h1 := div_le_div_of_nonneg_right (by linarith : (s k : ℝ) - φ (K k : ℝ) ≤
      -(3 / 7 : ℝ) * φ (K k : ℝ)) hck.le
    rw [add_div, mul_div_cancel_right₀ _ hck.ne']; rw [mul_div_assoc] at h1; linarith
  have hW_cdf_cont : ∀ y : ℝ, ContinuousAt (cdf (spectrallyNegOneStableMeasure.map Neg.neg)) y :=
    fun y ↦ (Measure.continuousAt_cdf_iff _ y).mpr <| by
      rw [Measure.map_apply measurable_neg (measurableSet_singleton y),
        show Neg.neg ⁻¹' {y} = {-y} by ext x; simp]
      exact (Measure.continuousAt_cdf_iff _ (-y)).mp
        (continuous_cdf_spectrallyNegOneStableMeasure.continuousAt (x := -y))
  have hW_dist := tendstoInDistribution_partialSum_cauchyDomain hmeas hindep hid hℓ htail hc_lim
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := ((tendsto_cdf_atBot (spectrallyNegOneStableMeasure.map Neg.neg)).eventually
    (gt_mem_nhds (half_pos hε))).exists
  refine eventually_atTop.mp ?_
  filter_upwards [hs_top.eventually_ge_atTop 1, hK_top.eventually_ge_atTop 1,
    (hc_top.comp (tendsto_natCast_atTop_atTop.comp hK_top)).eventually_gt_atTop 0,
    h_arg_neg_inf.eventually_le_atBot M₀,
    ((hW_dist.tendsto_cdf_of_continuousAt (hW_cdf_cont M₀)).comp hK_top).eventually
      (gt_mem_nhds (lt_trans hM₀ (half_lt_self hε)))]
    with k hsk1 hK1 hck h_le_M₀ h_cdf_lt
  dsimp only [Function.comp_apply] at hck h_cdf_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ?_ h_cdf_lt
  rw [Measure.cdf_map P _ (hW_dist.forall_aemeasurable (K k)) M₀]
  refine measureReal_le_of_ae (ae_forall_one_le hid hpos |>.mono fun ω hω h_gt_K ↦ ?_)
  have hS_lt : stepPartialSum ξ (K k) ω < s k := by
    by_contra h_ge; push Not at h_ge
    exact h_gt_K.not_ge ((walkExceedTime_le_iff hω hsk1 hK1).mpr h_ge)
  rw [stepPartialSum_def] at hS_lt
  have hS_lt_real : (∑ i ∈ Finset.range (K k), (ξ i ω : ℝ)) < (s k : ℝ) := by exact_mod_cast hS_lt
  dsimp only [φ] at h_le_M₀ ⊢; rw [cauchyDrift_apply] at h_le_M₀
  exact (div_le_div_of_nonneg_right (by linarith) hck.le).trans h_le_M₀

private lemma tendsto_undershoot_middle_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {b c : ℝ → ℝ} (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    {s : ℕ → ℕ} (hs_top : Tendsto s atTop atTop)
    (hb_s_top : Tendsto (fun k ↦ b (s k : ℝ)) atTop atTop) {L_m : ℝ → ℝ}
    (hL_m_meas : Measurable L_m) (hL_m : Asymptotics.IsSlowlyVarying L_m)
    (hm_nat : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ L_m (n : ℝ)))
    (hm_int : (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, P.real {ω | y < (ξ 0 ω : ℝ)}) ~[atTop] L_m)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    Tendsto (fun k ↦ P.real {ω | ⌈ε * c (b (s k : ℝ))⌉₊ ≤ walkUndershoot ξ (s k) ω ∧
        walkUndershoot ξ (s k) ω ≤ min (s k) ⌊R * c (b (s k : ℝ))⌋₊}) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun k ↦ c (b (s k : ℝ))
  let m_star : ℝ → ℝ := fun y ↦ ∫ z in (0 : ℝ)..y, P.real {ω | z < (ξ 0 ω : ℝ)}
  let N_R : ℕ → ℕ := fun k ↦ ⌊R * u k⌋₊ + 1
  have hu_top : Tendsto u atTop atTop := (tendsto_cauchyScale_atTop hℓ htail hc_lim).comp hb_s_top
  have huR_top := hu_top.const_mul_atTop hR
  have hNR_top : Tendsto N_R atTop atTop := tendsto_nat_of_cast <| tendsto_atTop_mono
    (fun k ↦ by dsimp [N_R]; push_cast; exact (Nat.lt_floor_add_one (R * u k)).le) huR_top
  have hNR_div : Tendsto (fun k ↦ (N_R k : ℝ) / (R * u k)) atTop (𝓝 1) := by
    simpa [N_R] using tendsto_floor_add_div_atTop huR_top 1
  have hL_ratio : Tendsto (fun k ↦ L_m (u k) / L_m (N_R k : ℝ)) atTop (𝓝 1) := by
    have h_unif := Metric.tendstoUniformlyOn_iff.mp
      (hL_m.tendstoUniformlyOn_div hL_m_meas (a := R / 2) (b := 2 * R) (half_pos hR))
    have h_NR_u : Tendsto (fun k ↦ (N_R k : ℝ) / u k) atTop (𝓝 R) := by
      simpa [div_div_eq_mul_div, mul_comm R] using (hNR_div.const_mul R).congr'
        (hu_top.eventually_gt_atTop 0 |>.mono fun k hk ↦ by field_simp [hk.ne', hR.ne'])
    have h_L_NR : Tendsto (fun k ↦ L_m (N_R k : ℝ) / L_m (u k)) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro η hη; obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (h_unif η hη)
      filter_upwards [hu_top.eventually_ge_atTop T₁, hu_top.eventually_gt_atTop 0,
        h_NR_u.eventually (lt_mem_nhds (by linarith : R / 2 < R)),
        h_NR_u.eventually (gt_mem_nhds (by linarith : R < 2 * R))] with k hT hu0 hlo hhi
      have h1 := hT₁ (u k) hT ((N_R k : ℝ) / u k) ⟨hlo.le, hhi.le⟩
      rwa [dist_comm, div_mul_cancel₀ _ hu0.ne'] at h1
    simpa using h_L_NR.inv₀ one_ne_zero
  have h_rhs_zero : Tendsto (fun k ↦
      P.real {ω | ⌈ε * u k⌉₊ ≤ ξ 0 ω} * ∫ ω, (walkExceedTime ξ (N_R k) ω : ℝ) ∂P) atTop (𝓝 0) := by
    have h_ep := (tendsto_mul_tailLe_const_mul_cauchyScale hℓ htail hc_lim hε).comp hb_s_top
    have h_ex := (equiv_div_one (integral_walkExceedTime_isEquivalent hmeas hindep hid hpos hL_m
      hm_nat) ((tendsto_natCast_atTop_atTop.eventually_gt_atTop 0).mp
        ((tendsto_natCast_atTop_atTop.eventually hL_m.eventually_ne_zero).mono
          fun _ hL h0 ↦ div_ne_zero h0.ne' hL))).comp hNR_top
    have h_m := (equiv_div_one hm_int hL_m.eventually_ne_zero).comp hu_top
    let prod_fn : ℕ → ℝ := fun k ↦ (b (s k : ℝ) * P.real {ω | ε * u k ≤ (ξ 0 ω : ℝ)}) *
      ((∫ ω, (walkExceedTime ξ (N_R k) ω : ℝ) ∂P) / ((N_R k : ℝ) / L_m (N_R k : ℝ))) *
      ((N_R k : ℝ) / (R * u k)) * (L_m (u k) / L_m (N_R k : ℝ)) * (m_star (u k) / L_m (u k)) *
      (R * (u k / cauchyDrift P (ξ 0) c (b (s k : ℝ))))
    have h_lim : Tendsto prod_fn atTop (𝓝 0) := by
      simpa only [prod_fn, Function.comp_apply, Pi.div_apply, u, m_star, cauchyDrift_apply,
        mul_zero] using (((((h_ep.mul h_ex).mul hNR_div).mul hL_ratio).mul h_m).mul
          (((tendsto_cauchyScale_div_phi hℓ htail hc_lim).comp hb_s_top).const_mul R))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
      (Eventually.of_forall fun _ ↦
        mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)) ?_
    filter_upwards [hb_s_top.eventually_gt_atTop 0, hu_top.eventually_gt_atTop 0,
      hu_top.eventually hL_m.eventually_ne_zero,
      (tendsto_natCast_atTop_atTop.comp hNR_top).eventually hL_m.eventually_ne_zero,
      (tendsto_natCast_atTop_atTop.comp hs_top).eventually
        (hb_phi.eventually_pos (eventually_gt_atTop 0))] with k hbk huk hLuk hLNR hφk
    dsimp only [Function.comp_apply] at hLNR hφk
    have hm_ne : m_star (c (b (s k : ℝ))) ≠ 0 := fun h0 ↦ by
      dsimp only [m_star] at h0; rw [cauchyDrift_apply, h0, mul_zero] at hφk; exact hφk.false
    have heq : prod_fn k =
        P.real {ω | ε * u k ≤ (ξ 0 ω : ℝ)} * ∫ ω, (walkExceedTime ξ (N_R k) ω : ℝ) ∂P := by
      dsimp only [prod_fn, m_star, u] at huk hLuk hm_ne ⊢; rw [cauchyDrift_apply]
      field_simp [hbk.ne', huk.ne', hR.ne', hLuk, hLNR, (Nat.cast_pos.mpr (Nat.succ_pos _)).ne',
        hm_ne]
      rw [mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (Nat.succ_pos _)).ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (measureReal_mono fun _ hω ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr hω))
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(hu_top.const_mul_atTop hε).eventually_gt_atTop 0] with k hεu
  let A : ℕ := ⌈ε * u k⌉₊; let B : ℕ := min (s k) ⌊R * u k⌋₊
  have hA1 : 1 ≤ A := Nat.ceil_pos.mpr hεu
  have hset_eq : {ω | A ≤ walkUndershoot ξ (s k) ω ∧ walkUndershoot ξ (s k) ω ≤ B} =
      ⋃ j ∈ Finset.Icc A B, {ω | walkUndershoot ξ (s k) ω = j} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨_, ⟨h1, h2⟩, rfl⟩, fun ⟨_, ⟨h1, h2⟩, h⟩ ↦ h ▸ ⟨h1, h2⟩⟩
  rw [hset_eq, measureReal_biUnion_finset (s := Finset.Icc A B)
    (f := fun j ↦ {ω | walkUndershoot ξ (s k) ω = j})
    (fun _ _ _ _ hj ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hj (h1.symm.trans h2))
    (fun j _ ↦ (measurable_walkUndershoot hmeas (s k)) (measurableSet_singleton j))]
  have h_term : ∀ j ∈ Finset.Icc A B, P.real {ω | walkUndershoot ξ (s k) ω = j} ≤
      renewalWeight P ξ (s k - j) * P.real {ω | A ≤ ξ 0 ω} := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hAj, hjB⟩
    rw [measureReal_walkUndershoot_eq hmeas hindep hid hpos (hA1.trans hAj)
      (hjB.trans (min_le_left _ _))]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun _ h ↦ hAj.trans h)
      (renewalWeight_nonneg P ξ _)
  calc ∑ j ∈ Finset.Icc A B, P.real {ω | walkUndershoot ξ (s k) ω = j}
      ≤ P.real {ω | A ≤ ξ 0 ω} * ∑ j ∈ Finset.Icc A B, renewalWeight P ξ (s k - j) :=
        (Finset.sum_le_sum h_term).trans_eq (by rw [← Finset.sum_mul, mul_comm])
    _ ≤ P.real {ω | A ≤ ξ 0 ω} * ∫ ω, (walkExceedTime ξ (N_R k) ω : ℝ) ∂P :=
        mul_le_mul_of_nonneg_left (sum_Icc_renewalWeight_le hmeas hindep hid hpos
          (min_le_left _ _) (Nat.succ_le_succ (min_le_right _ _))) measureReal_nonneg

/-- **Undershoot convergence in probability**: under i.i.d. positive integer steps with
`P(ξ₀ ≥ n) ~ ℓ(n) / n`, `x P(ξ₀ ≥ c(x)) → 1`, and `φ(b(x)) ~ x` (without local boundedness of
`c` or second-order centering), `walkUndershoot ξ n / c(b(n)) → 0` in probability. -/
theorem tendstoInMeasure_walkUndershoot_div_cauchyScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦ (walkUndershoot ξ n ω : ℝ) / c (b (n : ℝ)))
      atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  obtain ⟨L_m, hL_m_meas, hL_m, hm_nat, hm_int⟩ :=
    exists_isSlowlyVarying_sum_tail_of_cauchyTail hpos hℓ htail
  have hc_top := tendsto_cauchyScale_atTop hℓ htail hc_lim
  have hcb_top := tendsto_cauchyScale_comp_atTop hℓ htail hb_pos hc_lim hb_phi
  let m_star : ℝ → ℝ := fun u ↦ ∫ y in (0 : ℝ)..u, P.real {ω | y < (ξ 0 ω : ℝ)}
  have h_m_div_u : Tendsto (fun u : ℝ ↦ m_star u / u) atTop (𝓝 0) := by
    have hprod := (equiv_div_one hm_int hL_m.eventually_ne_zero).mul
      (hL_m.tendsto_rpow_neg_mul_nhds_zero hL_m_meas zero_lt_one)
    rw [one_mul] at hprod
    exact hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mp (hL_m.eventually_ne_zero.mono
      fun u hLu hu ↦ by
        dsimp only [Pi.div_apply, m_star]; rw [Real.rpow_neg_one]; field_simp [hLu, hu.ne']))
  by_contra h_not; rw [Metric.tendsto_atTop] at h_not; push Not at h_not
  obtain ⟨δ, hδ_pos, hfreq⟩ := h_not
  obtain ⟨s, hs_mono, hs_ge⟩ := Filter.extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
  have hs_top := hs_mono.tendsto_atTop
  by_cases h_bdd : ∃ M : ℝ, ∀ K : ℕ, ∃ k ≥ K, b (s k : ℝ) ≤ M
  · obtain ⟨M, hM⟩ := h_bdd
    obtain ⟨r, hr_mono, hr_le⟩ := Filter.extraction_of_frequently_atTop (frequently_atTop.mpr hM)
    let t : ℕ → ℕ := fun j ↦ s (r j)
    have ht_top := hs_top.comp hr_mono.tendsto_atTop
    have ht_cb_top := hcb_top.comp (tendsto_natCast_atTop_atTop.comp ht_top)
    have ht_n_div : Tendsto (fun j ↦ (t j : ℝ) / c (b (t j : ℝ))) atTop (𝓝 0) := by
      have h_phi_rat := (equiv_div_one (hb_phi.comp_tendsto tendsto_natCast_atTop_atTop).symm
        ((hb_phi.comp_tendsto tendsto_natCast_atTop_atTop).eventually_pos
          (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0) |>.mono fun _ h ↦ h.ne')).comp
          ht_top
      have h_upper : Tendsto (fun j ↦ ((t j : ℝ) / cauchyDrift P (ξ 0) c (b (t j : ℝ))) *
          max M 0 * (m_star (c (b (t j : ℝ))) / c (b (t j : ℝ)))) atTop (𝓝 0) := by
        simpa using ((h_phi_rat.const_mul (max M 0)).mul (h_m_div_u.comp ht_cb_top)).congr
          fun j ↦ by
            dsimp only [Function.comp_apply, Pi.div_apply, id_eq]; rw [cauchyDrift_apply]; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
        (ht_cb_top.eventually_gt_atTop 0 |>.mono fun _ hcj ↦ div_nonneg (Nat.cast_nonneg _) hcj.le)
        ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.comp ht_top).eventually hb_pos,
        ht_cb_top.eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.comp ht_top).eventually
          (hb_phi.eventually_pos (eventually_gt_atTop 0))] with j hbt hcj hφt
      dsimp only [Function.comp_apply] at hbt hcj hφt
      have hm_ne : m_star (c (b (t j : ℝ))) ≠ 0 := fun h0 ↦ by
        dsimp only [m_star] at h0; rw [cauchyDrift_apply, h0, mul_zero] at hφt; exact hφt.false
      have h_eq : (t j : ℝ) / c (b (t j : ℝ)) =
          ((t j : ℝ) / cauchyDrift P (ξ 0) c (b (t j : ℝ))) * b (t j : ℝ) *
            (m_star (c (b (t j : ℝ))) / c (b (t j : ℝ))) := by
        dsimp only [m_star] at hm_ne ⊢; rw [cauchyDrift_apply]
        have hb0 : b (t j : ℝ) ≠ 0 := by dsimp only [t]; exact hbt.ne'
        have hm0 : ∫ y in (0 : ℝ)..c (b (t j : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)} ≠ 0 := hm_ne
        calc (t j : ℝ) / c (b (t j : ℝ))
            = ((t j : ℝ) * (b (t j : ℝ) *
                ∫ y in (0 : ℝ)..c (b (t j : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)}) /
                (b (t j : ℝ) * ∫ y in (0 : ℝ)..c (b (t j : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)})) /
                c (b (t j : ℝ)) := by rw [mul_div_cancel_right₀ _ (mul_ne_zero hb0 hm0)]
          _ = ((t j : ℝ) / (b (t j : ℝ) *
                ∫ y in (0 : ℝ)..c (b (t j : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)})) *
                b (t j : ℝ) *
                ((∫ y in (0 : ℝ)..c (b (t j : ℝ)), P.real {ω | y < (ξ 0 ω : ℝ)}) /
                  c (b (t j : ℝ))) := by ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hr_le j).trans (le_max_left _ _)) (div_nonneg (Nat.cast_nonneg _) hφt.le))
        (div_nonneg (intervalIntegral.integral_nonneg hcj.le fun _ _ ↦ measureReal_nonneg) hcj.le)
    obtain ⟨j, hcj, hlt_ε, h_geδ⟩ := ((ht_cb_top.eventually_gt_atTop 0).and
      ((ht_n_div.eventually (gt_mem_nhds hε)).and
        (Eventually.of_forall fun j ↦ hs_ge (r j)))).exists
    change 0 < c (b (t j : ℝ)) at hcj
    have hempty : {ω | ε ≤ ‖(walkUndershoot ξ (t j) ω : ℝ) / c (b (t j : ℝ)) - 0‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, sub_zero,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hcj.le)]
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (walkUndershoot_le ξ (t j) ω))
        hcj.le).trans_lt hlt_ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, hempty,
      measureReal_empty] at h_geδ
    linarith
  · push Not at h_bdd
    have hb_s_top : Tendsto (fun k ↦ b (s k : ℝ)) atTop atTop := tendsto_atTop.mpr fun M ↦
      eventually_atTop.mpr <| let ⟨K, hK⟩ := h_bdd M; ⟨K, fun k hk ↦ (hK k hk).le⟩
    let u : ℕ → ℝ := fun k ↦ c (b (s k : ℝ)); let K : ℕ → ℕ := fun k ↦ ⌊2 * b (s k : ℝ)⌋₊
    let R : ℝ := max (ε + 1) (16 / δ)
    have hR_pos : 0 < R := hε.trans (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have hR_bound : 2 / R < δ / 4 := by
      have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
        (le_max_right (ε + 1) (16 / δ))
      linarith [show (2 : ℝ) / (16 / δ) = δ / 8 by field_simp [hδ_pos.ne']; ring]
    have hP1 := (tendsto_walkExceedTime_gt_floor_two_mul_zero hmeas hindep hid hpos hℓ htail hc_lim
      hb_phi hs_top hb_s_top hL_m hm_int).eventually (gt_mem_nhds (by positivity : 0 < δ / 4))
    have hP2 : ∀ᶠ k in atTop, P.real
        (⋃ i ∈ Finset.range (K k), {ω | R * u k < (ξ i ω : ℝ)}) < δ / 4 := by
      have h_lim : Tendsto (fun k ↦ ((K k : ℝ) / b (s k : ℝ)) *
          (b (s k : ℝ) * P.real {ω | R * u k ≤ (ξ 0 ω : ℝ)})) atTop (𝓝 (2 / R)) := by
        simpa [div_eq_mul_inv] using (tendsto_floor_two_mul_div hb_s_top).mul
          ((tendsto_mul_tailLe_const_mul_cauchyScale hℓ htail hc_lim hR_pos).comp hb_s_top)
      filter_upwards [hb_s_top.eventually_gt_atTop 0, h_lim.eventually (gt_mem_nhds hR_bound)]
        with k hbk hk_lt
      refine lt_of_le_of_lt ?_ hk_lt
      calc P.real (⋃ i ∈ Finset.range (K k), {ω | R * u k < (ξ i ω : ℝ)})
          ≤ ∑ i ∈ Finset.range (K k), P.real {ω | R * u k < (ξ i ω : ℝ)} :=
            measureReal_biUnion_finset_le _ _
        _ = (K k : ℝ) * P.real {ω | R * u k < (ξ 0 ω : ℝ)} := by
            rw [Finset.sum_congr rfl fun i _ ↦ ?_, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
            rw [measureReal_def, measureReal_def]; exact congrArg ENNReal.toReal
              ((hid i).measure_mem_eq
                (measurableSet_Ioi.preimage (measurable_of_countable (f := (Nat.cast : ℕ → ℝ)))))
        _ ≤ ((K k : ℝ) / b (s k : ℝ)) * (b (s k : ℝ) * P.real {ω | R * u k ≤ (ξ 0 ω : ℝ)}) := by
            have hle_m : P.real {ω | R * u k < (ξ 0 ω : ℝ)} ≤
                P.real {ω | R * u k ≤ (ξ 0 ω : ℝ)} :=
              measureReal_mono (fun _ (h : R * u k < (ξ 0 _ : ℝ)) ↦ h.le)
            have hmono := mul_le_mul_of_nonneg_left hle_m (Nat.cast_nonneg (K k))
            exact hmono.trans_eq (by
              calc (K k : ℝ) * P.real {ω | R * u k ≤ (ξ 0 ω : ℝ)}
                  = ((K k : ℝ) * b (s k : ℝ) / b (s k : ℝ)) *
                      P.real {ω | R * u k ≤ (ξ 0 ω : ℝ)} := by rw [mul_div_cancel_right₀ _ hbk.ne']
                _ = ((K k : ℝ) / b (s k : ℝ)) *
                      (b (s k : ℝ) * P.real {ω | R * u k ≤ (ξ 0 ω : ℝ)}) := by ring)
    have hP3 := (tendsto_undershoot_middle_zero hmeas hindep hid hpos hℓ htail hc_lim hb_phi hs_top
      hb_s_top hL_m_meas hL_m hm_nat hm_int hε hR_pos).eventually
        (gt_mem_nhds (by positivity : 0 < δ / 4))
    obtain ⟨k, hsk1, hu_pos, h1, h2, h3, hge_δ⟩ := ((hs_top.eventually_ge_atTop 1).and
      (((hc_top.comp hb_s_top).eventually_gt_atTop 0).and (hP1.and (hP2.and (hP3.and
        (Eventually.of_forall hs_ge)))))).exists
    change 0 < u k at hu_pos
    have hae_split : {ω | ε ≤ ‖(walkUndershoot ξ (s k) ω : ℝ) / u k - 0‖} ≤ᵐ[P]
        {ω | K k < walkExceedTime ξ (s k) ω} ∪
          (⋃ i ∈ Finset.range (K k), {ω | R * u k < (ξ i ω : ℝ)}) ∪
          {ω | ⌈ε * u k⌉₊ ≤ walkUndershoot ξ (s k) ω ∧
            walkUndershoot ξ (s k) ω ≤ min (s k) ⌊R * u k⌋₊} := by
      filter_upwards [ae_forall_one_le hid hpos] with ω hω h_norm
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hu_pos.le),
        le_div_iff₀ hu_pos] at h_norm
      by_cases hK_gt : K k < walkExceedTime ξ (s k) ω
      · exact Or.inl (Or.inl hK_gt)
      · by_cases hR_lt : R * u k < (walkUndershoot ξ (s k) ω : ℝ)
        · let i := walkExceedTime ξ (s k) ω - 1
          refine Or.inl (Or.inr (Set.mem_biUnion (x := i) (Finset.mem_range.mpr ?_) ?_))
          · have hpos_ex := walkExceedTime_pos hω hsk1
            have hle_K := not_lt.mp hK_gt
            omega
          · have hS : s k ≤ stepPartialSum ξ (i + 1) ω :=
              (Nat.sub_add_cancel (walkExceedTime_pos hω hsk1)).symm ▸
                le_stepPartialSum_walkExceedTime hω
            rw [stepPartialSum_succ] at hS
            refine hR_lt.trans_le (Nat.cast_le.mpr ?_)
            rw [walkUndershoot_def]; change s k - stepPartialSum ξ i ω ≤ ξ i ω; omega
        · exact Or.inr ⟨Nat.ceil_le.mpr h_norm, le_min (walkUndershoot_le ξ (s k) ω)
            (Nat.le_floor (not_lt.mp hR_lt))⟩
    have hm := (measureReal_le_of_ae hae_split).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hge_δ; linarith

private lemma measureReal_undershoot_and_excess_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | walkUndershoot ξ n ω = k ∧
        t ≤ ((barrierJumpCount ξ n ω - (walkExceedTime ξ n ω - 1) : ℕ) : ℝ)} ≤
      P.real {ω | walkUndershoot ξ n ω = k} * ((∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P) / t) := by
  let S_m : ℕ → Finset ℕ := fun j ↦
    (Finset.range (n + 1)).filter (fun m ↦ j ≤ m ∧ t ≤ ((m - j : ℕ) : ℝ))
  let E_k : Set Ω := ⋃ j ∈ Finset.range (n + 1), ⋃ m ∈ S_m j,
    {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k ∧ barrierJumpCount ξ n ω = m}
  have hae : {ω | walkUndershoot ξ n ω = k ∧
        t ≤ ((barrierJumpCount ξ n ω - (walkExceedTime ξ n ω - 1) : ℕ) : ℝ)} ≤ᵐ[P] E_k :=
    (ae_forall_one_le hid hpos).mono fun ω hω ⟨hUk, h_ge⟩ ↦ by
      have h1 := walkExceedTime_le n hω
      have h2 := barrierJumpCount_le (n := n) hω
      have h3 := barrierJumpCount_eq_walkExceedTime_sub_one_add hω hn (ξ := ξ) (ω := ω)
      exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, h_ge⟩) ⟨rfl, hUk, rfl⟩)
  have hEk_le : P.real E_k ≤ ∑ j ∈ Finset.range (n + 1), ∑ m ∈ S_m j,
      P.real {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k ∧
        barrierJumpCount ξ n ω = m} :=
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
      measureReal_biUnion_finset_le _ _)
  have h_j_bd : ∀ j ∈ Finset.range (n + 1), ∑ m ∈ S_m j,
      P.real {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k ∧
        barrierJumpCount ξ n ω = m} ≤
      P.real {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k} *
        ((∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P) / t) := fun j _ ↦ by
    rw [Finset.sum_congr rfl fun m hm ↦
      measureReal_walkExceedTime_sub_one_and_undershoot_and_barrierJumpCount hmeas hindep hid hpos
        hk1 hkn (Finset.mem_filter.mp hm).2.1, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    calc ∑ m ∈ S_m j, P.real {ω | barrierJumpCount ξ k ω = m - j}
        = P.real (⋃ m ∈ S_m j, {ω | barrierJumpCount ξ k ω = m - j}) :=
          (measureReal_biUnion_finset (s := S_m j)
            (f := fun m ↦ {ω | barrierJumpCount ξ k ω = m - j})
            (fun m₁ hm₁ m₂ hm₂ hm ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hm (by
              have hm1_ge := (Finset.mem_filter.mp hm₁).2.1
              have hm2_ge := (Finset.mem_filter.mp hm₂).2.1
              change barrierJumpCount ξ k ω = m₁ - j at h1
              change barrierJumpCount ξ k ω = m₂ - j at h2; omega))
            (fun _ _ ↦ (measurable_barrierJumpCount hmeas k) (measurableSet_singleton _))).symm
      _ ≤ P.real {ω | t ≤ (barrierJumpCount ξ k ω : ℝ)} := measureReal_mono fun ω hω ↦ by
          rcases Set.mem_iUnion₂.mp hω with ⟨m, hm, hm_eq⟩
          change barrierJumpCount ξ k ω = m - j at hm_eq
          change t ≤ (barrierJumpCount ξ k ω : ℝ)
          rw [hm_eq]; exact (Finset.mem_filter.mp hm).2.2
      _ ≤ (∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P) / t := (le_div_iff₀' ht).mpr
          (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
            (integrable_barrierJumpCount hmeas hid hpos k) _)
  have h_sum_j : ∑ j ∈ Finset.range (n + 1),
      P.real {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k} ≤
      P.real {ω | walkUndershoot ξ n ω = k} := by
    rw [← measureReal_biUnion_finset (s := Finset.range (n + 1))
      (f := fun j ↦ {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k})
      (fun _ _ _ _ hj ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hj (h1.1.symm.trans h2.1))
      (fun j _ ↦ ((measurable_walkExceedTime hmeas n).sub_const 1
        (measurableSet_singleton j)).inter
        ((measurable_walkUndershoot hmeas n) (measurableSet_singleton k)))]
    exact measureReal_mono fun _ hω ↦ (Set.mem_iUnion₂.mp hω).choose_spec.2.2
  calc P.real {ω | walkUndershoot ξ n ω = k ∧
        t ≤ ((barrierJumpCount ξ n ω - (walkExceedTime ξ n ω - 1) : ℕ) : ℝ)}
      ≤ P.real E_k := measureReal_le_of_ae hae
    _ ≤ (∑ j ∈ Finset.range (n + 1),
          P.real {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k}) *
          ((∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P) / t) :=
        hEk_le.trans ((Finset.sum_le_sum h_j_bd).trans_eq (by rw [← Finset.sum_mul]))
    _ ≤ P.real {ω | walkUndershoot ξ n ω = k} * ((∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P) / t) :=
        mul_le_mul_of_nonneg_right h_sum_j
          (div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) ht.le)

/-- **Coupling excess convergence in probability**: under i.i.d. positive integer steps with
`P(ξ₀ ≥ n) ~ ℓ(n) / n`, `x P(ξ₀ ≥ c(x)) → 1`, `φ(b(x)) ~ x`, and `a(x) ~ x⁻¹ b(x) c(b(x))`
(without second-order centering or local boundedness of `c`),
`(barrierJumpCount ξ n - walkExceedTime ξ n) / a(n) → 0` in probability. -/
theorem tendstoInMeasure_barrierJumpCount_sub_walkExceedTime_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x))) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦
        ((barrierJumpCount ξ n ω : ℝ) - (walkExceedTime ξ n ω : ℝ)) / a (n : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro δ hδ; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨L_m, hL_m_meas, hL_m, hm_nat, hm_int⟩ :=
    exists_isSlowlyVarying_sum_tail_of_cauchyTail hpos hℓ htail
  have ha_top := (tendsto_a_atTop hpos hℓ htail hb_pos hc_lim hb_phi ha_equiv).comp
    tendsto_natCast_atTop_atTop
  have hu_top := (tendsto_cauchyScale_comp_atTop hℓ htail hb_pos hc_lim hb_phi).comp
    tendsto_natCast_atTop_atTop
  let u : ℕ → ℝ := fun n ↦ c (b (n : ℝ))
  have ha_uL : Tendsto (fun n : ℕ ↦ a (n : ℝ) / (u n / L_m (u n))) atTop (𝓝 1) := by
    have h_am := (tendsto_a_mul_tailLt_div_cauchyScale hℓ htail hb_pos hc_lim hb_phi ha_equiv).comp
      tendsto_natCast_atTop_atTop
    have hm_rat := (equiv_div_one hm_int.symm
      ((hm_int.eventually_pos hL_m.eventually_pos).mono fun _ h ↦ h.ne')).comp hu_top
    have hprod := h_am.mul hm_rat; rw [one_mul] at hprod
    refine hprod.congr' (hu_top.eventually_gt_atTop 0 |>.mp
      (hu_top.eventually hL_m.eventually_ne_zero |>.mp
        (hu_top.eventually (hm_int.eventually_pos hL_m.eventually_pos) |>.mono
          fun n hmu hLu hun ↦ ?_)))
    dsimp only [Function.comp_apply, Pi.div_apply, u] at hun hLu hmu ⊢
    field_simp [hun.ne', hLu, hmu.ne']
  have hM_rat := equiv_div_one
    (integral_barrierJumpCount_isEquivalent hmeas hindep hid hpos hL_m hm_nat)
    ((eventually_gt_atTop 0).mp
      (tendsto_natCast_atTop_atTop.eventually hL_m.eventually_ne_zero |>.mono
        fun _ hL h0 ↦ div_ne_zero (Nat.cast_pos.mpr h0).ne' hL))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hM_rat.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨T₀, hT₀_pos, hL_inv_pos, hpot⟩ := hL_m.inv.exists_potter_bound hL_m_meas.inv
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  let K₁ : ℕ := max (max K₀ 1) (⌈T₀⌉₊ + 1); let η : ℝ := min (1 / 4) ((ε * δ / 64) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hη_bd : (16 / δ) * η ^ (1 / 2 : ℝ) ≤ ε / 4 := by
    have h1 : η ^ (1 / 2 : ℝ) ≤ ε * δ / 64 := (Real.rpow_le_rpow hη_pos.le (min_le_right _ _)
      (by norm_num)).trans_eq (by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)])
    calc (16 / δ) * η ^ (1 / 2 : ℝ) ≤ (16 / δ) * (ε * δ / 64) := mul_le_mul_of_nonneg_left h1
          (by positivity)
      _ = ε / 4 := by field_simp [hδ.ne']; ring
  have hU_in := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_walkUndershoot_div_cauchyScale hmeas hindep hid hpos hℓ htail hb_pos
      hc_lim hb_phi)) η hη_pos
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop 1, ha_top.eventually_ge_atTop (2 / δ),
    ha_top.eventually_ge_atTop (8 * (K₁ : ℝ) / (ε * δ)), hu_top.eventually_ge_atTop T₀,
    ha_uL.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_atTop.mpr ((Metric.tendsto_atTop.mp hU_in) (ε / 2) (half_pos hε))]
    with n hn han_δ han_K hun_T ha_low hU_lt
  dsimp only [Function.comp_apply] at han_δ han_K hun_T
  have ha_pos : 0 < a (n : ℝ) := lt_of_lt_of_le (by positivity) han_δ
  have hu_pos : 0 < u n := hT₀_pos.trans_le hun_T
  have hU_lt' : P.real {ω | η * u n < (walkUndershoot ξ n ω : ℝ)} < ε / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hU_lt
    refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hU_lt
    change η ≤ ‖(walkUndershoot ξ n ω : ℝ) / c (b (n : ℝ)) - 0‖
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hu_pos.le)]
    exact ((lt_div_iff₀ hu_pos).mpr hω).le
  let B : ℕ := min n ⌊η * u n⌋₊
  let E_good : Set Ω := ⋃ k ∈ Finset.Icc 1 B, {ω | walkUndershoot ξ n ω = k ∧
    (δ / 2) * a (n : ℝ) ≤ ((barrierJumpCount ξ n ω - (walkExceedTime ξ n ω - 1) : ℕ) : ℝ)}
  have hae_sub : {ω | δ ≤ ‖((barrierJumpCount ξ n ω : ℝ) -
      (walkExceedTime ξ n ω : ℝ)) / a (n : ℝ) - 0‖} ≤ᵐ[P]
      {ω | η * u n < (walkUndershoot ξ n ω : ℝ)} ∪ E_good :=
    (ae_forall_one_le hid hpos).mono fun ω hω h_norm ↦ by
      by_cases hU : η * u n < (walkUndershoot ξ n ω : ℝ)
      · exact Or.inl hU
      · right; refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨walkUndershoot_pos hω hn,
          le_min (walkUndershoot_le ξ n ω) (Nat.le_floor (not_lt.mp hU))⟩) ⟨rfl, ?_⟩
        have hN1 := walkExceedTime_pos hω hn
        have hdecomp := barrierJumpCount_eq_walkExceedTime_sub_one_add hω hn (ξ := ξ) (ω := ω)
        change δ ≤ ‖((barrierJumpCount ξ n ω : ℝ) -
          (walkExceedTime ξ n ω : ℝ)) / a (n : ℝ) - 0‖ at h_norm
        rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos ha_pos, le_div_iff₀ ha_pos] at h_norm
        have h_cast : (barrierJumpCount ξ n ω : ℝ) - (walkExceedTime ξ n ω : ℝ) =
            ((barrierJumpCount ξ n ω - (walkExceedTime ξ n ω - 1) : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hN1, Nat.cast_one]; ring
        have h1_le : 1 ≤ (δ / 2) * a (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left han_δ (by positivity : 0 ≤ δ / 2)
          have : (δ / 2) * (2 / δ) = 1 := by field_simp [hδ.ne']
          linarith
        have habs : |((barrierJumpCount ξ n ω - (walkExceedTime ξ n ω - 1) : ℕ) : ℝ) - 1| ≤
            ((barrierJumpCount ξ n ω - (walkExceedTime ξ n ω - 1) : ℕ) : ℝ) + 1 :=
          (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_one])
        rw [h_cast] at h_norm; linarith
  have h_k_bd : ∀ k ∈ Finset.Icc 1 B,
      (∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P) / ((δ / 2) * a (n : ℝ)) ≤ ε / 4 := fun k hk ↦ by
    have hk_le_ηu : (k : ℝ) ≤ η * u n := (Nat.cast_le.mpr
      ((Finset.mem_Icc.mp hk).2.trans (min_le_right _ _))).trans
      (Nat.floor_le (mul_nonneg hη_pos.le hu_pos.le))
    by_cases hkK : k < K₁
    · calc (∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P) / ((δ / 2) * a (n : ℝ))
          ≤ (K₁ : ℝ) / ((δ / 2) * a (n : ℝ)) := div_le_div_of_nonneg_right
            ((integral_mono_ae (integrable_barrierJumpCount hmeas hid hpos k) (integrable_const _)
              ((ae_forall_one_le hid hpos).mono fun _ hω ↦
                Nat.cast_le.mpr ((barrierJumpCount_le hω).trans hkK.le))).trans_eq (by simp))
            (by positivity)
        _ ≤ ε / 4 := by
            rw [div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left han_K (by positivity : 0 ≤ ε * δ / 8)
            have : ε * δ / 8 * (8 * (K₁ : ℝ) / (ε * δ)) = (K₁ : ℝ) := by field_simp [hε.ne', hδ.ne']
            linarith
    · push Not at hkK
      have hk_ge_T : T₀ ≤ (k : ℝ) := (Nat.le_ceil T₀).trans (Nat.cast_le.mpr
        ((Nat.le_succ _).trans ((le_max_right _ _).trans hkK)))
      have hk_pos : (0 : ℝ) < (k : ℝ) := hT₀_pos.trans_le hk_ge_T
      have hLk_pos := hL_inv_pos _ hk_ge_T; have hLu_pos := hL_inv_pos _ hun_T
      have hM_le : ∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P ≤ 2 * ((k : ℝ) / L_m (k : ℝ)) :=
        ((div_lt_iff₀ (div_pos hk_pos (inv_pos.mp hLk_pos))).mp
          (hK₀ k ((le_max_left _ _ |>.trans (le_max_left _ _)).trans hkK))).le
      have hpot' := hpot (u n) hun_T (k : ℝ) hk_ge_T
      rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hk_pos hu_pos)
        ((div_le_one hu_pos).mpr (hk_le_ηu.trans (mul_le_of_le_one_left hu_pos.le
          ((min_le_left _ _).trans (by norm_num))))) (by norm_num : (0 : ℝ) < 1 / 2)] at hpot'
      have h_pow : ((k : ℝ) / u n) * ((k : ℝ) / u n) ^ (-(1 / 2 : ℝ)) =
          ((k : ℝ) / u n) ^ (1 / 2 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one ((k : ℝ) / u n)]
        rw [← Real.rpow_add (div_pos hk_pos hu_pos)]; norm_num
      have h_ratio_le :
          ((k : ℝ) / L_m (k : ℝ)) / (u n / L_m (u n)) ≤ 2 * η ^ (1 / 2 : ℝ) := calc
        ((k : ℝ) / L_m (k : ℝ)) / (u n / L_m (u n))
            = ((k : ℝ) / u n) * ((L_m (k : ℝ))⁻¹ / (L_m (u n))⁻¹) := by
              field_simp [hu_pos.ne', (inv_pos.mp hLk_pos).ne', (inv_pos.mp hLu_pos).ne']
        _ ≤ ((k : ℝ) / u n) * (2 * ((k : ℝ) / u n) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hpot' (div_nonneg hk_pos.le hu_pos.le)
        _ = 2 * ((k : ℝ) / u n) ^ (1 / 2 : ℝ) := by rw [← h_pow]; ring
        _ ≤ 2 * η ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (div_nonneg hk_pos.le hu_pos.le) ((div_le_iff₀ hu_pos).mpr hk_le_ηu) (by norm_num))
            (by norm_num)
      have ha_ge : (1 / 2 : ℝ) * (u n / L_m (u n)) ≤ a (n : ℝ) :=
        ((lt_div_iff₀ (div_pos hu_pos (inv_pos.mp hLu_pos))).mp ha_low).le
      have h_Mk_le : ∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P ≤ 8 * η ^ (1 / 2 : ℝ) * a (n : ℝ) := by
        have := (div_le_iff₀ (div_pos hu_pos (inv_pos.mp hLu_pos))).mp h_ratio_le
        linarith [mul_le_mul_of_nonneg_left ha_ge (by positivity : 0 ≤ 4 * η ^ (1 / 2 : ℝ))]
      calc (∫ ω, (barrierJumpCount ξ k ω : ℝ) ∂P) / ((δ / 2) * a (n : ℝ))
          ≤ (8 * η ^ (1 / 2 : ℝ) * a (n : ℝ)) / ((δ / 2) * a (n : ℝ)) :=
            div_le_div_of_nonneg_right h_Mk_le (by positivity)
        _ = (16 / δ) * η ^ (1 / 2 : ℝ) := by field_simp [ha_pos.ne', hδ.ne']; ring
        _ ≤ ε / 4 := hη_bd
  have hsum_U : ∑ k ∈ Finset.Icc 1 B, P.real {ω | walkUndershoot ξ n ω = k} ≤ 1 := by
    rw [← measureReal_biUnion_finset (s := Finset.Icc 1 B)
      (f := fun k ↦ {ω | walkUndershoot ξ n ω = k})
      (fun _ _ _ _ hk ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hk (h1.symm.trans h2))
      (fun k _ ↦ (measurable_walkUndershoot hmeas n) (measurableSet_singleton k))]
    exact measureReal_le_one P _
  have hE_lt : P.real E_good < ε / 2 := calc
    P.real E_good ≤ ∑ k ∈ Finset.Icc 1 B, P.real {ω | walkUndershoot ξ n ω = k ∧
        (δ / 2) * a (n : ℝ) ≤ ((barrierJumpCount ξ n ω - (walkExceedTime ξ n ω - 1) : ℕ) : ℝ)} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ (∑ k ∈ Finset.Icc 1 B, P.real {ω | walkUndershoot ξ n ω = k}) * (ε / 4) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun k hk ↦ (measureReal_undershoot_and_excess_le hmeas hindep hid
            hpos hn (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans (min_le_left _ _))
            (by positivity)).trans (mul_le_mul_of_nonneg_left (h_k_bd k hk) measureReal_nonneg)
    _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hsum_U (by positivity)
    _ < ε / 2 := by linarith
  have hsub := (measureReal_le_of_ae hae_sub).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

end UndershootAndCoupling

/-! ### 2. Iksanov–Möhle (2008) Theorem 1.4: Distributional Limit for `barrierJumpCount` -/

section DistributionalLimit

/-- **Iksanov–Möhle (2008) Theorem 1.4**: under i.i.d. positive integer steps with
`P(ξ₀ ≥ n) ~ ℓ(n) / n`, `x P(ξ₀ ≥ c(x)) → 1`, `φ(b(x)) ~ x`, `a(x) ~ x⁻¹ b(x) c(b(x))`, and
the second-order centering condition `(n - φ(b(n)) + γ c(b(n))) / c(b(n)) → 0`, the normalized
accepted jump count `(barrierJumpCount ξ n - b(n)) / a(n)` converges in distribution to the
spectrally negative 1-stable law `spectrallyNegOneStableMeasure`. -/
theorem tendstoInDistribution_barrierJumpCount_cauchyDomain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x)))
    (hcenter : Tendsto (fun n : ℕ ↦ ((n : ℝ) - cauchyDrift P (ξ 0) c (b (n : ℝ)) +
      Real.eulerMascheroniConstant * c (b (n : ℝ))) / c (b (n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ ((barrierJumpCount ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ))
      atTop id (fun _ ↦ P) spectrallyNegOneStableMeasure := by
  have hN := tendstoInDistribution_walkExceedTime_cauchyDomain hmeas hindep hid hpos hℓ htail
    hb_pos hc_lim hb_phi ha_equiv hcenter
  have hdiff := tendstoInMeasure_barrierJumpCount_sub_walkExceedTime_div hmeas hindep hid hpos hℓ
    htail hb_pos hc_lim hb_phi ha_equiv
  have hM_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ ((barrierJumpCount ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ)) P := fun n ↦
    ((((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_barrierJumpCount hmeas n)).sub_const _).div_const _).aemeasurable
  have hdiff' : TendstoInMeasure P
      ((fun (n : ℕ) (ω : Ω) ↦ ((barrierJumpCount ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ)) -
        (fun (n : ℕ) (ω : Ω) ↦ ((walkExceedTime ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ)))
      atTop 0 :=
    hdiff.congr (fun n ↦ Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply]; rw [← sub_div, sub_sub_sub_cancel_right]) EventuallyEq.rfl
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ id hN hdiff' hM_meas

/-- **Characteristic-function convergence for `barrierJumpCount`**: under the hypotheses of
`ProbabilityTheory.tendstoInDistribution_barrierJumpCount_cauchyDomain`, the characteristic
function of `(barrierJumpCount ξ n - b(n)) / a(n)` converges pointwise to
`exp (i t log |t| - (π / 2) |t|)`. -/
theorem tendsto_charFun_barrierJumpCount_cauchyDomain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x)))
    (hcenter : Tendsto (fun n : ℕ ↦ ((n : ℝ) - cauchyDrift P (ξ 0) c (b (n : ℝ)) +
      Real.eulerMascheroniConstant * c (b (n : ℝ))) / c (b (n : ℝ))) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map
        (fun ω ↦ ((barrierJumpCount ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ))) t)
      atTop (𝓝 (Complex.exp (Complex.I * t * Real.log |t| - (Real.pi / 2 : ℝ) * |t|))) := by
  have h_dist := tendstoInDistribution_barrierJumpCount_cauchyDomain hmeas hindep hid hpos hℓ htail
    hb_pos hc_lim hb_phi ha_equiv hcenter
  simpa [Measure.map_id, charFun_spectrallyNegOneStableMeasure] using h_dist.tendsto_charFun t

end DistributionalLimit

/-! ### 3. Positive, Infinite-Mean, and Counterexample Witnesses on `cauchyTailIIDMeasure` -/

section Witnesses

private lemma cauchyTailIID_map_eval (i : ℕ) :
    cauchyTailIIDMeasure.map (fun ω : ℕ → ℕ ↦ ω i) = cauchyTailPMF.toMeasure := by
  rw [cauchyTailIIDMeasure_def, Measure.infinitePi_map_eval]

private lemma cauchyTailIID_real_ge_nat {n : ℕ} (hn : 1 ≤ n) :
    cauchyTailIIDMeasure.real {ω : ℕ → ℕ | n ≤ ω 0} = 1 / (n : ℝ) := by
  rw [show {ω : ℕ → ℕ | n ≤ ω 0} = (fun ω ↦ ω 0) ⁻¹' Set.Ici n from rfl,
    ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ici, cauchyTailIID_map_eval]
  exact cauchyTailPMF_toMeasure_real_Ici hn

private lemma cauchyTailIID_ae_one_le : ∀ᵐ ω ∂cauchyTailIIDMeasure, 1 ≤ ω 0 := by
  rw [ae_iff, show {ω : ℕ → ℕ | ¬ 1 ≤ ω 0} = (fun ω ↦ ω 0) ⁻¹' {0} by ext ω; simp,
    ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0), cauchyTailIID_map_eval,
    cauchyTailPMF.toMeasure_apply_singleton 0 (measurableSet_singleton 0)]
  exact cauchyTailPMF_apply_zero

private lemma cauchyTailIID_tail_equiv :
    (fun n : ℕ ↦ cauchyTailIIDMeasure.real {ω : ℕ → ℕ | n ≤ ω 0}) ~[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
  Asymptotics.IsEquivalent.refl.congr_left
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦ (cauchyTailIID_real_ge_nat hn).symm)

private lemma cauchyTailIID_scale_tendsto_one :
    Tendsto (fun x : ℝ ↦ x * cauchyTailIIDMeasure.real {ω : ℕ → ℕ | x ≤ (ω 0 : ℝ)})
      atTop (𝓝 1) := by
  have h_ev : ∀ x : ℝ, 1 ≤ x →
      cauchyTailIIDMeasure.real {ω : ℕ → ℕ | x ≤ (ω 0 : ℝ)} = 1 / (⌈x⌉₊ : ℝ) := fun x hx ↦ by
    rw [show {ω : ℕ → ℕ | x ≤ (ω 0 : ℝ)} = (fun ω ↦ ω 0) ⁻¹' Set.Ici ⌈x⌉₊ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, Nat.ceil_le],
      ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ici, cauchyTailIID_map_eval]
    exact cauchyTailPMF_toMeasure_real_Ici
      (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (zero_lt_one.trans_le hx)).ne')
  have h_low : Tendsto (fun x : ℝ ↦ x / (x + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ (1 + x⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).inv₀ (by norm_num)
    exact h0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hx ↦ by field_simp [hx.ne'])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low (tendsto_const_nhds (x := (1 : ℝ)))
    (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_)
  · rw [h_ev x hx, mul_one_div]
    exact div_le_div_of_nonneg_left (zero_le_one.trans hx) (by positivity)
      (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le
  · rw [h_ev x hx, mul_one_div]
    exact (div_le_one ((zero_lt_one.trans_le hx).trans_le (Nat.le_ceil x))).mpr (Nat.le_ceil x)

private lemma cauchyTailIID_iIndepFun :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i) cauchyTailIIDMeasure := by
  rw [cauchyTailIIDMeasure_def]; exact iIndepFun_infinitePi (X := fun _ ω ↦ ω) fun _ ↦ measurable_id

private lemma cauchyTailIID_identDistrib (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℕ ↦ ω i) (fun ω : ℕ → ℕ ↦ ω 0)
      cauchyTailIIDMeasure cauchyTailIIDMeasure :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
    simp_rw [cauchyTailIID_map_eval]⟩

private lemma sum_Icc_one_div_eq_harmonic (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (1 / (j : ℝ)) = (harmonic k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, harmonic_succ]; push_cast; ring

/-- **Infinite expectation of the canonical discrete Cauchy-tail law**: under
`cauchyTailIIDMeasure`, the coordinate step `ω ↦ (ω 0 : ℝ)` is not integrable (`E[ω₀] = ∞`). -/
theorem not_integrable_cauchyTailIID_eval_zero :
    ¬ Integrable (fun ω : ℕ → ℕ ↦ (ω 0 : ℝ)) cauchyTailIIDMeasure := by
  refine not_integrable_natCast_of_tendsto_tailSum_atTop (measurable_pi_apply 0) ?_
  have heq : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, cauchyTailIIDMeasure.real {ω | j ≤ ω 0}) =
      fun n : ℕ ↦ (harmonic n : ℝ) := by
    ext n
    exact (Finset.sum_congr rfl fun _ hj ↦
      cauchyTailIID_real_ge_nat (Finset.mem_Icc.mp hj).1).trans (sum_Icc_one_div_eq_harmonic n)
  rw [heq]
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hγ : Real.eulerMascheroniConstant < (harmonic n : ℝ) - Real.log (n : ℝ) := by
    simpa [Real.eulerMascheroniSeq', Nat.ne_of_gt hn] using
      Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  dsimp only [Function.comp_apply]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

private lemma abs_integral_cauchyTailIID_sub_log_sub_eulerMascheroni {x : ℝ} (hx : 2 ≤ x) :
    |(∫ y in (0 : ℝ)..x, cauchyTailIIDMeasure.real {ω : ℕ → ℕ | y < (ω 0 : ℝ)}) -
        (Real.log x + Real.eulerMascheroniConstant)| ≤ 4 / x := by
  let k : ℕ := ⌊x⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have h_sum : ∑ j ∈ Finset.Icc 1 k, cauchyTailIIDMeasure.real {ω : ℕ → ℕ | j ≤ ω 0} =
      (harmonic k : ℝ) :=
    (Finset.sum_congr rfl fun _ hj ↦ cauchyTailIID_real_ge_nat (Finset.mem_Icc.mp hj).1).trans
      (sum_Icc_one_div_eq_harmonic k)
  have h_tail : cauchyTailIIDMeasure.real {ω : ℕ → ℕ | k < ω 0} = 1 / ((k : ℝ) + 1) := by
    rw [show {ω : ℕ → ℕ | k < ω 0} = {ω : ℕ → ℕ | k + 1 ≤ ω 0} by ext ω; exact Nat.succ_le_iff,
      cauchyTailIID_real_ge_nat (Nat.succ_pos k), Nat.cast_succ]
  have h_int : ∫ y in (0 : ℝ)..x, cauchyTailIIDMeasure.real {ω : ℕ → ℕ | y < (ω 0 : ℝ)} =
      (harmonic k : ℝ) + (x - (k : ℝ)) / ((k : ℝ) + 1) := by
    rw [integral_tailLt_eq_floor_add cauchyTailIIDMeasure (fun ω ↦ ω 0) (by linarith)]
    change (∑ j ∈ Finset.Icc 1 k, cauchyTailIIDMeasure.real {ω : ℕ → ℕ | j ≤ ω 0}) +
      (x - (k : ℝ)) * cauchyTailIIDMeasure.real {ω : ℕ → ℕ | k < ω 0} = _
    rw [h_sum, h_tail, mul_one_div]
  have hγ_lo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k
  dsimp only [Real.eulerMascheroniSeq] at hγ_lo
  have hγ_hi : Real.eulerMascheroniConstant < (harmonic k : ℝ) - Real.log (k : ℝ) := by
    simpa [Real.eulerMascheroniSeq', Nat.ne_of_gt hk1] using
      Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  have hlog_step : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div (by positivity) hk_pos.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp [hk_pos.ne']; ring)
  have hlog_lo : Real.log (k : ℝ) ≤ Real.log x := Real.log_le_log hk_pos hk_le
  have hlog_hi : Real.log x ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log (by linarith) hx_lt.le
  have hfrac_nn : 0 ≤ (x - (k : ℝ)) / ((k : ℝ) + 1) :=
    div_nonneg (sub_nonneg.mpr hk_le) (by positivity)
  have hfrac_le : (x - (k : ℝ)) / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
    (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (one_div_le_one_div_of_le hk_pos (by linarith))
  have h_inv_k : 1 / (k : ℝ) ≤ 2 / x := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [div_le_div_iff₀ hk_pos (by linarith)]; linarith
  have h_two_k : 2 * (1 / (k : ℝ)) ≤ 4 / x := by
    linarith [show (4 / x : ℝ) = 2 * (2 / x) by ring]
  rw [h_int, abs_le]; constructor <;> linarith

private lemma tendsto_x_div_log_atTop : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  have h_inv : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have h_pos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x :=
    (Real.tendsto_log_atTop.eventually_gt_atTop 0).mp
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx hL ↦ div_pos hL hx)
  exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h_inv, h_pos⟩)).congr
    fun _ ↦ inv_div _ _

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
  (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp Real.tendsto_log_atTop).congr
    fun _ ↦ by simp [Real.rpow_one]

private lemma tendsto_cauchyTailIID_good_center :
    let b : ℝ → ℝ := fun x ↦ x / Real.log x + x * Real.log (Real.log x) / (Real.log x) ^ 2
    let c : ℝ → ℝ := fun x ↦ x
    Tendsto (fun x : ℝ ↦ (x - cauchyDrift cauchyTailIIDMeasure (fun ω ↦ ω 0) c (b x) +
      Real.eulerMascheroniConstant * c (b x)) / c (b x)) atTop (𝓝 0) := by
  intro b c
  have hL_top := Real.tendsto_log_atTop; have hL2_top := hL_top.comp hL_top
  have hb_top : Tendsto b atTop atTop := tendsto_atTop_mono' atTop
    (hL_top.eventually_gt_atTop 0 |>.mp ((eventually_gt_atTop (0 : ℝ)).mp
      (hL2_top.eventually_gt_atTop 0 |>.mono fun x hL2 hx hL ↦ by
        dsimp only [Function.comp_apply] at hL2; dsimp only [b]
        linarith [show 0 ≤ x * Real.log (Real.log x) / (Real.log x) ^ 2 by positivity])))
    tendsto_x_div_log_atTop
  have h_sq_div : Tendsto (fun x : ℝ ↦ (Real.log (Real.log x)) ^ 2 / Real.log x) atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero)
      |>.comp hL_top
    have hsq : Tendsto (fun x : ℝ ↦ (Real.log (Real.log x) / (Real.log x) ^ (1 / 2 : ℝ)) ^ 2)
        atTop (𝓝 0) := by simpa using h1.pow 2
    refine hsq.congr' (hL_top.eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_)
    rw [div_pow, ← Real.rpow_natCast (Real.log x ^ (1 / 2 : ℝ)), ← Real.rpow_mul hx.le]; norm_num
  have h_alg : Tendsto (fun x : ℝ ↦ x / b x - Real.log (b x)) atTop (𝓝 0) := by
    have h_log1 : Tendsto (fun t : ℝ ↦ Real.log (1 + t)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.log (1 + t)) (𝓝 0) (𝓝 (Real.log (1 + 0))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp
          ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id)
      simpa using h1
    have h_pos_den : Tendsto (fun x : ℝ ↦
        (Real.log (Real.log x)) ^ 2 / (Real.log x + Real.log (Real.log x))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sq_div
        (hL_top.eventually_gt_atTop 0 |>.mp (hL2_top.eventually_gt_atTop 0 |>.mono fun _ hL2 hL ↦
          div_nonneg (sq_nonneg _) (by dsimp only [Function.comp_apply] at hL2; linarith)))
        (hL_top.eventually_gt_atTop 0 |>.mp (hL2_top.eventually_gt_atTop 0 |>.mono fun _ hL2 hL ↦
          div_le_div_of_nonneg_left (sq_nonneg _) hL
            (by dsimp only [Function.comp_apply] at hL2; linarith)))
    have h_main : Tendsto (fun x : ℝ ↦
        (Real.log (Real.log x)) ^ 2 / (Real.log x + Real.log (Real.log x)) -
          Real.log (1 + Real.log (Real.log x) / Real.log x)) atTop (𝓝 0) := by
      simpa using h_pos_den.sub (h_log1.comp tendsto_log_log_div_log_atTop)
    refine h_main.congr' (eventually_gt_atTop (0 : ℝ) |>.mp (hL_top.eventually_gt_atTop 0 |>.mp
      (hL2_top.eventually_gt_atTop 0 |>.mono fun x hL2 hL hx ↦ ?_)))
    dsimp only [Function.comp_apply] at hL2
    have h1_pos : 0 < 1 + Real.log (Real.log x) / Real.log x := by positivity
    have hsum_ne : Real.log x + Real.log (Real.log x) ≠ 0 := by linarith
    have hb_eq : b x = (x / Real.log x) * (1 + Real.log (Real.log x) / Real.log x) := by
      dsimp only [b]; field_simp [hL.ne']
    dsimp only
    rw [hb_eq, Real.log_mul (div_ne_zero hx.ne' hL.ne') h1_pos.ne', Real.log_div hx.ne' hL.ne']
    field_simp [hx.ne', hL.ne', h1_pos.ne', hsum_ne]; ring
  have h4inv : Tendsto (fun x : ℝ ↦ 4 * (b x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hb_top).const_mul 4
  have h_err : Tendsto (fun x : ℝ ↦ Real.log (b x) - (∫ y in (0 : ℝ)..(b x),
      cauchyTailIIDMeasure.real {ω : ℕ → ℕ | y < (ω 0 : ℝ)}) +
      Real.eulerMascheroniConstant) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h4inv (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hb_top.eventually_ge_atTop 2 |>.mono fun x hbx ↦ by
        rw [Real.norm_eq_abs, show Real.log (b x) - (∫ y in (0 : ℝ)..(b x),
            cauchyTailIIDMeasure.real {ω : ℕ → ℕ | y < (ω 0 : ℝ)}) +
            Real.eulerMascheroniConstant =
          -((∫ y in (0 : ℝ)..(b x), cauchyTailIIDMeasure.real {ω : ℕ → ℕ | y < (ω 0 : ℝ)}) -
            (Real.log (b x) + Real.eulerMascheroniConstant)) by ring, abs_neg]
        exact (abs_integral_cauchyTailIID_sub_log_sub_eulerMascheroni hbx).trans_eq
          (div_eq_mul_inv _ _)))
  simpa using (h_alg.add h_err).congr' (hb_top.eventually_gt_atTop 0 |>.mono fun x hbx ↦ by
    dsimp only [c]; field_simp [hbx.ne']; ring)

/-- **Concrete positive witness for Iksanov–Möhle (2008) Theorem 1.4**: under
`cauchyTailIIDMeasure`, with `b(x) = x / log x + x log log x / (log x)^2` and
`a(x) = x / (log x)^2`, both `(barrierJumpCount ξ n - b(n)) / a(n)` and the rearranged form
`((log n)^2 / n) * barrierJumpCount ξ n - log n - log log n` converge in distribution to
`spectrallyNegOneStableMeasure`. -/
theorem tendstoInDistribution_cauchyTailIID_barrierJumpCount :
    let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
    let b : ℝ → ℝ := fun x ↦ x / Real.log x + x * Real.log (Real.log x) / (Real.log x) ^ 2
    let a : ℝ → ℝ := fun x ↦ x / (Real.log x) ^ 2
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℕ) ↦ ((barrierJumpCount ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ))
      atTop id (fun _ ↦ cauchyTailIIDMeasure) spectrallyNegOneStableMeasure ∧
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℕ) ↦
        ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (barrierJumpCount ξ n ω : ℝ) -
          Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)))
      atTop id (fun _ ↦ cauchyTailIIDMeasure) spectrallyNegOneStableMeasure := by
  intro ξ b a; let c : ℝ → ℝ := fun x ↦ x
  have hL_top := Real.tendsto_log_atTop; have hL2_top := hL_top.comp hL_top
  have hb_pos : ∀ᶠ x : ℝ in atTop, 0 < b x := eventually_gt_atTop (0 : ℝ) |>.mp
    (hL_top.eventually_gt_atTop 0 |>.mp (hL2_top.eventually_gt_atTop 0 |>.mono
      fun _ hL2 hL hx ↦ by dsimp only [Function.comp_apply] at hL2; dsimp only [b]; positivity))
  have hcenter_real := tendsto_cauchyTailIID_good_center
  have hb_div_x : Tendsto (fun x : ℝ ↦ b x / x) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    have h_sq : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / (Real.log x) ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, sq] using (tendsto_log_log_div_log_atTop.mul h_inv).congr'
        (hL_top.eventually_gt_atTop 0 |>.mono fun x hL ↦ by field_simp [hL.ne'])
    simpa using (h_inv.add h_sq).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by dsimp only [b]; field_simp [hx.ne'])
  have hb_phi : (fun x : ℝ ↦ cauchyDrift cauchyTailIIDMeasure (ξ 0) c (b x)) ~[atTop] id := by
    change (fun x : ℝ ↦ cauchyDrift cauchyTailIIDMeasure (ξ 0) c (b x)) ~[atTop] (fun x : ℝ ↦ x)
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')]
    have hlim : Tendsto (fun x : ℝ ↦ 1 + b x / x * (Real.eulerMascheroniConstant -
        (x - cauchyDrift cauchyTailIIDMeasure (fun ω ↦ ω 0) c (b x) +
          Real.eulerMascheroniConstant * c (b x)) / c (b x))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hb_div_x.mul ((tendsto_const_nhds (x := Real.eulerMascheroniConstant)).sub hcenter_real))
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mp (hb_pos.mono fun x hbx hx ↦ by
      dsimp only [Pi.div_apply, c, ξ]; field_simp [hx.ne', hbx.ne']; ring))
  have ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mp
      (hb_pos.mono fun _ hbx hx ↦ mul_ne_zero (mul_ne_zero (inv_ne_zero hx.ne') hbx.ne') hbx.ne'))]
    have h1 : Tendsto (fun x : ℝ ↦ ((1 + Real.log (Real.log x) / Real.log x) ^ 2)⁻¹)
        atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_log_log_div_log_atTop).pow 2).inv₀ (by norm_num)
    refine h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mp (hL_top.eventually_gt_atTop 0 |>.mp
      (hL2_top.eventually_gt_atTop 0 |>.mono fun x hL2 hL hx ↦ ?_)))
    dsimp only [Function.comp_apply] at hL2
    have hb_eq : b x = (x / Real.log x) * (1 + Real.log (Real.log x) / Real.log x) := by
      dsimp only [b]; field_simp [hL.ne']
    dsimp only [Pi.div_apply, a, c]; rw [hb_eq]
    field_simp [hx.ne', hL.ne', (by positivity : 0 < 1 + Real.log (Real.log x) / Real.log x)]
  have h_dist := tendstoInDistribution_barrierJumpCount_cauchyDomain
    (P := cauchyTailIIDMeasure) (ξ := ξ) (ℓ := fun _ ↦ 1) (a := a) (b := b) (c := c)
    measurable_pi_apply cauchyTailIID_iIndepFun cauchyTailIID_identDistrib
    cauchyTailIID_ae_one_le (Asymptotics.isSlowlyVarying_const zero_lt_one)
    cauchyTailIID_tail_equiv hb_pos cauchyTailIID_scale_tendsto_one hb_phi ha_equiv
    (hcenter_real.comp tendsto_natCast_atTop_atTop)
  refine ⟨h_dist, tendstoInDistribution_of_tendstoInMeasure_sub _ id h_dist ?_ fun n ↦
    ((((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_barrierJumpCount measurable_pi_apply n)).const_mul _).sub_const _
        |>.sub_const _).aemeasurable⟩
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    (hL_top.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0] with n hn hLn
  dsimp only [Function.comp_apply] at hLn
  have h_empty : {x : ℕ → ℕ | ε ≤ ‖(((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
      (barrierJumpCount ξ n x : ℝ) - Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) -
      ((barrierJumpCount ξ n x : ℝ) - b (n : ℝ)) / a (n : ℝ) - 0‖} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h_eq : ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (barrierJumpCount ξ n ω : ℝ) -
        Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) =
        ((barrierJumpCount ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ) := by
      dsimp only [a, b]; field_simp [(Nat.cast_pos.mpr hn).ne', hLn.ne']; ring
    rw [h_eq, sub_self, sub_zero, norm_zero]; exact hε
  change (0 : ℝ) = cauchyTailIIDMeasure.real _
  dsimp only [Pi.sub_apply, Pi.zero_apply]; rw [h_empty, measureReal_empty]

/-- **First-order counterexample witness on `cauchyTailIIDMeasure`**: omitting the second-order
`x log log x / (log x)^2` centering correction (`b_bad(x) = x / log x`) preserves all first-order
asymptotics (`x P(ξ₀ ≥ c(x)) → 1`, `φ(b_bad(x)) ~ x`, `b_bad(φ(x)) ~ x`,
`a(x) ~ x⁻¹ b_bad(x) c(b_bad(x))`), yet `(barrierJumpCount ξ n - b_bad(n)) / a(n)` diverges to
`+∞` in probability and fails to converge in distribution to any probability law on `ℝ`. -/
theorem not_tendstoInDistribution_cauchyTailIID_barrierJumpCount_unshifted :
    let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
    let b_bad : ℝ → ℝ := fun x ↦ x / Real.log x
    let a : ℝ → ℝ := fun x ↦ x / (Real.log x) ^ 2
    let c : ℝ → ℝ := fun x ↦ x
    let φ : ℝ → ℝ := cauchyDrift cauchyTailIIDMeasure (ξ 0) c
    Tendsto (fun x : ℝ ↦ x * cauchyTailIIDMeasure.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1) ∧
    ((fun x : ℝ ↦ φ (b_bad x)) ~[atTop] id) ∧
    ((fun x : ℝ ↦ b_bad (φ x)) ~[atTop] id) ∧
    (a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b_bad x * c (b_bad x))) ∧
    (∀ K : ℝ, Tendsto (fun n : ℕ ↦ cauchyTailIIDMeasure.real
      {ω | ((barrierJumpCount ξ n ω : ℝ) - b_bad (n : ℝ)) / a (n : ℝ) ≤ K}) atTop (𝓝 0)) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      (Z : Ω' → ℝ), ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℕ) ↦
          ((barrierJumpCount ξ n ω : ℝ) - b_bad (n : ℝ)) / a (n : ℝ))
        atTop Z (fun _ ↦ cauchyTailIIDMeasure) P') := by
  intro ξ b_bad a c φ
  let m_star : ℝ → ℝ := fun u ↦
    ∫ y in (0 : ℝ)..u, cauchyTailIIDMeasure.real {ω : ℕ → ℕ | y < (ω 0 : ℝ)}
  let b_good : ℝ → ℝ := fun x ↦ x / Real.log x + x * Real.log (Real.log x) / (Real.log x) ^ 2
  have hL_top := Real.tendsto_log_atTop
  have hm_div_log : Tendsto (fun u : ℝ ↦ m_star u / Real.log u) atTop (𝓝 1) := by
    have h4inv : Tendsto (fun u : ℝ ↦ (4 * u⁻¹ + Real.eulerMascheroniConstant) / Real.log u)
        atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.const_mul 4).add
        tendsto_const_nhds).div_atTop hL_top
    have h_err : Tendsto (fun u : ℝ ↦ m_star u / Real.log u - 1) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h4inv (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_ge_atTop (Real.exp 1) |>.mono fun u hu ↦ by
          have hu2 : 2 ≤ u := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          have hLu : 0 < Real.log u := zero_lt_one.trans_le ((Real.le_log_iff_exp_le
            (by linarith)).mpr hu)
          rw [Real.norm_eq_abs, show m_star u / Real.log u - 1 =
            ((m_star u - (Real.log u + Real.eulerMascheroniConstant)) +
              Real.eulerMascheroniConstant) / Real.log u by field_simp [hLu.ne']; ring,
            abs_div, abs_of_pos hLu]
          refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
            ((abs_integral_cauchyTailIID_sub_log_sub_eulerMascheroni hu2).trans_eq
              (div_eq_mul_inv _ _))
            (by rw [abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant])]))) hLu.le))
    simpa using h_err.add_const 1
  have h_log_b_bad : Tendsto (fun x : ℝ ↦ Real.log (b_bad x) / Real.log x) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_log_div_log_atTop).congr'
      ((eventually_gt_atTop (0 : ℝ)).mp (hL_top.eventually_gt_atTop 0 |>.mono fun x hLx hx ↦ by
        dsimp only [b_bad]; rw [Real.log_div hx.ne' hLx.ne', sub_div, div_self hLx.ne']))
  have h_φ_bad : (fun x : ℝ ↦ φ (b_bad x)) ~[atTop] id := by
    change (fun x : ℝ ↦ φ (b_bad x)) ~[atTop] (fun x : ℝ ↦ x)
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')]
    have hprod : Tendsto (fun x : ℝ ↦ (m_star (b_bad x) / Real.log (b_bad x)) *
        (Real.log (b_bad x) / Real.log x)) atTop (𝓝 1) := by
      simpa using (hm_div_log.comp tendsto_x_div_log_atTop).mul h_log_b_bad
    refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mp (hL_top.eventually_gt_atTop 0 |>.mp
      ((hL_top.comp tendsto_x_div_log_atTop).eventually_gt_atTop 0 |>.mono fun x hLbx hLx hx ↦ by
        dsimp only [Function.comp_apply, b_bad] at hLbx
        dsimp only [Pi.div_apply, φ, c, b_bad, m_star, ξ]
        rw [cauchyDrift_apply]; field_simp [hx.ne', hLx.ne', hLbx.ne'])))
  have h_φ_top : Tendsto φ atTop atTop := by
    have h_eq : φ ~[atTop] (fun x : ℝ ↦ x * Real.log x) := by
      rw [Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mp
        (hL_top.eventually_gt_atTop 0 |>.mono fun _ hL hx ↦ mul_ne_zero hx.ne' hL.ne'))]
      exact hm_div_log.congr' ((eventually_gt_atTop (0 : ℝ)).mp
        (hL_top.eventually_gt_atTop 0 |>.mono fun x hL hx ↦ by
          dsimp only [Pi.div_apply, φ, c, m_star, ξ]; rw [cauchyDrift_apply]
          field_simp [hx.ne', hL.ne']))
    exact (Asymptotics.IsEquivalent.tendsto_atTop h_eq.symm) (tendsto_id.atTop_mul_atTop₀ hL_top)
  have h_log_φ : Tendsto (fun x : ℝ ↦ Real.log (φ x) / Real.log x) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log (m_star x / Real.log x)) atTop (𝓝 0) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hm_div_log).trans (by rw [Real.log_one])
    have h_sum : Tendsto (fun x : ℝ ↦ 1 + (Real.log (m_star x / Real.log x) / Real.log x +
        Real.log (Real.log x) / Real.log x)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((h0.div_atTop hL_top).add tendsto_log_log_div_log_atTop)
    refine h_sum.congr' (eventually_gt_atTop (0 : ℝ) |>.mp (hL_top.eventually_gt_atTop 0 |>.mp
      (hm_div_log.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)) |>.mono
        fun x hm_half hL hx ↦ ?_)))
    have hm_pos : 0 < m_star x := (div_pos_iff_of_pos_right hL).mp (by linarith)
    have hφ_eq : φ x = x * (m_star x / Real.log x) * Real.log x := by
      dsimp only [φ, c, m_star, ξ]; rw [cauchyDrift_apply]; field_simp [hL.ne']
    dsimp only
    rw [hφ_eq, Real.log_mul (mul_ne_zero hx.ne' (div_ne_zero hm_pos.ne' hL.ne')) hL.ne',
      Real.log_mul hx.ne' (div_ne_zero hm_pos.ne' hL.ne')]
    field_simp [hL.ne']; ring
  have h_bad_φ : (fun x : ℝ ↦ b_bad (φ x)) ~[atTop] id := by
    change (fun x : ℝ ↦ b_bad (φ x)) ~[atTop] (fun x : ℝ ↦ x)
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')]
    have hq := hm_div_log.div h_log_φ one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mp (hL_top.eventually_gt_atTop 0 |>.mp
      ((hL_top.comp h_φ_top).eventually_gt_atTop 0 |>.mono fun x hLφ hLx hx ↦ by
        dsimp only [Function.comp_apply] at hLφ
        dsimp only [Pi.div_apply, b_bad, φ, c, m_star, ξ]
        rw [cauchyDrift_apply]; field_simp [hx.ne', hLx.ne', hLφ.ne'])))
  have ha_bad : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b_bad x * c (b_bad x)) :=
    Asymptotics.IsEquivalent.refl.congr_right ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only [a, b_bad, c]; field_simp [hx.ne'])
  have h_div_zero : ∀ K : ℝ, Tendsto (fun n : ℕ ↦ cauchyTailIIDMeasure.real
      {ω | ((barrierJumpCount ξ n ω : ℝ) - b_bad (n : ℝ)) / a (n : ℝ) ≤ K}) atTop (𝓝 0) := by
    intro K; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨C, hC⟩ := ((tendsto_cdf_atBot spectrallyNegOneStableMeasure).eventually
      (gt_mem_nhds (half_pos hε))).exists
    have h_cdf_lim : Tendsto (fun n : ℕ ↦ cdf (cauchyTailIIDMeasure.map (fun ω ↦
        ((barrierJumpCount ξ n ω : ℝ) - b_good (n : ℝ)) / a (n : ℝ))) C)
        atTop (𝓝 (cdf spectrallyNegOneStableMeasure C)) := by
      have h1 := tendstoInDistribution_cauchyTailIID_barrierJumpCount.1.tendsto_cdf_of_continuousAt
        (by simpa [Measure.map_id] using
          continuous_cdf_spectrallyNegOneStableMeasure.continuousAt (x := C))
      simpa [Measure.map_id] using h1
    filter_upwards [eventually_gt_atTop 0,
      (hL_top.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0,
      ((hL_top.comp hL_top).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (K - C),
      h_cdf_lim.eventually (gt_mem_nhds (lt_trans hC (half_lt_self hε)))]
      with n hn hLn hK_le h_cdf_lt
    dsimp only [Function.comp_apply] at hLn hK_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine lt_of_le_of_lt ?_ h_cdf_lt
    rw [Measure.cdf_map cauchyTailIIDMeasure _ (measurable_natCast_affine
      (measurable_barrierJumpCount measurable_pi_apply n) _ _).aemeasurable C]
    refine measureReal_mono fun ω hω ↦ ?_
    change ((barrierJumpCount ξ n ω : ℝ) - b_bad (n : ℝ)) / a (n : ℝ) ≤ K at hω
    change ((barrierJumpCount ξ n ω : ℝ) - b_good (n : ℝ)) / a (n : ℝ) ≤ C
    have heq : ((barrierJumpCount ξ n ω : ℝ) - b_bad (n : ℝ)) / a (n : ℝ) =
        ((barrierJumpCount ξ n ω : ℝ) - b_good (n : ℝ)) / a (n : ℝ) +
          Real.log (Real.log (n : ℝ)) := by
      dsimp only [b_bad, b_good, a]; field_simp [(Nat.cast_pos.mpr hn).ne', hLn.ne']; ring
    linarith
  refine ⟨cauchyTailIID_scale_tendsto_one, h_φ_bad, h_bad_φ, ha_bad, h_div_zero, ?_⟩
  intro Ω' _ P' _ Z hconv
  obtain ⟨K₀, hK₀⟩ := ((tendsto_cdf_atTop (P'.map Z)).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  obtain ⟨K, hK_cont, hK_gt⟩ :=
    (((cdf (P'.map Z)).mono.countable_not_continuousAt).dense_compl ℝ).exists_mem_open
      isOpen_Ioi ⟨K₀ + 1, lt_add_one K₀⟩
  have hK_cdf : (1 / 2 : ℝ) < cdf (P'.map Z) K :=
    lt_of_lt_of_le hK₀ ((monotone_cdf (P'.map Z)) hK_gt.le)
  have h_eq_lim : Tendsto (fun n : ℕ ↦ cauchyTailIIDMeasure.real
      {ω | ((barrierJumpCount ξ n ω : ℝ) - b_bad (n : ℝ)) / a (n : ℝ) ≤ K})
      atTop (𝓝 (cdf (P'.map Z) K)) :=
    (hconv.tendsto_cdf_of_continuousAt (not_not.mp hK_cont)).congr' (Eventually.of_forall fun n ↦ by
      rw [Measure.cdf_map cauchyTailIIDMeasure _ (measurable_natCast_affine
        (measurable_barrierJumpCount measurable_pi_apply n) _ _).aemeasurable K]; rfl)
  linarith [tendsto_nhds_unique h_eq_lim (h_div_zero K)]

end Witnesses

end ProbabilityTheory
