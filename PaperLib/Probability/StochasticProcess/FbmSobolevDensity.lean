module

public import PaperLib.Probability.StochasticProcess.FbmSobolevApproximation

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Fractional Brownian Sobolev Space: Density of the Indicator Span

This module establishes the Bardina–Jolis indicator-span density theorem for the fractional
Brownian fractional Sobolev Hilbert space `FbmSobolevSpace H hH0 hH1` (`0 < H < 1 / 2`) built on
`PaperLib.Probability.StochasticProcess.FbmSobolevSpace` and
`PaperLib.Probability.StochasticProcess.FbmSobolevApproximation`.

The proof proceeds in three steps:
1. Affine shrinking `x ↦ (x - δ) / (1 - 2 δ)` produces compactly supported approximants inside
   `[δ, 1 - δ]` converging in `FbmSobolevSpace H hH0 hH1`.
2. Boxcar averaging mollification maps compactly supported elements into `1 / 2`-Hölder functions
   (with `1 / 2 > 1 / 2 - H`) converging in `FbmSobolevSpace H hH0 hH1`.
3. Dyadic cell-average approximation (`tendsto_dyadicCellAvg`) yields elements of the linear span
   of interval indicators `1_{[0, t]}` (`t ∈ [0, 1]`) arbitrarily close to any given element.

## Main declarations

* `ProbabilityTheory.FbmSobolevSpace.exists_mem_indicatorSpan_norm_sub_lt`
* `ProbabilityTheory.FbmSobolevSpace.dense_indicatorSpan`

## References

* Horatio Boedihardjo, Xi Geng, *On the lack of Gaussian tail for rough line integrals along
  fractional Brownian paths*, arXiv:2206.12161 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

namespace FbmSobolevSpace

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### Private measure-theoretic helpers -/

section PrivateHelpers

private lemma preimage_sub_left_Icc (c a b : ℝ) :
    (fun y : ℝ ↦ c - y) ⁻¹' Icc a b = Icc (c - b) (c - a) :=
  Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private theorem ae_prod_fst {p : ℝ → Prop} (hp : ∀ᵐ x : ℝ ∂volume, p x) :
    ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p q.1 := by
  rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae hp

private theorem ae_prod_snd {p : ℝ → Prop} (hp : ∀ᵐ y : ℝ ∂volume, p y) :
    ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p q.2 := by
  rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae hp

private theorem measurePreserving_sub_left_real (x : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ x - y) (volume : Measure ℝ) volume := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) x).comp (Measure.measurePreserving_neg volume)

private lemma sq_le_sq_of_abs_le {x y : ℝ} (hy : 0 ≤ y) (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs x, sq, sq]; exact mul_le_mul h h (abs_nonneg x) hy

private lemma ofReal_const_div {c t : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (c / t) = ENNReal.ofReal c * ENNReal.ofReal (1 / t) := by
  rw [← ENNReal.ofReal_mul hc, mul_one_div]

private lemma rpow_sub_one_mul {a H : ℝ} (ha : 0 < a) : a ^ (H - 1) * a = a ^ H := by
  conv_lhs => rhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_add ha, sub_add_cancel]

private lemma div_rpow_one_sub_sq {a d H : ℝ} (hd : 0 ≤ d) :
    (a / d ^ (1 - H)) ^ 2 = a ^ 2 / d ^ (2 - 2 * H) := by
  rw [div_pow, ← Real.rpow_natCast (d ^ (1 - H)), ← Real.rpow_mul hd, Nat.cast_ofNat,
    show (1 - H) * 2 = 2 - 2 * H by ring]

private def gagliardoDiffQuot {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) (p : ℝ × ℝ) : ℝ :=
  (u.toLp p.1 - u.toLp p.2) / |p.1 - p.2| ^ (1 - H)

private lemma measurable_gagliardoDiffQuot {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) : Measurable (gagliardoDiffQuot u) :=
  (((Lp.stronglyMeasurable u.toLp).measurable.comp measurable_fst).sub
    ((Lp.stronglyMeasurable u.toLp).measurable.comp measurable_snd)).div (by fun_prop)

private theorem lintegral_gagliardo_congr_ae {H : ℝ} {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[volume] f₂) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f₁ p.1 - f₁ p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f₂ p.1 - f₂ p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) :=
  lintegral_congr_ae <| by filter_upwards [ae_prod_fst h, ae_prod_snd h] with p h1 h2; rw [h1, h2]

private theorem ofReal_norm_sq_eq {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) {f : ℝ → ℝ} (hf : (u.toLp : ℝ → ℝ) =ᵐ[volume] f) :
    ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal (H * (1 - 2 * H) / 2) *
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) := by
  rw [norm_sq_eq_double_integral, ENNReal.ofReal_mul (by nlinarith),
    ofReal_integral_eq_lintegral_ofReal (integrable_gagliardo_kernel u)
      (.of_forall fun _ ↦ by positivity), lintegral_gagliardo_congr_ae hf]

private theorem gagliardoKernel_memLp {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) :
    MemLp (gagliardoDiffQuot u) 2 (volume : Measure (ℝ × ℝ)) := by
  rw [memLp_two_iff_integrable_sq (measurable_gagliardoDiffQuot u).aestronglyMeasurable]
  simpa only [gagliardoDiffQuot, div_rpow_one_sub_sq (abs_nonneg _)] using
    integrable_gagliardo_kernel u

private theorem lintegral_ofReal_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast ((∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹), ← ENNReal.rpow_mul,
    Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end PrivateHelpers

/-! ### Density of the indicator span (Bardina–Jolis theorem) -/

section IndicatorSpanDensity

private theorem measurePreserving_affine_shrink {δ : ℝ} (hδ : 1 - 2 * δ ≠ 0) :
    MeasurePreserving (fun x : ℝ ↦ (x - δ) / (1 - 2 * δ)) (volume : Measure ℝ)
      (ENNReal.ofReal |1 - 2 * δ| • volume) := by
  have hmp : MeasurePreserving (fun y : ℝ ↦ (1 - 2 * δ)⁻¹ * y) (volume : Measure ℝ)
      (ENNReal.ofReal |1 - 2 * δ| • volume) :=
    ⟨measurable_const_mul _, by rw [Real.map_volume_mul_left (inv_ne_zero hδ), inv_inv]⟩
  simpa [Function.comp_def, div_eq_inv_mul] using hmp.comp (measurePreserving_sub_right volume δ)

private theorem measurePreserving_affine_shrink_prod {δ : ℝ} (hδ : 1 - 2 * δ ≠ 0) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ ((p.1 - δ) / (1 - 2 * δ), (p.2 - δ) / (1 - 2 * δ)))
      (volume : Measure (ℝ × ℝ)) (ENNReal.ofReal ((1 - 2 * δ) ^ 2) • volume) := by
  rw [Measure.volume_eq_prod]
  have hmp := (measurePreserving_affine_shrink hδ).prod (measurePreserving_affine_shrink hδ)
  rwa [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs] at hmp

private theorem shrink_memLp_and_gagliardo_lt_top {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) {δ : ℝ} (hδ0 : 0 < δ) :
    let lam := 1 - 2 * δ
    let g : ℝ → ℝ := fun x ↦ u.toLp ((x - δ) / lam)
    0 < lam → (∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc δ (1 - δ) → g x = 0) ∧
      MemLp (Set.indicator (Set.Icc (0 : ℝ) 1) g) 2 (volume : Measure ℝ) ∧
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        ((Set.indicator (Set.Icc (0 : ℝ) 1) g p.1 -
          Set.indicator (Set.Icc (0 : ℝ) 1) g p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) ≠ ⊤ := by
  intro lam g hlam_pos
  have hmp1 := measurePreserving_affine_shrink hlam_pos.ne'
  have hmp2 := measurePreserving_affine_shrink_prod hlam_pos.ne'
  have hae0 : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (0 : ℝ) 1 → u.toLp x = 0 := by
    simpa only [← toLp_def] using u.ae_zero_compl
  have hsupp : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc δ (1 - δ) → g x = 0 := by
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ (x - δ) / lam) volume volume :=
      ⟨hmp1.measurable.aemeasurable, fun s hs ↦ by rw [hmp1.map_eq, smul_apply, hs, smul_zero]⟩
    filter_upwards [hqmp.ae hae0] with x hx hnot
    exact hx fun hcc ↦ hnot ⟨by linarith [(le_div_iff₀ hlam_pos).mp hcc.1],
      by linarith [(div_le_one hlam_pos).mp hcc.2]⟩
  have hae_ind : Set.indicator (Set.Icc (0 : ℝ) 1) g =ᵐ[volume] g :=
    hsupp.mono fun x hx ↦ by
      by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1
      · exact Set.indicator_of_mem hmem g
      · rw [Set.indicator_of_notMem hmem]
        exact (hx fun hcc ↦ hmem ⟨by linarith [hcc.1, hδ0], by linarith [hcc.2, hδ0]⟩).symm
  have hmem_g : MemLp g 2 (volume : Measure ℝ) :=
    ((Lp.memLp u.toLp).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp1
  let G : ℝ × ℝ → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal ((u.toLp q.1 - u.toLp q.2) ^ 2 / |q.1 - q.2| ^ (2 - 2 * H))
  have hG_meas : Measurable G :=
    ((((Lp.stronglyMeasurable u.toLp).measurable.comp measurable_fst).sub
      ((Lp.stronglyMeasurable u.toLp).measurable.comp measurable_snd)).pow_const 2 |>.div
      (by fun_prop)).ennreal_ofReal
  have hpt_eq : ∀ p : ℝ × ℝ, ENNReal.ofReal ((g p.1 - g p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) =
      ENNReal.ofReal (lam ^ (2 * H - 2)) * G ((p.1 - δ) / lam, (p.2 - δ) / lam) := fun p ↦ by
    dsimp only [g, G]
    have hdiff : p.1 - p.2 = lam * ((p.1 - δ) / lam - (p.2 - δ) / lam) := by
      field_simp [hlam_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos hlam_pos, Real.mul_rpow hlam_pos.le (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; have hlne : lam ^ (2 - 2 * H) ≠ 0 := (Real.rpow_pos_of_pos hlam_pos _).ne'
    rw [show 2 * H - 2 = -(2 - 2 * H) by ring, Real.rpow_neg hlam_pos.le]; field_simp [hlne]
  have hG_lt : ∫⁻ q : ℝ × ℝ, G q < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gagliardo_kernel u)
      (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hsupp, hmem_g.ae_eq hae_ind.symm, ?_⟩
  rw [lintegral_gagliardo_congr_ae hae_ind]; simp_rw [hpt_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmp2.lintegral_comp hG_meas,
    lintegral_smul_measure]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_lt)).ne

private theorem exists_shrink_param_prod {H : ℝ} (hH0 : 0 < H) {F : ℝ × ℝ → ℝ}
    (hF_meas : Measurable F) (hF_memLp : MemLp F 2 (volume : Measure (ℝ × ℝ)))
    {η : ℝ} (hη_pos : 0 < η) :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 4),
      eLpNorm (fun p : ℝ × ℝ ↦ (1 - 2 * δ) ^ (H - 1) *
        F ((p.1 - δ) / (1 - 2 * δ), (p.2 - δ) / (1 - 2 * δ)) - F p) 2 volume ≤
        ENNReal.ofReal (4 * η) := by
  obtain ⟨Ψ, hΨ_supp, hΨ_err, hΨ_cont, hΨ_mem⟩ := hF_memLp.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨R, _, hR_zero⟩ := hΨ_supp.exists_pos_le_norm
  obtain ⟨CΨ, hCΨ⟩ := hΨ_cont.bounded_above_of_compact_support hΨ_supp
  let M : ℝ := max CΨ 0
  let Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun δ p ↦ ((p.1 - δ) / (1 - 2 * δ), (p.2 - δ) / (1 - 2 * δ))
  have hΦc : ∀ δ : ℝ, Continuous (Φ δ) := fun δ ↦
    ((continuous_fst.sub continuous_const).div_const _).prodMk
      ((continuous_snd.sub continuous_const).div_const _)
  let bound : ℝ × ℝ → ℝ :=
    (Metric.closedBall (0 : ℝ × ℝ) (R + 1)).indicator (fun _ ↦ (2 * M) ^ 2)
  have hbound_int : Integrable bound (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall (0 : ℝ × ℝ) (R + 1)).measure_lt_top.ne)
  have hpt_bd : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ p : ℝ × ℝ, (Ψ (Φ δ p) - Ψ p) ^ 2 ≤ bound p := by
    intro δ ⟨hδ0, hδ1⟩ p
    have hlam_pos : 0 < 1 - 2 * δ := by linarith
    have hlam_le : 1 - 2 * δ ≤ 1 := by linarith
    dsimp only [bound]
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 1)
    · rw [Set.indicator_of_mem hp]
      have hbd : ∀ q : ℝ × ℝ, |Ψ q| ≤ M := fun q ↦
        (Real.norm_eq_abs (Ψ q) ▸ hCΨ q).trans (le_max_left _ _)
      exact sq_le_sq_of_abs_le (by positivity)
        ((abs_sub _ _).trans (by linarith [hbd (Φ δ p), hbd p]))
    · rw [Set.indicator_of_notMem hp]
      have hp_gt : R + 1 < ‖p‖ := not_le.mp fun hle ↦ hp (mem_closedBall_zero_iff.mpr hle)
      have hc : ∀ x : ℝ, R + 1 ≤ |x| → R ≤ |(x - δ) / (1 - 2 * δ)| := fun x hx ↦ by
        have h1 : |x| ≤ |(x - δ) / (1 - 2 * δ)| + |δ| := by
          calc |x| = |(1 - 2 * δ) * ((x - δ) / (1 - 2 * δ)) + δ| := by
                congr 1; field_simp [hlam_pos.ne']; ring
            _ ≤ |(1 - 2 * δ) * ((x - δ) / (1 - 2 * δ))| + |δ| := abs_add_le _ _
            _ ≤ |(x - δ) / (1 - 2 * δ)| + |δ| := by
                rw [abs_mul, abs_of_pos hlam_pos]
                gcongr
                exact mul_le_of_le_one_left (abs_nonneg _) hlam_le
        linarith [abs_le.mpr (show (-1 : ℝ) ≤ δ ∧ δ ≤ 1 by constructor <;> linarith)]
      have hΦ_ge : R ≤ ‖Φ δ p‖ := by
        rw [Prod.norm_def] at hp_gt ⊢
        exact (lt_max_iff.mp hp_gt).elim (fun h ↦ (hc p.1 h.le).trans (le_max_left _ _))
          (fun h ↦ (hc p.2 h.le).trans (le_max_right _ _))
      rw [hR_zero (Φ δ p) hΦ_ge, hR_zero p (by linarith), sub_self, zero_pow two_ne_zero]
  have hIoo : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) (1 / 4) :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds)
  have htend_int : Tendsto (fun δ : ℝ ↦ ∫ p : ℝ × ℝ, (Ψ (Φ δ p) - Ψ p) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    suffices h : Tendsto (fun δ : ℝ ↦ ∫ p : ℝ × ℝ, (Ψ (Φ δ p) - Ψ p) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ))) by simpa using h
    refine tendsto_integral_filter_of_dominated_convergence bound
      (hIoo.mono fun δ _ ↦
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (Ψ (Φ δ p) - Ψ p) ^ 2).aestronglyMeasurable)
      (hIoo.mono fun δ hδ ↦ .of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_bd δ hδ p)
      hbound_int (.of_forall fun p ↦ ?_)
    have hca : ContinuousAt (fun δ : ℝ ↦ Φ δ p) 0 := by fun_prop (disch := norm_num)
    have hΦ0 : Φ 0 p = p := by simp [Φ]
    have hΦ : Tendsto (fun δ : ℝ ↦ Φ δ p) (𝓝[>] 0) (𝓝 p) := by
      simpa only [hΦ0] using hca.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun δ : ℝ ↦ (Ψ (Φ δ p) - Ψ p) ^ 2) (𝓝[>] 0) (𝓝 ((Ψ p - Ψ p) ^ 2)) :=
      ((hΨ_cont.continuousAt (x := p)).tendsto.comp hΦ).sub tendsto_const_nhds |>.pow 2
    simpa [Φ] using hlim
  let MΨ : ℝ := (eLpNorm Ψ 2 (volume : Measure (ℝ × ℝ))).toReal + 1
  have hMΨ_pos : 0 < MΨ := by positivity
  have hlim_scale : Tendsto (fun δ : ℝ ↦ |(1 - 2 * δ) ^ H - (1 - 2 * δ)|) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun δ : ℝ ↦ |(1 - 2 * δ) ^ H - (1 - 2 * δ)|) 0 :=
      (ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by norm_num))).sub
        (by fun_prop) |>.abs
    simpa only [mul_zero, sub_zero, Real.one_rpow, sub_self, abs_zero] using
      h1.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, ⟨hδ_gt, hδ_lt⟩, hδ_scale, hδ_int⟩ :=
    (hIoo.and ((hlim_scale.eventually (gt_mem_nhds (div_pos hη_pos hMΨ_pos))).and
      (htend_int.eventually (gt_mem_nhds (sq_pos_of_pos hη_pos))))).exists
  let lam := 1 - 2 * δ
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hlam_lt1 : lam < 1 := by dsimp [lam]; linarith
  have hconst_Φ : ∀ (c : ℝ) {G : ℝ × ℝ → ℝ}, AEStronglyMeasurable G volume →
      eLpNorm (fun p ↦ c * G (Φ δ p)) 2 volume =
        ENNReal.ofReal (|c| * lam) * eLpNorm G 2 volume := fun c {G} hG ↦ by
    have hc := eLpNorm_comp_measurePreserving (p := 2) (hG.smul_measure _)
      (measurePreserving_affine_shrink_prod hlam_pos.ne')
    change eLpNorm (fun p ↦ G (Φ δ p)) 2 volume = _ at hc
    have hhalf : ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 := by norm_num
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hlam_pos)).ne',
      hhalf, smul_eq_mul, ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hlam_pos),
      ← Real.rpow_natCast (1 - 2 * δ), ← Real.rpow_mul hlam_pos.le, Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, Real.rpow_one] at hc
    rw [show (fun p ↦ c * G (Φ δ p)) = c • (fun p ↦ G (Φ δ p)) from rfl, eLpNorm_const_smul,
      hc, Real.eNorm_eq_ofReal_abs, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have ht1 : eLpNorm (fun p ↦ lam ^ (H - 1) * (F (Φ δ p) - Ψ (Φ δ p))) 2 volume ≤
      ENNReal.ofReal η := by
    rw [show (fun p ↦ lam ^ (H - 1) * (F (Φ δ p) - Ψ (Φ δ p))) =
        fun p ↦ lam ^ (H - 1) * (F - Ψ) (Φ δ p) from rfl,
      hconst_Φ _ (hF_meas.aestronglyMeasurable.sub hΨ_cont.aestronglyMeasurable),
      abs_of_pos (Real.rpow_pos_of_pos hlam_pos _), rpow_sub_one_mul hlam_pos]
    exact (mul_le_mul (ENNReal.ofReal_le_ofReal (Real.rpow_le_one hlam_pos.le hlam_lt1.le hH0.le))
      hΨ_err zero_le zero_le).trans_eq (by rw [ENNReal.ofReal_one, one_mul])
  have ht2 : eLpNorm (fun p ↦ (lam ^ (H - 1) - 1) * Ψ (Φ δ p)) 2 volume ≤ ENNReal.ofReal η := by
    have hsc : |lam ^ (H - 1) - 1| * lam = |lam ^ H - lam| := by
      rw [← abs_of_pos hlam_pos, ← abs_mul, abs_of_pos hlam_pos, sub_mul, one_mul,
        rpow_sub_one_mul hlam_pos]
    have hΨ_bd : eLpNorm Ψ 2 (volume : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal MΨ :=
      (ENNReal.ofReal_toReal hΨ_mem.eLpNorm_ne_top).symm.le.trans
        (ENNReal.ofReal_le_ofReal (by dsimp [MΨ]; linarith))
    rw [hconst_Φ _ hΨ_cont.aestronglyMeasurable, hsc]
    refine (mul_le_mul (ENNReal.ofReal_le_ofReal hδ_scale.le) hΨ_bd zero_le zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hMΨ_pos.ne']
  have ht3 : eLpNorm (fun p ↦ Ψ (Φ δ p) - Ψ p) 2 volume ≤ ENNReal.ofReal η := by
    have hm : AEStronglyMeasurable (fun p ↦ Ψ (Φ δ p) - Ψ p) volume :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Ψ (Φ δ p) - Ψ p).aestronglyMeasurable
    have hsq : eLpNorm (fun p ↦ Ψ (Φ δ p) - Ψ p) 2 volume ^ 2 ≤ ENNReal.ofReal η ^ 2 := by
      rw [← lintegral_ofReal_sq_eq_eLpNorm_sq hm, ← ENNReal.ofReal_pow hη_pos.le,
        ← ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ ↦ sq_nonneg _)]
      · exact ENNReal.ofReal_le_ofReal hδ_int.le
      · refine hbound_int.mono (hm.pow 2) (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (by
            dsimp only [bound]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        exact hpt_bd δ ⟨hδ_gt, hδ_lt⟩ p
    simpa only [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one] using ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  have ht4 : eLpNorm (fun p ↦ Ψ p - F p) 2 volume ≤ ENNReal.ofReal η := by
    rw [show (fun p ↦ Ψ p - F p) = -(fun p ↦ F p - Ψ p) by ext p; simp, eLpNorm_neg]; exact hΨ_err
  refine ⟨δ, hδ_gt, hδ_lt, ?_⟩
  rw [show (fun p : ℝ × ℝ ↦ lam ^ (H - 1) * F (Φ δ p) - F p) =
      ((fun p ↦ lam ^ (H - 1) * (F (Φ δ p) - Ψ (Φ δ p))) +
        (fun p ↦ (lam ^ (H - 1) - 1) * Ψ (Φ δ p))) +
      ((fun p ↦ Ψ (Φ δ p) - Ψ p) + (fun p ↦ Ψ p - F p)) by ext p; simp; ring]
  have h2η : ENNReal.ofReal η + ENNReal.ofReal η = ENNReal.ofReal (2 * η) := by
    rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le, two_mul]
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [show 4 * η = 2 * η + 2 * η by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add ((eLpNorm_add_le one_le_two).trans ((add_le_add ht1 ht2).trans_eq h2η))
    ((eLpNorm_add_le one_le_two).trans ((add_le_add ht3 ht4).trans_eq h2η))

private theorem exists_shrink_norm_sub_lt {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 4) (w : FbmSobolevSpace H hH0 hH1),
      (∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc δ (1 - δ) → w.toLp x = 0) ∧ ‖u - w‖ < ε := by
  let F : ℝ × ℝ → ℝ := gagliardoDiffQuot u
  let C : ℝ := Real.sqrt (H * (1 - 2 * H) / 2)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by nlinarith)
  let η : ℝ := ε / (5 * C)
  obtain ⟨δ, hδ_gt, hδ_lt, he_total⟩ := exists_shrink_param_prod hH0
    (measurable_gagliardoDiffQuot u) (gagliardoKernel_memLp u) (η := η) (by positivity)
  let lam := 1 - 2 * δ; have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  obtain ⟨hsupp, hmem_ind, hfin⟩ := shrink_memLp_and_gagliardo_lt_top u hδ_gt hlam_pos
  let g : ℝ → ℝ := fun x ↦ u.toLp ((x - δ) / lam)
  let w : FbmSobolevSpace H hH0 hH1 := ofFunction hH0 hH1 hmem_ind hfin
  refine ⟨δ, hδ_gt, hδ_lt, w, ?_, ?_⟩
  · filter_upwards [ofFunction_toLp_ae hH0 hH1 hmem_ind hfin, hsupp] with x h1 h2 hnot
    rw [h1]; by_cases hcc : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hcc]; exact h2 hnot
    · rw [Set.indicator_of_notMem hcc]
  · have hae_uw : (u - w).toLp =ᵐ[volume] fun x ↦ u.toLp x - g x := by
      filter_upwards [Lp.coeFn_sub u.toLp w.toLp, ofFunction_toLp_ae hH0 hH1 hmem_ind hfin,
        hsupp] with x hs h1 h2
      rw [toLp_sub, hs, Pi.sub_apply, h1]
      by_cases hcc : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hcc]
      · rw [Set.indicator_of_notMem hcc]; dsimp only [g, lam]
        rw [h2 fun hcc' ↦ hcc ⟨by linarith [hcc'.1, hδ_gt], by linarith [hcc'.2, hδ_gt]⟩]
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((p.1 - δ) / lam, (p.2 - δ) / lam)
    have hcongr : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (((u - w).toLp p.1 - (u - w).toLp p.2) ^ 2 /
        |p.1 - p.2| ^ (2 - 2 * H))) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((lam ^ (H - 1) * F (Φ p) - F p) ^ 2) := by
      rw [lintegral_gagliardo_congr_ae hae_uw]; refine lintegral_congr fun p ↦ ?_; congr 1
      rcases eq_or_ne p.1 p.2 with heq | _
      · simp [heq, F, Φ, gagliardoDiffQuot]
      · have hF_Φ : lam ^ (H - 1) * F (Φ p) = (g p.1 - g p.2) / |p.1 - p.2| ^ (1 - H) := by
          dsimp [F, Φ, g, gagliardoDiffQuot]
          rw [← sub_div, show p.1 - δ - (p.2 - δ) = p.1 - p.2 by ring, abs_div,
            abs_of_pos hlam_pos, Real.div_rpow (abs_nonneg _) hlam_pos.le, div_div_eq_mul_div,
            ← mul_div_assoc, mul_comm (lam ^ (H - 1)), mul_assoc, ← Real.rpow_add hlam_pos,
            show (1 - H) + (H - 1) = 0 by ring, Real.rpow_zero, mul_one]
        rw [hF_Φ]; dsimp [F, gagliardoDiffQuot]
        rw [← sub_div, div_rpow_one_sub_sq (abs_nonneg _)]; congr 1; ring
    have hm_sub : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ lam ^ (H - 1) * F (Φ p) - F p) volume :=
      ((((measurable_gagliardoDiffQuot u).comp
        (measurePreserving_affine_shrink_prod hlam_pos.ne').measurable).const_mul _).sub
          (measurable_gagliardoDiffQuot u)).aestronglyMeasurable
    have hsq_le : ENNReal.ofReal (‖u - w‖ ^ 2) ≤ ENNReal.ofReal ((C * (4 * η)) ^ 2) := by
      rw [ofReal_norm_sq_eq (u - w) EventuallyEq.rfl, hcongr,
        lintegral_ofReal_sq_eq_eLpNorm_sq hm_sub]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le he_total 2) zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by nlinarith)]
      congr 1; dsimp [C]
      rw [show (Real.sqrt (H * (1 - 2 * H) / 2) * (4 * η)) ^ 2 =
          (Real.sqrt (H * (1 - 2 * H) / 2)) ^ 2 * (4 * η) ^ 2 from mul_pow _ _ _,
        Real.sq_sqrt (by nlinarith)]
    have hle : ‖u - w‖ ≤ C * (4 * η) :=
      le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsq_le) (by positivity)
    have hCeq : C * (4 * η) = 4 / 5 * ε := by dsimp [η]; field_simp [hC_pos.ne']
    linarith [hCeq]

private def boxcarFun (v : ℝ → ℝ) (η x : ℝ) : ℝ :=
  (2 * η)⁻¹ * ∫ z in Icc (-η) η, v (x - z)

private theorem boxcarFun_eq_inner (v : Lp ℝ 2 (volume : Measure ℝ)) (η x : ℝ) :
    boxcarFun v η x = (2 * η)⁻¹ *
      ⟪indicatorConstLp 2 (measurableSet_Icc (a := x - η) (b := x + η))
        (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne (1 : ℝ), v⟫_ℝ := by
  rw [boxcarFun, L2.inner_indicatorConstLp_one measurableSet_Icc measure_Icc_lt_top.ne v]
  congr 1
  have hchg := (measurePreserving_sub_left_real x).setIntegral_preimage_emb
    (Homeomorph.subLeft x).measurableEmbedding v (Icc (x - η) (x + η))
  rwa [preimage_sub_left_Icc, sub_add_cancel_left, sub_sub_cancel] at hchg

private theorem boxcarFun_holder_and_bdd (v : Lp ℝ 2 (volume : Measure ℝ)) {η : ℝ} (hη : 0 < η) :
    let M₀ := (2 * η)⁻¹ * Real.sqrt (2 * η) * ‖v‖
    let L := (2 * η)⁻¹ * Real.sqrt 2 * ‖v‖
    0 ≤ M₀ ∧ 0 ≤ L ∧ Continuous (boxcarFun v η) ∧ (∀ t : ℝ, |boxcarFun v η t| ≤ M₀) ∧
      (∀ s t : ℝ, |boxcarFun v η t - boxcarFun v η s| ≤ L * |t - s| ^ (1 / 2 : ℝ)) := by
  intro M₀ L
  let χ : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun x ↦
    indicatorConstLp 2 (measurableSet_Icc (a := x - η) (b := x + η))
      (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne (1 : ℝ)
  have hvol : ∀ x : ℝ, volume.real (Icc (x - η) (x + η)) = 2 * η := fun x ↦ by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hbdd : ∀ t : ℝ, |boxcarFun v η t| ≤ M₀ := fun t ↦ by
    have hχn : ‖χ t‖ = Real.sqrt (2 * η) := by
      rw [← Real.sqrt_sq (norm_nonneg (χ t)), ← real_inner_self_eq_norm_sq]
      dsimp only [χ]
      rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hμs := measure_Icc_lt_top.ne)
        (hμt := measure_Icc_lt_top.ne), Set.inter_self, hvol]
    rw [boxcarFun_eq_inner v η t, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (χ t) v) (by positivity)).trans_eq
      (by rw [hχn, ← mul_assoc])
  have hdiff_sq : ∀ s t : ℝ, ‖χ t - χ s‖ ^ 2 ≤ 2 * |t - s| := fun s t ↦ by
    have hsym : ∀ a b : ℝ, a ≤ b → ‖χ b - χ a‖ ^ 2 ≤ 2 * (b - a) := fun a b hab ↦ by
      rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
      dsimp only [χ]
      simp_rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        (hμs := measure_Icc_lt_top.ne) (hμt := measure_Icc_lt_top.ne), Set.inter_self, hvol]
      by_cases hle : b - a ≤ 2 * η
      · rw [Set.Icc_inter_Icc, max_eq_left (by linarith), min_eq_right (by linarith),
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; linarith
      · have hnn : 0 ≤ volume.real (Icc (b - η) (b + η) ∩ Icc (a - η) (a + η)) := by positivity
        linarith
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hsym s t hst
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hsym t s hts
  have hhol : ∀ s t : ℝ, |boxcarFun v η t - boxcarFun v η s| ≤ L * |t - s| ^ (1 / 2 : ℝ) :=
    fun s t ↦ by
      rw [boxcarFun_eq_inner v η t, boxcarFun_eq_inner v η s, ← mul_sub, ← inner_sub_left,
        abs_mul, abs_of_nonneg (by positivity)]
      have hχ_le : ‖χ t - χ s‖ ≤ Real.sqrt 2 * |t - s| ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt (hdiff_sq s t)
      exact (mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ v).trans (mul_le_mul_of_nonneg_right hχ_le (norm_nonneg v)))
        (by positivity)).trans_eq (by dsimp [L]; ring)
  have hcont : Continuous (boxcarFun v η) := by
    rw [Metric.continuous_iff]; intro x ε' hε'
    refine ⟨(ε' / (L + 1)) ^ 2, by positivity, fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have hr : |t - x| ^ (1 / 2 : ℝ) < ε' / (L + 1) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by positivity)]; exact ht
    calc |boxcarFun v η t - boxcarFun v η x| ≤ L * |t - x| ^ (1 / 2 : ℝ) := hhol x t
      _ ≤ L * (ε' / (L + 1)) := mul_le_mul_of_nonneg_left hr.le (by positivity)
      _ < (L + 1) * (ε' / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε' := mul_div_cancel₀ _ (by positivity)
  exact ⟨by positivity, by positivity, hcont, hbdd, hhol⟩

private theorem boxcarFun_eq_zero_of_notMem {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (w : FbmSobolevSpace H hH0 hH1) {δ η : ℝ} (hη0 : 0 < η) (hη1 : η < δ / 2)
    (hw_supp : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc δ (1 - δ) → w.toLp x = 0)
    {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) : boxcarFun w.toLp η x = 0 := by
  have hinter : ∫ z in Icc (-η) η, w.toLp (x - z) = ∫ y in Icc (x - η) (x + η), w.toLp y := by
    have hchg := (measurePreserving_sub_left_real x).setIntegral_preimage_emb
      (Homeomorph.subLeft x).measurableEmbedding w.toLp (Icc (x - η) (x + η))
    rwa [preimage_sub_left_Icc, sub_add_cancel_left, sub_sub_cancel] at hchg
  have hae0 : ∀ᵐ y ∂(volume.restrict (Icc (x - η) (x + η))), w.toLp y = 0 :=
    (ae_restrict_iff' measurableSet_Icc).mpr <| hw_supp.mono fun y hy hyI ↦ hy fun hcc ↦
      hx ⟨by linarith [hyI.2, hcc.1, hη0, hη1], by linarith [hyI.1, hcc.2, hη0, hη1]⟩
  rw [boxcarFun, hinter, integral_eq_zero_of_ae hae0, mul_zero]

private theorem boxcar_gagliardo_pt_le {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (w : FbmSobolevSpace H hH0 hH1) {η : ℝ} (hη_pos : 0 < η) :
    let g : ℝ → ℝ := boxcarFun w.toLp η
    let G : ℝ × ℝ → ℝ := gagliardoDiffQuot w
    ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal (((w.toLp p.1 - g p.1) - (w.toLp p.2 - g p.2)) ^ 2 /
        |p.1 - p.2| ^ (2 - 2 * H)) ≤
        (ENNReal.ofReal (2 * η))⁻¹ *
          ∫⁻ z in Icc (-η) η, ENNReal.ofReal ((G (p + (-z, -z)) - G p) ^ 2) := by
  intro g G
  have he_int : ∀ x : ℝ, IntegrableOn (fun z : ℝ ↦ w.toLp (x - z)) (Icc (-η) η) volume := fun x ↦ by
    rw [show Icc (-η) η = (fun z : ℝ ↦ x - z) ⁻¹' Icc (x - η) (x + η) by
      rw [preimage_sub_left_Icc, sub_add_cancel_left, sub_sub_cancel]]
    exact ((measurePreserving_sub_left_real x).integrableOn_comp_preimage
      (Homeomorph.subLeft x).measurableEmbedding).mpr
      (integrableOn_Lp_of_measure_ne_top w.toLp fact_one_le_two_ennreal.elim measure_Icc_lt_top.ne)
  have hpt_e : ∀ x : ℝ,
      w.toLp x - g x = (2 * η)⁻¹ * ∫ z in Icc (-η) η, (w.toLp x - w.toLp (x - z)) := fun x ↦ by
    have hvol : volume.real (Icc (-η) η) = 2 * η := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hc : (2 * η)⁻¹ * ∫ _ in Icc (-η) η, w.toLp x = w.toLp x := by
      rw [setIntegral_const, smul_eq_mul, hvol, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    conv_lhs => rw [← hc]
    dsimp [g, boxcarFun]
    rw [← mul_sub, integral_sub (integrableOn_const measure_Icc_lt_top.ne) (he_int x)]
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod, ae_iff,
      show {p : ℝ × ℝ | ¬p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} by ext p; simp]
    exact Measure.measure_prod_null_of_ae_null
      (isClosed_eq continuous_fst continuous_snd).measurableSet
      (.of_forall fun x ↦ by simp [Set.preimage])
  filter_upwards [hdiag] with p hp
  have hd : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hp)
  let ψ : ℝ → ℝ := fun z ↦ (w.toLp p.1 - w.toLp (p.1 - z)) - (w.toLp p.2 - w.toLp (p.2 - z))
  have hdiff_eq : (w.toLp p.1 - g p.1) - (w.toLp p.2 - g p.2) =
      (2 * η)⁻¹ * ∫ z in Icc (-η) η, ψ z := by
    rw [hpt_e p.1, hpt_e p.2, ← mul_sub]
    exact congrArg _ (integral_sub ((integrableOn_const measure_Icc_lt_top.ne).sub (he_int p.1))
      ((integrableOn_const measure_Icc_lt_top.ne).sub (he_int p.2))).symm
  have hψ_sq : ENNReal.ofReal (((w.toLp p.1 - g p.1) - (w.toLp p.2 - g p.2)) ^ 2) ≤
      (ENNReal.ofReal (2 * η))⁻¹ * ∫⁻ z in Icc (-η) η, ENNReal.ofReal (ψ z ^ 2) := by
    have hnorm : ‖(w.toLp p.1 - g p.1) - (w.toLp p.2 - g p.2)‖ₑ ≤
        (ENNReal.ofReal (2 * η))⁻¹ * ∫⁻ z in Icc (-η) η, ‖ψ z‖ₑ := by
      rw [hdiff_eq, eNorm_mul, Real.eNorm_eq_ofReal (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm ψ) zero_le
    have hjens := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
      (μ := volume.restrict (Icc (-η) η)) (u := fun z ↦ ‖ψ z‖ₑ) (r := 2) one_le_two
    rw [Measure.restrict_apply_univ, Real.volume_Icc, show η - -η = 2 * η by ring,
      show (2 : ℝ) - 1 = 1 by ring, ENNReal.rpow_one] at hjens
    simp_rw [ENNReal.rpow_two] at hjens
    have hen : ∀ a : ℝ, ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := fun a ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    calc ENNReal.ofReal (((w.toLp p.1 - g p.1) - (w.toLp p.2 - g p.2)) ^ 2)
        ≤ ((ENNReal.ofReal (2 * η))⁻¹ * ∫⁻ z in Icc (-η) η, ‖ψ z‖ₑ) ^ 2 :=
          (hen _).symm ▸ pow_le_pow_left₀ zero_le hnorm 2
      _ ≤ (ENNReal.ofReal (2 * η))⁻¹ ^ 2 *
            (ENNReal.ofReal (2 * η) * ∫⁻ z in Icc (-η) η, ‖ψ z‖ₑ ^ 2) := by rw [mul_pow]; gcongr
      _ = (ENNReal.ofReal (2 * η))⁻¹ * ∫⁻ z in Icc (-η) η, ENNReal.ofReal (ψ z ^ 2) := by
          rw [← mul_assoc, sq, mul_assoc (ENNReal.ofReal (2 * η))⁻¹,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
              ENNReal.ofReal_ne_top, mul_one]
          exact congrArg _ (lintegral_congr fun z ↦ (hen _).symm)
  rw [ofReal_const_div (sq_nonneg _), mul_comm (ENNReal.ofReal (_ ^ 2))]
  refine (mul_le_mul_of_nonneg_left hψ_sq zero_le).trans_eq ?_
  rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (lintegral_congr fun z ↦ ?_)
  rw [← ENNReal.ofReal_mul (by positivity), mul_comm, mul_one_div]
  have hdiff_z : |(p.1 - z) - (p.2 - z)| = |p.1 - p.2| := by congr 1; ring
  have hG_z : G (p + (-z, -z)) - G p = -(ψ z) / |p.1 - p.2| ^ (1 - H) := by
    dsimp [G, ψ, gagliardoDiffQuot]; simp only [← sub_eq_add_neg, hdiff_z, ← sub_div]; congr 1; ring
  rw [hG_z, div_rpow_one_sub_sq hd.le, neg_sq]

private theorem exists_boxcar_holder_norm_sub_lt {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (w : FbmSobolevSpace H hH0 hH1) {δ : ℝ} (hδ0 : 0 < δ)
    (hw_supp : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc δ (1 - δ) → w.toLp x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M₀ L : ℝ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) (g : ℝ → ℝ)
      (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M₀)
      (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |g t - g s| ≤ L * |t - s| ^ (1 / 2 : ℝ)),
      ‖w - ofHolder hH0 hH1 (by linarith : 1 / 2 - H < 1 / 2) hM₀ hL hg_meas hg_bdd hg_hol‖ <
        ε := by
  have hinv : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  let G : ℝ × ℝ → ℝ := gagliardoDiffQuot w
  have hG_meas : Measurable G := measurable_gagliardoDiffQuot w
  let C : ℝ := H * (1 - 2 * H) / 2; have hC_pos : 0 < C := by dsimp [C]; nlinarith
  let r : ℝ := (ε / 2) / Real.sqrt C; have hr_pos : 0 < r := by positivity
  have htend : Tendsto (fun z : ℝ ↦ eLpNorm (fun p : ℝ × ℝ ↦ G (p + (-z, -z)) - G p) 2 volume)
      (𝓝 0) (𝓝 0) :=
    ((gagliardoKernel_memLp w).tendsto_eLpNorm_comp_add_sub ENNReal.ofNat_ne_top).comp
      (by simpa [Prod.zero_eq_mk] using
        (((continuous_neg (G := ℝ)).prodMk continuous_neg).continuousAt (x := (0 : ℝ))).tendsto)
  obtain ⟨η₀, hη₀_pos, hη₀_tr⟩ :=
    Metric.eventually_nhds_iff.mp (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hr_pos)))
  let η : ℝ := min (δ / 4) (η₀ / 2); have hη_pos : 0 < η := by positivity
  have hη_tr : ∀ z ∈ Icc (-η) η,
      eLpNorm (fun p : ℝ × ℝ ↦ G (p + (-z, -z)) - G p) 2 volume ≤ ENNReal.ofReal r := fun z hz ↦
    (hη₀_tr (by rw [Real.dist_eq, sub_zero]; exact (abs_le.mpr ⟨by linarith [hz.1],
      by linarith [hz.2]⟩).trans_lt ((min_le_right _ _).trans_lt (by linarith)))).le
  obtain ⟨hM₀_nn, hL_nn, hcont, hbdd, hhol⟩ := boxcarFun_holder_and_bdd w.toLp hη_pos
  let g : ℝ → ℝ := boxcarFun w.toLp η
  let v_hol := ofHolder hH0 hH1 (by linarith : 1 / 2 - H < 1 / 2) hM₀_nn hL_nn
    hcont.aestronglyMeasurable (fun t _ ↦ hbdd t) (fun s _ t _ ↦ hhol s t)
  refine ⟨_, _, hM₀_nn, hL_nn, g, hcont.aestronglyMeasurable, (fun t _ ↦ hbdd t),
    (fun s _ t _ ↦ hhol s t), ?_⟩
  have hind_eq : Set.indicator (Set.Icc (0 : ℝ) 1) g = g := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact Set.indicator_of_mem hx g
    · rw [Set.indicator_of_notMem hx]
      exact (boxcarFun_eq_zero_of_notMem w hη_pos ((min_le_left _ _).trans_lt (by linarith))
        hw_supp hx).symm
  have hae_diff : (w - v_hol).toLp =ᵐ[volume] fun x ↦ w.toLp x - g x := by
    filter_upwards [Lp.coeFn_sub w.toLp v_hol.toLp,
      ofHolder_toLp_ae hH0 hH1 (by linarith : 1 / 2 - H < 1 / 2) hM₀_nn hL_nn
        hcont.aestronglyMeasurable (fun t _ ↦ hbdd t) (fun s _ t _ ↦ hhol s t)] with x hsub hae
    rw [toLp_sub, hsub, Pi.sub_apply, hae, hind_eq]
  have hjoint_meas : Measurable (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) ↦
      ENNReal.ofReal ((G (p + (-z, -z)) - G p) ^ 2)) :=
    (((hG_meas.comp (measurable_fst.add (measurable_snd.neg.prodMk measurable_snd.neg))).sub
      (hG_meas.comp measurable_fst)).pow_const 2).ennreal_ofReal
  have hz_bound : ∀ z ∈ Icc (-η) η,
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((G (p + (-z, -z)) - G p) ^ 2) ≤ ENNReal.ofReal (r ^ 2) :=
    fun z hz ↦ by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G (p + (-z, -z)) - G p) volume :=
        ((hG_meas.comp (measurable_id.add measurable_const)).sub hG_meas).aestronglyMeasurable
      rw [lintegral_ofReal_sq_eq_eLpNorm_sq hm, ENNReal.ofReal_pow hr_pos.le]
      exact pow_le_pow_left₀ zero_le (hη_tr z hz) 2
  have hlint_le : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      (((w.toLp p.1 - g p.1) - (w.toLp p.2 - g p.2)) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) ≤
      (ENNReal.ofReal (2 * η))⁻¹ * (ENNReal.ofReal (2 * η) * ENNReal.ofReal (r ^ 2)) :=
    calc _ ≤ ∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (2 * η))⁻¹ *
          ∫⁻ z in Icc (-η) η, ENNReal.ofReal ((G (p + (-z, -z)) - G p) ^ 2) :=
          lintegral_mono_ae (boxcar_gagliardo_pt_le w hη_pos)
      _ = (ENNReal.ofReal (2 * η))⁻¹ *
            ∫⁻ z in Icc (-η) η, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((G (p + (-z, -z)) - G p) ^ 2) := by
          rw [lintegral_const_mul' _ _
            (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'),
            lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Icc (-η) η))
              hjoint_meas.aemeasurable]
      _ ≤ (ENNReal.ofReal (2 * η))⁻¹ * (ENNReal.ofReal (2 * η) * ENNReal.ofReal (r ^ 2)) := by
          refine mul_le_mul_of_nonneg_left
            ((setLIntegral_mono_ae' measurableSet_Icc (.of_forall hz_bound)).trans ?_) zero_le
          rw [setLIntegral_const, Real.volume_Icc, show η - -η = 2 * η by ring, mul_comm]
  have hnorm_wv : ENNReal.ofReal (‖w - v_hol‖ ^ 2) ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
    rw [ofReal_norm_sq_eq (w - v_hol) hae_diff]
    refine (mul_le_mul_of_nonneg_left hlint_le zero_le).trans ?_
    rw [← mul_assoc (ENNReal.ofReal (2 * η))⁻¹,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      one_mul, ← ENNReal.ofReal_mul hC_pos.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp [r]; rw [div_pow, Real.sq_sqrt hC_pos.le]; field_simp [hC_pos.ne']
  have hle : ‖w - v_hol‖ ≤ ε / 2 :=
    le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm_wv) (by positivity)
  linarith

/-- For every `u : FbmSobolevSpace H hH0 hH1` and `ε > 0`, there exists an element `v` in the
real linear span of `{indicator hH0 hH1 t ht | t ∈ [0, 1]}` with `‖u - v‖ < ε`. -/
theorem exists_mem_indicatorSpan_norm_sub_lt {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (u : FbmSobolevSpace H hH0 hH1) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ Submodule.span ℝ
        (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦ indicator hH0 hH1 t.val t.property.2),
      ‖u - v‖ < ε := by
  obtain ⟨δ, hδ0, _, w, hw_supp, huw⟩ := exists_shrink_norm_sub_lt u (by linarith : 0 < ε / 3)
  obtain ⟨M₀, L, hM₀, hL, g, hg_meas, hg_bdd, hg_hol, hwv⟩ :=
    exists_boxcar_holder_norm_sub_lt hH0 hH1 w hδ0 hw_supp (by linarith : 0 < ε / 3)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (tendsto_dyadicCellAvg hH0 hH1
    (by linarith : 1 / 2 - H < 1 / 2) hM₀ hL hg_meas hg_bdd hg_hol) (ε / 3) (by linarith)
  let v_hol := ofHolder hH0 hH1 (by linarith : 1 / 2 - H < 1 / 2) hM₀ hL hg_meas hg_bdd hg_hol
  refine ⟨dyadicStep hH0 hH1 m (dyadicCellAvg g m), dyadicStep_mem_indicatorSpan hH0 hH1 m _, ?_⟩
  have hm' := hm m le_rfl; rw [dist_eq_norm, norm_sub_rev] at hm'
  calc ‖u - dyadicStep hH0 hH1 m (dyadicCellAvg g m)‖
      ≤ ‖u - w‖ + ‖w - dyadicStep hH0 hH1 m (dyadicCellAvg g m)‖ :=
        norm_sub_le_norm_sub_add_norm_sub u w _
    _ ≤ ‖u - w‖ + (‖w - v_hol‖ + ‖v_hol - dyadicStep hH0 hH1 m (dyadicCellAvg g m)‖) := by
        gcongr; exact norm_sub_le_norm_sub_add_norm_sub w v_hol _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- **Bardina–Jolis indicator-span density theorem**: for every `0 < H < 1 / 2`, the linear span
of interval indicators `{indicator hH0 hH1 t ht | t ∈ [0, 1]}` is dense in
`FbmSobolevSpace H hH0 hH1`. -/
theorem dense_indicatorSpan {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    (Submodule.span ℝ
      (Set.range fun t : Set.Icc
          (0 : ℝ≥0) 1 ↦ indicator hH0 hH1 t.val t.property.2)).topologicalClosure =
      ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hv_mem, huv⟩ := exists_mem_indicatorSpan_norm_sub_lt hH0 hH1 u hε
  exact ⟨v, hv_mem, by rwa [dist_eq_norm]⟩

end IndicatorSpanDensity

end FbmSobolevSpace

end ProbabilityTheory
