module

public import PaperLib.Geometry.MeanCurvatureBernstein.PerimeterMinimizer

import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.BoundedVariation.VariationMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Compactness of Perimeter Minimizers and Convergence of Perimeters

This module establishes the compactness and stability theory for local perimeter minimizers
`TauCeti.IsPerimeterMinimizerOn`:

1. **Weighted convex-combination inequality**: `P(s; W) ≤ P(t; V) + ∫_V ‖Dψ‖ · 1_{t ∆ s}` for
   smooth cutoffs `ψ ∈ C_c^∞(V)` with `0 ≤ ψ ≤ 1` and `ψ = 1` on `W ⊆ V`.
2. **Uniform local perimeter bounds** for arbitrary sequences of perimeter minimizers on `Ω`.
3. **Stability under `L¹_loc` convergence**: the `L¹_loc` limit of perimeter minimizers on `Ω` is
   a perimeter minimizer on `Ω`, with upper semicontinuity `limsup P(E_k; W) ≤ P(E₀; V)` for
   `W ⊂⊂ V ⊂⊂ Ω` and convergence of ball perimeters at every continuity radius.
4. **Compactness theorem**: every sequence of perimeter minimizers on `Ω` admits an
   `L¹_loc(Ω)`-convergent subsequence whose limit is a measurable perimeter minimizer on `Ω`.
-/

@[expose] public section

open MeasureTheory Metric Filter Function Set TopologicalSpace Module
open scoped ENNReal NNReal Topology ContDiff Distributions symmDiff

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

section Compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
private lemma nullMeasurableSet_symmDiff_inter_of_subset {Ω : Opens E} {s t K : Set E}
    (hs : NullMeasurableSet (s ∩ Ω) volume) (ht : NullMeasurableSet t volume)
    (hK_meas : MeasurableSet K) (hKΩ : K ⊆ Ω) :
    NullMeasurableSet ((s ∆ t) ∩ K) volume := by
  have heq : ((s ∩ (Ω : Set E)) ∆ t) ∩ K = (s ∆ t) ∩ K := by
    ext x
    simp only [mem_inter_iff, mem_symmDiff]
    by_cases hxK : x ∈ K
    · simp [hxK, hKΩ hxK]
    · simp [hxK]
  rw [← heq]
  exact (hs.symmDiff ht).inter hK_meas.nullMeasurableSet

omit [(volume : Measure E).IsAddHaarMeasure] in
private lemma perimeter_inter_eq_of_le {Ω U : Opens E} {s : Set E} (hUΩ : U ≤ Ω) :
    perimeter volume U (s ∩ Ω) = perimeter volume U s :=
  perimeter_congr_of_inter_eq (by
    ext y; simp only [mem_inter_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hUΩ h2⟩, h2⟩⟩)

/-- **Weighted convex-combination inequality via coarea and polar decomposition**:
if `s` is a perimeter minimizer on `Ω`, `V ≤ Ω` has compact closure in `Ω`, `t` has finite
perimeter in `V`, and `ψ ∈ C_c^∞(V)` satisfies `0 ≤ ψ ≤ 1` and `ψ = 1` on `W ⊆ V`, then
`P(s; W) ≤ P(t; V) + ∫_{V} ‖Dψ‖ · 1_{t ∆ s}`. -/
theorem IsPerimeterMinimizerOn.perimeter_le_add_lintegral_fderiv {Ω V W : Opens E}
    {s t : Set E} (hs : IsPerimeterMinimizerOn Ω s) (ht : NullMeasurableSet t volume)
    (hV_cpt : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω)
    (hWV : W ≤ V) {ψ : E → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hψ01 : range ψ ⊆ Icc 0 1) (hψ1 : EqOn ψ 1 (W : Set E))
    (hψ_cpt : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ V) :
    perimeter volume W s ≤
      perimeter volume V t +
        ∫⁻ x in (V : Set E), ‖fderiv ℝ ψ x‖ₑ * ((t ∆ s).indicator (1 : E → ℝ≥0∞) x) := by
  by_cases htV : perimeter volume V t = ⊤
  · simp [htV]
  have hV_le : V ≤ Ω := subset_closure.trans hVΩ
  have hsV : HasLocallyFinitePerimeterOn volume V s := hs.1.mono_opens hV_le
  have htV_loc : HasLocallyFinitePerimeterOn volume V t :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top (ht.mono Measure.restrict_le_self) htV
  have hψ0 (x : E) : 0 ≤ ψ x := (hψ01 (mem_range_self x)).1
  have hψle (x : E) : ψ x ≤ 1 := (hψ01 (mem_range_self x)).2
  let s' : Set E := s ∩ Ω
  have hs'_meas : NullMeasurableSet s' volume := hs.1.nullMeasurableSet_inter
  have hs'_ae : s =ᵐ[volume.restrict Ω] s' := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp [s', hx]
  have hs' : IsPerimeterMinimizerOn Ω s' := hs.congr_ae hs'_ae
  have hs'V : HasLocallyFinitePerimeterOn volume V s' := hs'.1.mono_opens hV_le
  set u : E → ℝ := fun x ↦ ψ x * t.indicator 1 x + (1 - ψ x) * s'.indicator 1 x
  have h1 : LocallyIntegrable (1 : E → ℝ) volume := locallyIntegrable_const 1
  have hu_loc : LocallyIntegrableOn u V volume :=
    (((h1.indicator₀ ht).continuous_mul hψ.continuous).add
      ((h1.indicator₀ hs'_meas).continuous_mul
        (continuous_const.sub hψ.continuous))).locallyIntegrableOn _
  -- Step 1: Lower bound `P(s'; V) ≤ |Du|(V)` via Coarea Formula + minimality of `s'`.
  have hcoarea : perimeter volume V s' ≤ totalVariationOn volume V u := by
    rw [totalVariationOn_eq_lintegral_perimeter hu_loc]
    calc perimeter volume V s'
        = ∫⁻ _ in Ioo (0 : ℝ) 1, perimeter volume V s' := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ a in Ioo (0 : ℝ) 1, perimeter volume V {x | a < u x} := by
          refine setLIntegral_mono' measurableSet_Ioo fun a ha ↦ ?_
          have hset_meas : NullMeasurableSet {x | a < u x} volume := by
            have hu_aem : AEMeasurable u volume :=
              ((hψ.continuous.aemeasurable.mul
                (aemeasurable_const.indicator₀ ht)).add
                ((continuous_const.sub hψ.continuous).aemeasurable.mul
                  (aemeasurable_const.indicator₀ hs'_meas)))
            exact hu_aem.nullMeasurable measurableSet_Ioi
          refine hs'.perimeter_le hset_meas hψ_cpt.isCompact (hψV.trans hV_le) ?_ hψV hV_le
          have hempty : (s' ∆ {x | a < u x}) ∩ ((Ω : Set E) \ tsupport ψ) = ∅ := by
            ext x
            simp only [mem_inter_iff, mem_symmDiff, Set.mem_sdiff, Set.mem_ofPred_eq,
              mem_empty_iff_false, iff_false, not_and]
            intro hx _ hxnot
            have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport hxnot
            have hux : u x = s'.indicator 1 x := by simp [u, hψx]
            by_cases hxs : x ∈ s'
            · simp [hxs, hux, ha.2] at hx
            · simp [hxs, hux, ha.1.not_gt] at hx
          rw [hempty, measure_empty]
      _ ≤ ∫⁻ a : ℝ, perimeter volume V {x | a < u x} := setLIntegral_le_lintegral _ _
  -- Step 2: Weighted Leibniz upper bound for `|Du|(V)` via `PolarDecomposition`.
  set lam_t := variationMeasure volume V (t.indicator 1)
  set lam_s := variationMeasure volume V (s'.indicator 1)
  have hleib : totalVariationOn volume V u ≤
      (∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_t) +
        (∫⁻ x : V, ENNReal.ofReal (1 - ψ x) ∂lam_s) +
        ∫⁻ x in (V : Set E), ‖fderiv ℝ ψ x‖ₑ * ((t ∆ s').indicator (1 : E → ℝ≥0∞) x) := by
    refine totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
    have hφd : ContDiff ℝ (∞ : WithTop ℕ∞) (φ : E → E) := φ.contDiff
    obtain ⟨ψφ, hψφ_apply⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
      (A := fun x ↦ ψ x • ContinuousLinearMap.id ℝ E) (hψ.smul contDiff_const)
      inter_subset_right φ
    obtain ⟨cψφ, hcψφ_apply⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
      (A := fun x ↦ (1 - ψ x) • ContinuousLinearMap.id ℝ E)
      ((contDiff_const.sub hψ).smul contDiff_const) inter_subset_right φ
    obtain ⟨a, ha⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
      (hψ.fderiv_right le_rfl) inter_subset_right φ
    have hψφ' : (ψφ : E → E) = fun x ↦ ψ x • φ x := by rw [hψφ_apply]; rfl
    have hcψφ' : (cψφ : E → E) = fun x ↦ (1 - ψ x) • φ x := by rw [hcψφ_apply]; rfl
    have hdiv1 (x : E) :
        TestFunction.divergenceCLM ψφ x = ψ x * TestFunction.divergenceCLM φ x + a x := by
      rw [TestFunction.divergenceCLM_apply, TestFunction.divergenceCLM_apply, hψφ', ha,
        trace_fderiv_smul (hψ.differentiable (by simp) x) (hφd.differentiable (by simp) x)]
    have hdiv2 (x : E) :
        TestFunction.divergenceCLM cψφ x = (1 - ψ x) * TestFunction.divergenceCLM φ x - a x := by
      have hsub : fderiv ℝ (fun y ↦ 1 - ψ y) x = -fderiv ℝ ψ x := by
        simpa [Pi.sub_def] using ((hasFDerivAt_const (1 : ℝ) x).sub
          (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [TestFunction.divergenceCLM_apply, TestFunction.divergenceCLM_apply, hcψφ',
        trace_fderiv_smul ((contDiff_const.sub hψ).differentiable (by simp) x)
          (hφd.differentiable (by simp) x), hsub, neg_apply, ha]
      ring
    have hint_t :
        Integrable (fun x ↦ TestFunction.divergenceCLM ψφ x * t.indicator 1 x) volume := by
      simpa using (TestFunction.divergenceCLM ψφ).integrable_smul htV_loc.locallyIntegrableOn
    have hint_s :
        Integrable (fun x ↦ TestFunction.divergenceCLM cψφ x * s'.indicator 1 x) volume := by
      simpa using (TestFunction.divergenceCLM cψφ).integrable_smul hs'V.locallyIntegrableOn
    have hint_a :
        Integrable (fun x ↦ a x * (t.indicator (1 : E → ℝ) x - s'.indicator 1 x)) volume := by
      simpa using a.integrable_smul
        (((h1.indicator₀ ht).sub (h1.indicator₀ hs'_meas)).locallyIntegrableOn _)
    have hsplit : ∫ x, TestFunction.divergenceCLM φ x * u x =
        ((∫ x, TestFunction.divergenceCLM ψφ x * t.indicator 1 x) +
          ∫ x, TestFunction.divergenceCLM cψφ x * s'.indicator 1 x) -
          ∫ x, a x * (t.indicator (1 : E → ℝ) x - s'.indicator 1 x) := by
      rw [← integral_add hint_t hint_s, ← integral_sub (hint_t.fun_add hint_s) hint_a]
      congr 1 with x
      simp only [u, hdiv1 x, hdiv2 x]
      ring
    have h1_bound : ENNReal.ofReal (∫ x, TestFunction.divergenceCLM ψφ x * t.indicator 1 x) ≤
        ∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_t := by
      refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
      rw [← Real.eNorm_eq_ofReal_abs]
      refine (enorm_integral_divergenceCLM_mul_le_lintegral_enorm htV_loc.locallyIntegrableOn
        (fun _ hK hKV ↦ htV_loc.exists_opens_totalVariationOn_ne_top hK hKV) ψφ).trans
        (lintegral_mono fun x ↦ ?_)
      rw [hψφ', eNorm_smul, Real.eNorm_eq_ofReal (hψ0 x)]
      exact mul_le_of_le_one_right zero_le
        (by rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hφ x)
    have h2_bound : ENNReal.ofReal (∫ x, TestFunction.divergenceCLM cψφ x * s'.indicator 1 x) ≤
        ∫⁻ x : V, ENNReal.ofReal (1 - ψ x) ∂lam_s := by
      refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
      rw [← Real.eNorm_eq_ofReal_abs]
      refine (enorm_integral_divergenceCLM_mul_le_lintegral_enorm hs'V.locallyIntegrableOn
        (fun _ hK hKV ↦ hs'V.exists_opens_totalVariationOn_ne_top hK hKV) cψφ).trans
        (lintegral_mono fun x ↦ ?_)
      rw [hcψφ', eNorm_smul, Real.eNorm_eq_ofReal (sub_nonneg.mpr (hψle x))]
      exact mul_le_of_le_one_right zero_le
        (by rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hφ x)
    have h3_bound :
        ENNReal.ofReal |∫ x, a x * (t.indicator (1 : E → ℝ) x - s'.indicator 1 x)| ≤
          ∫⁻ x in (V : Set E), ‖fderiv ℝ ψ x‖ₑ * ((t ∆ s').indicator (1 : E → ℝ≥0∞) x) := by
      have h := φ.enorm_integral_apply_le_setLIntegral_enorm hφ (μ := volume)
        (fun x ↦ (t.indicator (1 : E → ℝ) x - s'.indicator 1 x) • fderiv ℝ ψ x)
      rw [← Real.eNorm_eq_ofReal_abs]
      have h_eq : ∫ x, a x * (t.indicator (1 : E → ℝ) x - s'.indicator 1 x) =
          ∫ x, ((t.indicator (1 : E → ℝ) x - s'.indicator 1 x) • fderiv ℝ ψ x) (φ x) := by
        congr 1 with x; simp [ha, mul_comm]
      rw [h_eq]
      refine h.trans (lintegral_mono fun x ↦ ?_)
      rw [eNorm_smul, mul_comm]
      have hpt : ‖t.indicator (1 : E → ℝ) x - s'.indicator 1 x‖ₑ =
          (t ∆ s').indicator (1 : E → ℝ≥0∞) x := by
        by_cases hxt : x ∈ t <;> by_cases hxs : x ∈ s' <;> simp [mem_symmDiff, hxt, hxs]
      rw [hpt]
    rw [hsplit]
    calc ENNReal.ofReal (((∫ x, TestFunction.divergenceCLM ψφ x * t.indicator 1 x) +
            ∫ x, TestFunction.divergenceCLM cψφ x * s'.indicator 1 x) -
            ∫ x, a x * (t.indicator (1 : E → ℝ) x - s'.indicator 1 x))
        ≤ ENNReal.ofReal (∫ x, TestFunction.divergenceCLM ψφ x * t.indicator 1 x) +
            ENNReal.ofReal (∫ x, TestFunction.divergenceCLM cψφ x * s'.indicator 1 x) +
            ENNReal.ofReal |∫ x, a x * (t.indicator (1 : E → ℝ) x - s'.indicator 1 x)| := by
          refine (ENNReal.ofReal_le_ofReal ?_).trans
            (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
          linarith [neg_abs_le (∫ x, a x * (t.indicator (1 : E → ℝ) x - s'.indicator 1 x))]
      _ ≤ _ := add_le_add (add_le_add h1_bound h2_bound) h3_bound
  -- Step 3: Cancel `∫ (1 - ψ) d|D 1_{s'}|` from both sides!
  have hs'V_fin : perimeter volume V s' ≠ ⊤ := by
    obtain ⟨U, hKU, hUfin⟩ := hs'.1.exists_opens_totalVariationOn_ne_top hV_cpt hVΩ
    exact ne_top_of_le_ne_top hUfin (by
      rw [← perimeter_def]
      exact perimeter_mono (subset_closure.trans hKU))
  have hlam_s_univ : lam_s univ = perimeter volume V s' := by
    rw [perimeter_def]
    exact variationMeasure_univ hs'V.locallyIntegrableOn
      (fun _ hK hKV ↦ hs'V.exists_opens_totalVariationOn_ne_top hK hKV)
  have hlam_t_univ : lam_t univ = perimeter volume V t := by
    rw [perimeter_def]
    exact variationMeasure_univ htV_loc.locallyIntegrableOn
      (fun _ hK hKV ↦ htV_loc.exists_opens_totalVariationOn_ne_top hK hKV)
  have hdecomp : perimeter volume V s' =
      (∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_s) +
        (∫⁻ x : V, ENNReal.ofReal (1 - ψ x) ∂lam_s) := by
    rw [← lintegral_add_left (f := fun x : V ↦ ENNReal.ofReal (ψ x))
      (ENNReal.measurable_ofReal.comp
        (hψ.continuous.measurable.comp continuous_subtypeVal.measurable))]
    have h1eq : (fun x : V ↦ ENNReal.ofReal (ψ x) + ENNReal.ofReal (1 - ψ x)) = fun _ ↦ 1 := by
      ext x
      rw [← ENNReal.ofReal_add (hψ0 x) (sub_nonneg.mpr (hψle x)), add_sub_cancel,
        ENNReal.ofReal_one]
    rw [h1eq, lintegral_one, hlam_s_univ]
  have hfin_rem : ∫⁻ x : V, ENNReal.ofReal (1 - ψ x) ∂lam_s ≠ ⊤ := by
    refine ne_top_of_le_ne_top hs'V_fin ?_
    calc ∫⁻ x : V, ENNReal.ofReal (1 - ψ x) ∂lam_s
        ≤ ∫⁻ _ : V, 1 ∂lam_s := lintegral_mono fun x ↦ by
          rw [ENNReal.ofReal_le_one]; linarith [hψ0 x]
      _ = perimeter volume V s' := by rw [lintegral_one, hlam_s_univ]
  have hcancel : ∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_s ≤
      (∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_t) +
        ∫⁻ x in (V : Set E), ‖fderiv ℝ ψ x‖ₑ * ((t ∆ s').indicator (1 : E → ℝ≥0∞) x) := by
    refine (ENNReal.add_le_add_iff_right hfin_rem).mp ?_
    calc (∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_s) +
            ∫⁻ x : V, ENNReal.ofReal (1 - ψ x) ∂lam_s
        = perimeter volume V s' := hdecomp.symm
      _ ≤ totalVariationOn volume V u := hcoarea
      _ ≤ _ := hleib.trans_eq (by ac_rfl)
  -- Step 4: Bound LHS from below by `P(s; W)` and RHS from above by `P(t; V) + ∫ ‖Dψ‖ 1_{t ∆ s}`.
  have hPW_le : perimeter volume W s ≤ ∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_s := by
    have hW_eq : perimeter volume W s = perimeter volume W s' :=
      perimeter_congr_ae (hs'_ae.filter_mono
        (ae_mono (Measure.restrict_mono (hWV.trans hV_le) le_rfl)))
    rw [hW_eq, perimeter_def,
      ← variationMeasure_preimage_coe hs'V.locallyIntegrableOn
        (fun _ hK hKV ↦ hs'V.exists_opens_totalVariationOn_ne_top hK hKV) hWV]
    calc lam_s (((↑) : V → E) ⁻¹' (W : Set E))
        = ∫⁻ x : V, (((↑) : V → E) ⁻¹' (W : Set E)).indicator 1 x ∂lam_s :=
          (lintegral_indicator_one (W.isOpen.measurableSet.preimage
            continuous_subtypeVal.measurable)).symm
      _ ≤ ∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_s := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hxW : (x : E) ∈ (W : Set E)
          · simp [hxW, hψ1 hxW]
          · simp [hxW]
  have hPt_le : ∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_t ≤ perimeter volume V t := by
    calc ∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_t
        ≤ ∫⁻ _ : V, 1 ∂lam_t := lintegral_mono fun x ↦ by
          rw [ENNReal.ofReal_le_one]; exact hψle x
      _ = perimeter volume V t := by rw [lintegral_one, hlam_t_univ]
  have hsymm_eq : ∫⁻ x in (V : Set E), ‖fderiv ℝ ψ x‖ₑ * ((t ∆ s').indicator (1 : E → ℝ≥0∞) x) =
      ∫⁻ x in (V : Set E), ‖fderiv ℝ ψ x‖ₑ * ((t ∆ s).indicator (1 : E → ℝ≥0∞) x) := by
    refine setLIntegral_congr_fun V.isOpen.measurableSet fun x hxV ↦ ?_
    have hxΩ : x ∈ (Ω : Set E) := hV_le hxV
    have hiff : x ∈ s' ↔ x ∈ s := by simp [s', hxΩ]
    by_cases hxt : x ∈ t <;> by_cases hxs : x ∈ s <;>
      simp [mem_symmDiff, hxt, hxs, hiff]
  calc perimeter volume W s
      ≤ ∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_s := hPW_le
    _ ≤ (∫⁻ x : V, ENNReal.ofReal (ψ x) ∂lam_t) +
          ∫⁻ x in (V : Set E), ‖fderiv ℝ ψ x‖ₑ * ((t ∆ s').indicator (1 : E → ℝ≥0∞) x) := hcancel
    _ ≤ perimeter volume V t +
          ∫⁻ x in (V : Set E), ‖fderiv ℝ ψ x‖ₑ * ((t ∆ s).indicator (1 : E → ℝ≥0∞) x) := by
        rw [hsymm_eq]; gcongr

/-- Uniform local perimeter bound for any sequence of perimeter minimizers on `Ω`. -/
theorem exists_uniform_perimeter_bound_of_isPerimeterMinimizerOn {Ω : Opens E}
    {Eseq : ℕ → Set E} (hmin : ∀ k, IsPerimeterMinimizerOn Ω (Eseq k))
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ U : Opens E, K ⊆ (U : Set E) ∧ U ≤ Ω ∧ ∃ M : ℝ≥0, ∀ k, perimeter volume U (Eseq k) ≤ M := by
  have hcov : ∀ x : K, ∃ r > 0, closedBall x.val (2 * r) ⊆ Ω := fun x ↦ by
    obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds (hKΩ x.property))
    exact ⟨R / 2, half_pos hR, by rwa [mul_div_cancel₀ R two_ne_zero]⟩
  choose r hr hcb using hcov
  obtain ⟨F, hFK⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (r x))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩)
  let U : Opens E := ⟨⋃ x ∈ F, ball x.val (r x), isOpen_biUnion fun _ _ ↦ isOpen_ball⟩
  have hKU : K ⊆ (U : Set E) := hFK
  have hUΩ : U ≤ Ω := by
    intro x hx
    obtain ⟨y, _, hxy⟩ := mem_iUnion₂.mp hx
    exact hcb y (ball_subset_closedBall (ball_subset_ball (by linarith [hr y]) hxy))
  let M_enn : ℝ≥0∞ := ∑ x ∈ F, perimeter volume ⊤ (ball x.val (r x))
  have hM_lt : M_enn < ⊤ := ENNReal.sum_lt_top.mpr fun x _ ↦ by
    rw [perimeter_ball (hr x)]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top) measure_ball_lt_top
  refine ⟨U, hKU, hUΩ, M_enn.toNNReal, fun k ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hM_lt.ne]
  set lam := variationMeasure volume Ω ((Eseq k).indicator 1)
  have hfin_k : ∀ L, IsCompact L → L ⊆ Ω →
      ∃ W : Opens E, L ⊆ (W : Set E) ∧ totalVariationOn volume W ((Eseq k).indicator 1) ≠ ⊤ :=
    fun _ hL hLΩ ↦ (hmin k).1.exists_opens_totalVariationOn_ne_top hL hLΩ
  rw [perimeter_def, ← variationMeasure_preimage_coe (hmin k).1.locallyIntegrableOn hfin_k hUΩ]
  calc lam (((↑) : Ω → E) ⁻¹' (U : Set E))
      ≤ ∑ x ∈ F, lam (((↑) : Ω → E) ⁻¹' ball x.val (r x)) := by
        rw [show (((↑) : Ω → E) ⁻¹' (U : Set E)) =
            ⋃ x ∈ F, ((↑) : Ω → E) ⁻¹' ball x.val (r x) by
          simp [U, preimage_iUnion]]
        exact measure_biUnion_finset_le _ _
    _ ≤ M_enn := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        let Bx : Opens E := ⟨ball x.val (r x), isOpen_ball⟩
        have hBxΩ : Bx ≤ Ω :=
          ball_subset_closedBall.trans
            ((closedBall_subset_closedBall (by linarith [hr x])).trans (hcb x))
        change lam (Subtype.val ⁻¹' (Bx : Set E)) ≤ _
        rw [variationMeasure_preimage_coe (hmin k).1.locallyIntegrableOn hfin_k hBxΩ,
          ← perimeter_def]
        have h2 := (hmin k).two_mul_perimeter_ball_le (hr x)
          ((closedBall_subset_closedBall (by linarith [hr x])).trans (hcb x))
        calc perimeter volume ⟨ball x.val (r x), isOpen_ball⟩ (Eseq k)
            ≤ 2 * perimeter volume ⟨ball x.val (r x), isOpen_ball⟩ (Eseq k) := by
              nth_rw 1 [← one_mul (perimeter volume _ _)]
              exact mul_le_mul_of_nonneg_right one_le_two zero_le
          _ ≤ perimeter volume ⊤ (ball x.val (r x)) := h2

/-- **Stability of perimeter minimality under `L¹_loc` convergence.** -/
theorem isPerimeterMinimizerOn_of_tendsto_measure_symmDiff {Ω : Opens E} {Eseq : ℕ → Set E}
    {E₀ : Set E} (hE₀ : NullMeasurableSet E₀ volume)
    (hmin : ∀ k, IsPerimeterMinimizerOn Ω (Eseq k))
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k ↦ volume ((Eseq k ∆ E₀) ∩ K)) atTop (𝓝 0)) :
    IsPerimeterMinimizerOn Ω E₀ := by
  have hloc : HasLocallyFinitePerimeterOn volume Ω E₀ := by
    refine ⟨locallyIntegrableOn_indicator_const (hE₀.mono Measure.restrict_le_self) 1,
      fun K hK hKΩ ↦ ?_⟩
    obtain ⟨U, hKU, hUΩ, M, hM⟩ :=
      exists_uniform_perimeter_bound_of_isPerimeterMinimizerOn hmin hK hKΩ
    refine ⟨U, hKU, ne_top_of_le_ne_top (b := (M : ℝ≥0∞)) ENNReal.coe_ne_top ?_⟩
    rw [← perimeter_def]
    have hlsc := perimeter_le_liminf (μ := volume) (Ω := U) (l := atTop)
      (s := fun k ↦ Eseq k ∩ Ω) (s₀ := E₀) (.of_forall fun k ↦ (hmin k).1.nullMeasurableSet_inter)
      hE₀ fun L hL hLU ↦ by
        refine (hconv L hL (hLU.trans hUΩ)).congr fun k ↦ ?_
        congr 1; ext y; simp only [mem_inter_iff, mem_symmDiff]
        by_cases hyL : y ∈ L
        · simp [hyL, hUΩ (hLU hyL)]
        · simp [hyL]
    refine hlsc.trans (liminf_le_of_frequently_le' (.of_forall fun k ↦ ?_))
    rw [perimeter_inter_eq_of_le hUΩ]
    exact hM k
  refine ⟨hloc, fun t K ht hK hKΩ hdiff V hKV hVΩ ↦ ?_⟩
  have hbound_W : ∀ W : Opens E, K ⊆ (W : Set E) → IsCompact (closure (W : Set E)) →
      closure (W : Set E) ⊆ V → perimeter volume W E₀ ≤ perimeter volume V t := by
    intro W hKW hW_cpt hWV
    obtain ⟨V₀_set, hV₀_open, hWV₀, hV₀V, hV₀_cpt⟩ :=
      exists_open_between_and_isCompact_closure hW_cpt V.isOpen hWV
    let V₀ : Opens E := ⟨V₀_set, hV₀_open⟩
    have hV₀Ω : closure (V₀ : Set E) ⊆ Ω := hV₀V.trans hVΩ
    obtain ⟨ψ, Mψ, hψ, hψ01, hψ1_int, hψ_cpt, hψV₀, _, _, hgradψ⟩ :=
      hW_cpt.exists_contDiff_cutoff_with_bounds hV₀_open hWV₀
    have hψ1 : EqOn ψ 1 (W : Set E) := fun x hxW ↦
      interior_subset (hψ1_int (subset_closure hxW))
    have hstep (k : ℕ) : perimeter volume W (Eseq k) ≤
        perimeter volume V t +
          ENNReal.ofReal Mψ * volume ((Eseq k ∆ E₀) ∩ tsupport ψ) := by
      have h1 := (hmin k).perimeter_le_add_lintegral_fderiv ht hV₀_cpt hV₀Ω
        (subset_closure.trans hWV₀) hψ hψ01 hψ1 hψ_cpt hψV₀
      refine h1.trans (add_le_add (perimeter_mono (subset_closure.trans hV₀V)) ?_)
      have hgrad_le (x : E) : ‖fderiv ℝ ψ x‖ₑ ≤ ENNReal.ofReal Mψ := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← norm_gradient_eq_norm_fderiv]
        exact hgradψ x
      calc ∫⁻ x in (V₀ : Set E), ‖fderiv ℝ ψ x‖ₑ * ((t ∆ Eseq k).indicator (1 : E → ℝ≥0∞) x)
          ≤ ∫⁻ x, (((Eseq k ∆ E₀) ∩ tsupport ψ) ∪ ((E₀ ∆ t) ∩ ((Ω : Set E) \ K))).indicator
              (fun _ ↦ ENNReal.ofReal Mψ) x := by
            refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ ?_)
            by_cases hx_supp : x ∈ tsupport ψ
            · by_cases hx_int : x ∈ interior (ψ ⁻¹' {1})
              · have hf0 : fderiv ℝ ψ x = 0 := by
                  have hconst : ψ =ᶠ[𝓝 x] 1 := by
                    filter_upwards [isOpen_interior.mem_nhds hx_int] with y hy
                    exact interior_subset hy
                  rw [hconst.fderiv_eq]; simp
                simp [hf0]
              · have hxnotK : x ∉ K := fun hxK ↦ hx_int (hψ1_int (subset_closure (hKW hxK)))
                have hxΩ : x ∈ (Ω : Set E) := hV₀Ω (subset_closure (hψV₀ hx_supp))
                by_cases hts : x ∈ t ∆ Eseq k
                · have hor :
                      x ∈ ((Eseq k ∆ E₀) ∩ tsupport ψ) ∪ ((E₀ ∆ t) ∩ ((Ω : Set E) \ K)) := by
                    by_cases h0 : x ∈ Eseq k ∆ E₀
                    · exact Or.inl ⟨h0, hx_supp⟩
                    · refine Or.inr ⟨?_, hxΩ, hxnotK⟩
                      have hiff : x ∈ Eseq k ↔ x ∈ E₀ := by
                        simp only [mem_symmDiff] at h0; tauto
                      rcases hts with ⟨hxt, hns⟩ | ⟨hxs, hnt⟩
                      · exact Or.inr ⟨hxt, mt hiff.mpr hns⟩
                      · exact Or.inl ⟨hiff.mp hxs, hnt⟩
                  rw [indicator_of_mem hts, indicator_of_mem hor, Pi.one_apply, mul_one]
                  exact hgrad_le x
                · simp [hts]
            · have hf0 : fderiv ℝ ψ x = 0 := by
                have hzero : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_supp
                rw [hzero.fderiv_eq]; simp
              simp [hf0]
        _ = ENNReal.ofReal Mψ *
              volume (((Eseq k ∆ E₀) ∩ tsupport ψ) ∪ ((E₀ ∆ t) ∩ ((Ω : Set E) \ K))) := by
            have hmeas1 := nullMeasurableSet_symmDiff_inter_of_subset
              (hmin k).1.nullMeasurableSet_inter hE₀ isClosed_closure.measurableSet
              (hψV₀.trans (subset_closure.trans hV₀Ω))
            have hmeas2 : NullMeasurableSet ((E₀ ∆ t) ∩ ((Ω : Set E) \ K)) volume :=
              (hE₀.symmDiff ht).inter (Ω.isOpen.sdiff hK.isClosed).measurableSet.nullMeasurableSet
            exact lintegral_indicator_const₀ (hmeas1.union hmeas2) _
        _ ≤ ENNReal.ofReal Mψ * volume ((Eseq k ∆ E₀) ∩ tsupport ψ) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            refine (measure_union_le _ _).trans ?_
            rw [hdiff, add_zero]
    have hlsc : perimeter volume W E₀ ≤ liminf (fun k ↦ perimeter volume W (Eseq k)) atTop := by
      have hWΩ : W ≤ Ω := subset_closure.trans (hWV.trans hVΩ)
      have h1 := perimeter_le_liminf (μ := volume) (Ω := W) (l := atTop)
        (s := fun k ↦ Eseq k ∩ Ω) (s₀ := E₀)
        (.of_forall fun k ↦ (hmin k).1.nullMeasurableSet_inter) hE₀ fun L hL hLW ↦ by
          refine (hconv L hL (hLW.trans hWΩ)).congr fun k ↦ ?_
          congr 1; ext y; simp only [mem_inter_iff, mem_symmDiff]
          by_cases hyL : y ∈ L
          · simp [hyL, hWΩ (hLW hyL)]
          · simp [hyL]
      exact h1.trans_eq (congrArg (liminf · atTop) (funext fun k ↦ perimeter_inter_eq_of_le hWΩ))
    have hlim_rhs : Tendsto (fun k ↦ perimeter volume V t +
        ENNReal.ofReal Mψ * volume ((Eseq k ∆ E₀) ∩ tsupport ψ)) atTop
        (𝓝 (perimeter volume V t)) := by
      have h0 := hconv (tsupport ψ) hψ_cpt.isCompact (hψV₀.trans (subset_closure.trans hV₀Ω))
      have hmul := (ENNReal.continuous_const_mul (a := ENNReal.ofReal Mψ)
        ENNReal.ofReal_ne_top).continuousAt.tendsto.comp h0
      simpa [Function.comp_def] using tendsto_const_nhds.add hmul
    exact hlsc.trans (liminf_le_of_le (by isBoundedDefault) (fun b hb ↦ by
      have hle : ∀ᶠ k in atTop, b ≤ perimeter volume V t +
          ENNReal.ofReal Mψ * volume ((Eseq k ∆ E₀) ∩ tsupport ψ) :=
        hb.mono fun k hk ↦ hk.trans (hstep k)
      exact ge_of_tendsto hlim_rhs hle))
  let ι :=
    {W : Opens E // K ⊆ (W : Set E) ∧ IsCompact (closure (W : Set E)) ∧ closure (W : Set E) ⊆ V}
  have hdir : Directed (· ≤ ·) (fun W : ι ↦ W.val) := by
    rintro ⟨W₁, hK1, hc1, hs1⟩ ⟨W₂, hK2, hc2, hs2⟩
    refine ⟨⟨W₁ ⊔ W₂, hK1.trans le_sup_left, ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · change IsCompact (closure ((W₁ : Set E) ∪ (W₂ : Set E)))
      rw [closure_union]; exact hc1.union hc2
    · change closure ((W₁ : Set E) ∪ (W₂ : Set E)) ⊆ V
      rw [closure_union]; exact union_subset hs1 hs2
  have hsup : (⨆ W : ι, W.val) = V := by
    apply le_antisymm
    · exact iSup_le fun W ↦ subset_closure.trans W.property.2.2
    · intro x hxV
      have hKx : IsCompact (K ∪ {x}) := hK.union isCompact_singleton
      have hKxV : K ∪ {x} ⊆ (V : Set E) := union_subset hKV (singleton_subset_iff.mpr hxV)
      obtain ⟨W_set, hW_open, hKxW, hWV, hW_cpt⟩ :=
        exists_open_between_and_isCompact_closure hKx V.isOpen hKxV
      let W : ι := ⟨⟨W_set, hW_open⟩, subset_union_left.trans hKxW, hW_cpt, hWV⟩
      exact Opens.mem_iSup.mpr ⟨W, hKxW (Or.inr rfl)⟩
  nth_rw 1 [← hsup]
  rw [perimeter_iSup hdir]
  exact iSup_le fun W ↦ hbound_W W.val W.property.1 W.property.2.1 W.property.2.2

/-- **Upper semicontinuity of perimeter for `L¹_loc`-convergent perimeter minimizers**:
if `W ⊂⊂ V ⊂⊂ Ω`, then `limsup P(E_k; W) ≤ P(E₀; V)`. -/
theorem limsup_perimeter_le_of_tendsto_measure_symmDiff {Ω W V : Opens E} {Eseq : ℕ → Set E}
    {E₀ : Set E} (hE₀ : NullMeasurableSet E₀ volume)
    (hmin : ∀ k, IsPerimeterMinimizerOn Ω (Eseq k))
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k ↦ volume ((Eseq k ∆ E₀) ∩ K)) atTop (𝓝 0))
    (hW_cpt : IsCompact (closure (W : Set E))) (hWV : closure (W : Set E) ⊆ V)
    (hV_cpt : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω) :
    limsup (fun k ↦ perimeter volume W (Eseq k)) atTop ≤ perimeter volume V E₀ := by
  obtain ⟨ψ, Mψ, hψ, hψ01, hψ1_int, hψ_cpt, hψV, _, _, hgradψ⟩ :=
    hW_cpt.exists_contDiff_cutoff_with_bounds V.isOpen hWV
  have hψ1 : EqOn ψ 1 (W : Set E) := fun x hxW ↦ interior_subset (hψ1_int (subset_closure hxW))
  have hstep (k : ℕ) : perimeter volume W (Eseq k) ≤
      perimeter volume V E₀ + ENNReal.ofReal Mψ * volume ((Eseq k ∆ E₀) ∩ tsupport ψ) := by
    have h1 := (hmin k).perimeter_le_add_lintegral_fderiv hE₀ hV_cpt hVΩ
      (subset_closure.trans hWV) hψ hψ01 hψ1 hψ_cpt hψV
    refine h1.trans (add_le_add le_rfl ?_)
    have hgrad_le (x : E) : ‖fderiv ℝ ψ x‖ₑ ≤ ENNReal.ofReal Mψ := by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← norm_gradient_eq_norm_fderiv]
      exact hgradψ x
    calc ∫⁻ x in (V : Set E), ‖fderiv ℝ ψ x‖ₑ * ((E₀ ∆ Eseq k).indicator (1 : E → ℝ≥0∞) x)
        ≤ ∫⁻ x, ((Eseq k ∆ E₀) ∩ tsupport ψ).indicator (fun _ ↦ ENNReal.ofReal Mψ) x := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ ?_)
          by_cases hx_supp : x ∈ tsupport ψ
          · by_cases hts : x ∈ E₀ ∆ Eseq k
            · have hmem : x ∈ (Eseq k ∆ E₀) ∩ tsupport ψ :=
                ⟨symmDiff_comm E₀ (Eseq k) ▸ hts, hx_supp⟩
              rw [indicator_of_mem hts, indicator_of_mem hmem, Pi.one_apply, mul_one]
              exact hgrad_le x
            · simp [hts]
          · have hf0 : fderiv ℝ ψ x = 0 := by
              have hzero : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_supp
              rw [hzero.fderiv_eq]; simp
            simp [hf0]
      _ = ENNReal.ofReal Mψ * volume ((Eseq k ∆ E₀) ∩ tsupport ψ) := by
          have hmeas := nullMeasurableSet_symmDiff_inter_of_subset
            (hmin k).1.nullMeasurableSet_inter hE₀ isClosed_closure.measurableSet
            (hψV.trans (subset_closure.trans hVΩ))
          exact lintegral_indicator_const₀ hmeas _
  have hlim_rhs : Tendsto (fun k ↦ perimeter volume V E₀ +
      ENNReal.ofReal Mψ * volume ((Eseq k ∆ E₀) ∩ tsupport ψ)) atTop
      (𝓝 (perimeter volume V E₀)) := by
    have h0 := hconv (tsupport ψ) hψ_cpt.isCompact (hψV.trans (subset_closure.trans hVΩ))
    have hmul := (ENNReal.continuous_const_mul (a := ENNReal.ofReal Mψ)
      ENNReal.ofReal_ne_top).continuousAt.tendsto.comp h0
    simpa [Function.comp_def] using tendsto_const_nhds.add hmul
  exact (limsup_le_limsup (.of_forall hstep)).trans_eq hlim_rhs.limsup_eq

/-- **Convergence of ball perimeters at every continuity radius**: if `E_k → E₀` locally in measure
on `Ω` where `E_k` are perimeter minimizers, then at every `r > 0` with `closedBall x₀ r ⊆ Ω`
where `ρ ↦ P(E₀; ball x₀ ρ)` is continuous (hence for all but countably many `r`),
`P(E_k; ball x₀ r) → P(E₀; ball x₀ r)`. -/
theorem tendsto_perimeter_ball_of_continuousAt {Ω : Opens E} {Eseq : ℕ → Set E}
    {E₀ : Set E} (hE₀ : NullMeasurableSet E₀ volume)
    (hmin : ∀ k, IsPerimeterMinimizerOn Ω (Eseq k))
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k ↦ volume ((Eseq k ∆ E₀) ∩ K)) atTop (𝓝 0))
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hR : closedBall x₀ r ⊆ Ω)
    (hcont : ContinuousAt (fun ρ : ℝ ↦ perimeter volume ⟨ball x₀ ρ, isOpen_ball⟩ E₀) r) :
    Tendsto (fun k ↦ perimeter volume ⟨ball x₀ r, isOpen_ball⟩ (Eseq k)) atTop
      (𝓝 (perimeter volume ⟨ball x₀ r, isOpen_ball⟩ E₀)) := by
  have hlsc : perimeter volume ⟨ball x₀ r, isOpen_ball⟩ E₀ ≤
      liminf (fun k ↦ perimeter volume ⟨ball x₀ r, isOpen_ball⟩ (Eseq k)) atTop := by
    have hBΩ : (⟨ball x₀ r, isOpen_ball⟩ : Opens E) ≤ Ω := ball_subset_closedBall.trans hR
    have h1 := perimeter_le_liminf (μ := volume) (Ω := ⟨ball x₀ r, isOpen_ball⟩) (l := atTop)
      (s := fun k ↦ Eseq k ∩ Ω) (s₀ := E₀) (.of_forall fun k ↦ (hmin k).1.nullMeasurableSet_inter)
      hE₀ fun L hL hLB ↦ by
        refine (hconv L hL (hLB.trans hBΩ)).congr fun k ↦ ?_
        congr 1; ext y; simp only [mem_inter_iff, mem_symmDiff]
        by_cases hyL : y ∈ L
        · simp [hyL, hBΩ (hLB hyL)]
        · simp [hyL]
    exact h1.trans_eq (congrArg (liminf · atTop) (funext fun k ↦ perimeter_inter_eq_of_le hBΩ))
  have husc : limsup (fun k ↦ perimeter volume ⟨ball x₀ r, isOpen_ball⟩ (Eseq k)) atTop ≤
      perimeter volume ⟨ball x₀ r, isOpen_ball⟩ E₀ := by
    obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_closedBall x₀ r).exists_cthickening_subset_open Ω.isOpen hR
    rw [cthickening_closedBall hδ.le hr.le] at hδΩ
    have hshift : Tendsto (fun ρ : ℝ ↦ perimeter volume ⟨ball x₀ ρ, isOpen_ball⟩ E₀)
        (𝓝[>] r) (𝓝 (perimeter volume ⟨ball x₀ r, isOpen_ball⟩ E₀)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hshift ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_left r hδ)] with ρ hρ
    have hW_cpt : IsCompact (closure (ball x₀ r)) :=
      (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
    have hV_cpt : IsCompact (closure (ball x₀ ρ)) :=
      (isCompact_closedBall x₀ ρ).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
    exact limsup_perimeter_le_of_tendsto_measure_symmDiff hE₀ hmin hconv hW_cpt
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ.1)) hV_cpt
      (closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall hρ.2.le).trans hδΩ))
  exact tendsto_of_le_liminf_of_limsup_le hlsc husc

/-- **Compactness theorem for perimeter minimizers**: every sequence of perimeter minimizers on `Ω`
admits a subsequence converging locally in measure on `Ω` to a measurable perimeter minimizer `E₀`
on `Ω`. -/
theorem exists_subseq_isPerimeterMinimizerOn_of_isPerimeterMinimizerOn {Ω : Opens E}
    {Eseq : ℕ → Set E} (hmin : ∀ k, IsPerimeterMinimizerOn Ω (Eseq k)) :
    ∃ (E₀ : Set E), MeasurableSet E₀ ∧ IsPerimeterMinimizerOn Ω E₀ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ K, IsCompact K → K ⊆ Ω →
          Tendsto (fun j ↦ volume ((Eseq (φ j) ∆ E₀) ∩ K)) atTop (𝓝 0) := by
  have hmeas (k : ℕ) : NullMeasurableSet (Eseq k ∩ Ω) volume :=
    (hmin k).1.nullMeasurableSet_inter
  have hP : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ U ≤ Ω ∧ ∃ M : ℝ≥0,
      ∀ k, perimeter volume U (Eseq k ∩ Ω) ≤ M := fun K hK hKΩ ↦ by
    obtain ⟨U, hKU, hUΩ, M, hM⟩ :=
      exists_uniform_perimeter_bound_of_isPerimeterMinimizerOn hmin hK hKΩ
    exact ⟨U, hKU, hUΩ, M, fun k ↦ (perimeter_inter_eq_of_le hUΩ).trans_le (hM k)⟩
  obtain ⟨E₀, hE₀_meas, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_measure_symmDiff_inter_of_perimeter_le hmeas hP
  have hlim' : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun j ↦ volume ((Eseq (φ j) ∆ E₀) ∩ K)) atTop (𝓝 0) := fun K hK hKΩ ↦ by
    refine (hlim K hK hKΩ).congr fun j ↦ ?_
    congr 1; ext y; simp only [mem_inter_iff, mem_symmDiff]
    by_cases hyK : y ∈ K
    · simp [hyK, hKΩ hyK]
    · simp [hyK]
  exact ⟨E₀, hE₀_meas,
    isPerimeterMinimizerOn_of_tendsto_measure_symmDiff hE₀_meas.nullMeasurableSet
      (fun j ↦ hmin (φ j)) hlim', φ, hφ, hlim'⟩

end Compactness

end TauCeti
