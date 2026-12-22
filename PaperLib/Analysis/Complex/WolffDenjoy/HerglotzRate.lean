/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WolffDenjoy.ConformalChart
public import PaperLib.Probability.FreeConvolution.NevanlinnaMeasure

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# General Nevanlinna Lifts and the Cruz-Zamorano–Zarvalis UHP Herglotz Criterion

Builds on `PaperLib.Analysis.Complex.WolffDenjoy.ConformalChart` and
`PaperLib.Probability.FreeConvolution.NevanlinnaMeasure` to develop:

1. **General Nevanlinna measure lift** (`Complex.sigmaFinite_of_integrable_inv_one_add_sq`,
   `Complex.nevanlinna_withDensity_eq`, `Complex.existsUnique_nevanlinna_of_pick_infinite`):
   extends `ProbabilityTheory.existsUnique_nevanlinna_of_pick` to Borel measures `ν` on `ℝ` with
   `Integrable (fun t ↦ (1 + t ^ 2)⁻¹) ν` via
   `ν = ρ.withDensity (fun t ↦ ENNReal.ofReal (1 + t ^ 2))`.
2. **Nevanlinna slope extraction, sector orbits, and distance–height comparison**:
   `Complex.uhp_exists_nevanlinna_of_tendsto_slope`,
   `Complex.uhp_tendsto_cobounded_iterate_of_tendsto_slope`,
   `Complex.uhp_im_eq_of_nevanlinna`, `Complex.uhp_mul_im_le_im`,
   `Complex.uhp_abs_dist_sub_log_im_le`, `Complex.uhp_orbit_im_ratio_tendsto`.
3. **Cruz-Zamorano–Zarvalis UHP Herglotz Criterion** (`Complex.uhp_extremalRate_iff_integrable_log`,
   `Complex.uhp_hasExtremalHyperbolicRateOn_iff_integrable_log`):
   equivalence between the extremal hyperbolic rate on `{w : ℂ | 0 < w.im}` and logarithmic
   integrability `Integrable (fun t ↦ Real.log (1 + |t|)) μ`, proved via Tonelli
   (`lintegral_tsum`) and sharp two-sided bounds on `∑' n, (1 + t ^ 2) / |t - w_n| ^ 2`.

## Main declarations

- `Complex.sigmaFinite_of_integrable_inv_one_add_sq`, `Complex.nevanlinna_withDensity_eq`,
  `Complex.existsUnique_nevanlinna_of_pick_infinite`.
- `Complex.uhp_exists_nevanlinna_of_tendsto_slope`, `Complex.uhp_im_eq_of_nevanlinna`,
  `Complex.uhp_mul_im_le_im`, `Complex.uhp_tendsto_cobounded_iterate_of_tendsto_slope`,
  `Complex.uhp_abs_dist_sub_log_im_le`, `Complex.uhp_orbit_im_ratio_tendsto`.
- `Complex.sum_range_pow_le`, `Complex.nat_find_pow_gt_le`,
  `Complex.integrable_log_one_add_abs_iff_lintegral`,
  `Complex.uhp_extremalRate_iff_integrable_log`,
  `Complex.uhp_hasExtremalHyperbolicRateOn_iff_integrable_log`.

## References

* Rahim Kargar, *Characterizations of extremal hyperbolic rates via Herglotz measures and
  Koenigs linearization*, arXiv:2608.18781 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal UpperHalfPlane

namespace Complex

/-! ### Section 1: General Nevanlinna Measure Lift -/

section NevanlinnaLift

private lemma nevanlinnaKernel_mul_inv_one_add_sq {w : ℂ} (hw : 0 < w.im) (t : ℝ) :
    ((1 + t ^ 2 : ℝ)⁻¹ : ℝ) • TauCeti.nevanlinnaKernel w t =
      ((t : ℂ) - w)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2) := by
  have htw : (t : ℂ) - w ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have ht2 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have ht2C : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast ht2
  rw [TauCeti.nevanlinnaKernel_def, Complex.real_smul]
  push_cast
  field_simp [htw, ht2C]
  ring

private lemma one_add_sq_smul_kernel {w : ℂ} (hw : 0 < w.im) (t : ℝ) :
    (1 + t ^ 2 : ℝ) • (((t : ℂ) - w)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) =
      TauCeti.nevanlinnaKernel w t := by
  rw [← nevanlinnaKernel_mul_inv_one_add_sq hw t, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

/-- Every Borel measure `ν` on `ℝ` satisfying `Integrable (fun t ↦ (1 + t ^ 2)⁻¹) ν` is
`σ`-finite, witnessed by the compact intervals `Icc (-n) n`. -/
theorem sigmaFinite_of_integrable_inv_one_add_sq {ν : Measure ℝ}
    (hν : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ν) : SigmaFinite ν := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Icc (-(n : ℝ)) (n : ℝ)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have hc : (0 : ℝ) < (1 + (n : ℝ) ^ 2)⁻¹ := by positivity
      have hc_enn : ENNReal.ofReal (1 + (n : ℝ) ^ 2)⁻¹ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
      have hmul : ENNReal.ofReal (1 + (n : ℝ) ^ 2)⁻¹ * ν (Icc (-(n : ℝ)) (n : ℝ)) < ⊤ := by
        calc ENNReal.ofReal (1 + (n : ℝ) ^ 2)⁻¹ * ν (Icc (-(n : ℝ)) (n : ℝ))
            = ∫⁻ _ in Icc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (1 + (n : ℝ) ^ 2)⁻¹ ∂ν := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ t in Icc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (1 + t ^ 2)⁻¹ ∂ν := by
              refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
              refine inv_anti₀ (by positivity) ?_
              have htsq : t ^ 2 ≤ (n : ℝ) ^ 2 := by
                rw [← sq_abs t]
                exact (sq_le_sq₀ (abs_nonneg t) (Nat.cast_nonneg n)).mpr (abs_le.mpr ht)
              linarith
          _ ≤ ∫⁻ t, ENNReal.ofReal (1 + t ^ 2)⁻¹ ∂ν := setLIntegral_le_lintegral _ _
          _ < ⊤ := by
              have hf := hν.hasFiniteIntegral
              rw [hasFiniteIntegral_iff_eNorm] at hf
              have hcongr : (fun t : ℝ ↦ ENNReal.ofReal (1 + t ^ 2)⁻¹) =
                  fun t : ℝ ↦ ‖(1 + t ^ 2)⁻¹‖ₑ := by
                ext t; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity)]
              rwa [hcongr]
      exact (ENNReal.mul_lt_top_iff.mp hmul).elim (fun h ↦ h.2)
        (fun h ↦ h.elim (fun h0 ↦ absurd h0 hc_enn) (fun h0 ↦ by simp [h0]))
    spanning := by
      ext t
      simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact ⟨n, neg_le_of_abs_le hn, le_of_abs_le hn⟩
  }⟩⟩

/-- Density conversion between a finite Nevanlinna measure `ρ` and its possibly infinite lift
`ν = ρ.withDensity (fun t ↦ ENNReal.ofReal (1 + t ^ 2))`. -/
theorem nevanlinna_withDensity_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {w : ℂ} (hw : 0 < w.im) :
    let ν : Measure ℝ := ρ.withDensity (fun t : ℝ ↦ ENNReal.ofReal (1 + t ^ 2))
    Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ν ∧
      ∫ t : ℝ, (((t : ℂ) - w)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂ν =
        ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂ρ := by
  intro ν
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (1 + t ^ 2)) := by fun_prop
  have hlt : ∀ᵐ t ∂ρ, ENNReal.ofReal (1 + t ^ 2) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · rw [integrable_withDensity_iff hm hlt]
    refine (integrable_const (1 : ℝ)).congr (ae_of_all _ fun t ↦ ?_)
    change (1 : ℝ) = (1 + t ^ 2)⁻¹ * (ENNReal.ofReal (1 + t ^ 2)).toReal
    rw [ENNReal.toReal_ofReal (by positivity), inv_mul_cancel₀ (by positivity)]
  · rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change (ENNReal.ofReal (1 + t ^ 2)).toReal •
      (((t : ℂ) - w)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) = TauCeti.nevanlinnaKernel w t
    rw [ENNReal.toReal_ofReal (by positivity), one_add_sq_smul_kernel hw t]

/-- **Unique general Nevanlinna representation of a Pick function**: for every holomorphic function
`F` on `{w : ℂ | 0 < w.im}` with `0 ≤ (F w).im`, there exists a unique triple `(a, b, ν)` with
`a : ℝ`, `0 ≤ b`, and a Borel measure `ν` on `ℝ` satisfying `Integrable (fun t ↦ (1 + t ^ 2)⁻¹) ν`
such that `F w = a + b * w + ∫ t, ((t - w)⁻¹ - t / (1 + t ^ 2)) ∂ν` on `{w | 0 < w.im}`. -/
theorem existsUnique_nevanlinna_of_pick_infinite {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.im})
    (him : ∀ w ∈ {w : ℂ | 0 < w.im}, 0 ≤ (F w).im) :
    ∃! p : ℝ × {b : ℝ // 0 ≤ b} × Measure ℝ,
      Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) p.2.2 ∧
      ∀ w ∈ {w : ℂ | 0 < w.im},
        F w = (p.1 : ℂ) + (p.2.1.val : ℂ) * w +
          ∫ t : ℝ, (((t : ℂ) - w)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂p.2.2 := by
  obtain ⟨a, b, ρ, hb, hρ, _, _, hrep⟩ := ProbabilityTheory.exists_nevanlinna_of_pick hF him
  let _ := hρ
  let ν : Measure ℝ := ρ.withDensity (fun t : ℝ ↦ ENNReal.ofReal (1 + t ^ 2))
  have hν_int : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) ν :=
    (nevanlinna_withDensity_eq ρ (show (0 : ℝ) < I.im by simp)).1
  have hν_rep : ∀ w ∈ {w : ℂ | 0 < w.im},
      F w = (a : ℂ) + (b : ℂ) * w +
        ∫ t : ℝ, (((t : ℂ) - w)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂ν := fun w hw ↦ by
    rw [(nevanlinna_withDensity_eq ρ hw).2]; exact hrep w hw
  refine ⟨⟨a, ⟨b, hb⟩, ν⟩, ⟨hν_int, hν_rep⟩, ?_⟩
  rintro ⟨a', ⟨b', hb'⟩, ν'⟩ ⟨hν'_int, hν'_rep⟩
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 + t ^ 2)⁻¹
  have hg_meas : Measurable g := by fun_prop
  have hg_lt : ∀ᵐ t ∂ν', g t < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hg_ne0 : ∀ᵐ t ∂ν', g t ≠ 0 := ae_of_all _ fun t ↦
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hg_ne_top : ∀ᵐ t ∂ν', g t ≠ ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top
  let ρ' : Measure ℝ := ν'.withDensity g
  have hρ'_fin : IsFiniteMeasure ρ' := isFiniteMeasure_withDensity <| by
    have hf := hν'_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hf
    have hcongr : (fun t : ℝ ↦ g t) = fun t : ℝ ↦ ‖(1 + t ^ 2)⁻¹‖ₑ := by
      ext t; dsimp only [g]; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity)]
    rw [hcongr]
    exact hf.ne
  have hρ'_rep : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet,
      F w = (a' : ℂ) + (b' : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂ρ' := fun w hw ↦ by
    have hint := integral_withDensity_eq_integral_toReal_smul hg_meas hg_lt
      (fun t : ℝ ↦ TauCeti.nevanlinnaKernel w t) (μ := ν')
    have hcongr : ∫ t : ℝ, (g t).toReal • TauCeti.nevanlinnaKernel w t ∂ν' =
        ∫ t : ℝ, (((t : ℂ) - w)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂ν' := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      change (ENNReal.ofReal (1 + t ^ 2)⁻¹).toReal • TauCeti.nevanlinnaKernel w t =
        ((t : ℂ) - w)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)
      rw [ENNReal.toReal_ofReal (by positivity), nevanlinnaKernel_mul_inv_one_add_sq hw t]
    rw [hint, hcongr]
    exact hν'_rep w hw
  have := hρ'_fin
  obtain ⟨rfl, hbeq, hρ_eq⟩ := ProbabilityTheory.nevanlinna_unique_of_eq hρ'_rep hrep
  have hinv_eq : (fun t : ℝ ↦ (g t)⁻¹) = fun t : ℝ ↦ ENNReal.ofReal (1 + t ^ 2) := by
    ext t
    dsimp only [g]
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]
  have hν'_eq : ν' = ν := by
    calc ν' = ρ'.withDensity (fun t : ℝ ↦ (g t)⁻¹) :=
          (withDensity_inv_same hg_meas hg_ne0 hg_ne_top).symm
      _ = ν := by rw [hinv_eq, hρ_eq]
  exact Prod.ext rfl (Prod.ext (Subtype.ext hbeq) hν'_eq)

end NevanlinnaLift

/-! ### Section 2: Nevanlinna Slope Extraction, Sector Orbits, and Distance Comparison -/

section UhpOrbitGeometry

/-- Sequence `((n + 1 : ℝ) : ℂ) * I` converges to `cobounded ℂ ⊓ 𝓟 (uhpSector c)` (`c > 0`). -/
theorem tendsto_nat_add_one_mul_I_uhpSector (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * I) atTop (cobounded ℂ ⊓ 𝓟 (uhpSector c)) := by
  refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_, tendsto_principal.mpr ?_⟩
  · have hnorm : ∀ n : ℕ, ‖((n + 1 : ℝ) : ℂ) * I‖ = (n : ℝ) + 1 := fun n ↦ by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
    simpa only [hnorm] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  · refine Eventually.of_forall fun n ↦ ?_
    rw [mem_uhpSector_iff]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simpa [hn] using mul_pos hc hn

/-- Any holomorphic self-map `f` of `{w : ℂ | 0 < w.im}` with `1 < lam` and non-tangential
boundary slope `f w / w → lam` along `cobounded ℂ ⊓ 𝓟 (uhpSector c)` admits a finite-measure
Nevanlinna representation with linear coefficient `lam`. -/
theorem uhp_exists_nevanlinna_of_tendsto_slope {f : ℂ → ℂ} {lam : ℝ}
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ))) :
    ∃ (a : ℝ) (μ : Measure ℝ), IsFiniteMeasure μ ∧
      ∀ w : ℂ, 0 < w.im →
        f w = (a : ℂ) + (lam : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ := by
  obtain ⟨a, b, μ, _, hμ, _, hlim_b, hrep⟩ := ProbabilityTheory.exists_nevanlinna_of_pick hf_diff
    fun w hw ↦ (hf_maps hw).le
  have hb_sub : Tendsto (fun n : ℕ ↦ f (((n + 1 : ℝ) : ℂ) * I) / (((n + 1 : ℝ) : ℂ) * I))
      atTop (𝓝 (b : ℂ)) :=
    hlim_b.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlam_sub : Tendsto (fun n : ℕ ↦ f (((n + 1 : ℝ) : ℂ) * I) / (((n + 1 : ℝ) : ℂ) * I))
      atTop (𝓝 (lam : ℂ)) :=
    (hslope 1 one_pos).comp (tendsto_nat_add_one_mul_I_uhpSector 1 one_pos)
  have hb_eq : b = lam := by exact_mod_cast tendsto_nhds_unique hb_sub hlam_sub
  subst hb_eq
  exact ⟨a, μ, hμ, fun w hw ↦ hrep w hw⟩

/-- Integrability of `(1 + t ^ 2) / normSq (t - w)` against a finite Borel measure on `ℝ`. -/
theorem integrable_one_add_sq_div_normSq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2) / Complex.normSq ((t : ℂ) - w)) μ := by
  have hint := (Complex.imCLM.integrable_comp (TauCeti.integrable_nevanlinnaKernel hw μ)).const_mul
    w.im⁻¹
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  change w.im⁻¹ * (TauCeti.nevanlinnaKernel w t).im =
    (1 + t ^ 2) / Complex.normSq ((t : ℂ) - w)
  rw [TauCeti.nevanlinnaKernel_im]
  field_simp [hw.ne']

/-- Exact imaginary-part identity from a Nevanlinna representation with linear slope `lam`. -/
theorem uhp_im_eq_of_nevanlinna {f : ℂ → ℂ} {lam a : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ]
    (hf_rep : ∀ w : ℂ, 0 < w.im →
      f w = (a : ℂ) + (lam : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ)
    {w : ℂ} (hw : 0 < w.im) :
    (f w).im = lam * w.im + w.im * ∫ t : ℝ, (1 + t ^ 2) / Complex.normSq ((t : ℂ) - w) ∂μ := by
  have hint := TauCeti.integrable_nevanlinnaKernel hw μ
  have hswap : (∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ).im =
      ∫ t : ℝ, (TauCeti.nevanlinnaKernel w t).im ∂μ := by
    simpa using (Complex.imCLM.integral_comp_comm hint).symm
  have him := congrArg Complex.im (hf_rep w hw)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
    add_zero, zero_add] at him
  rw [him, hswap, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [TauCeti.nevanlinnaKernel_im, mul_div_assoc']

/-- Julia-type height lower bound `lam * w.im ≤ (f w).im` from a Nevanlinna representation. -/
theorem uhp_mul_im_le_im {f : ℂ → ℂ} {lam a : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hf_rep : ∀ w : ℂ, 0 < w.im →
      f w = (a : ℂ) + (lam : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ)
    {w : ℂ} (hw : 0 < w.im) : lam * w.im ≤ (f w).im := by
  rw [uhp_im_eq_of_nevanlinna hf_rep hw]
  have hint_nn : 0 ≤ ∫ t : ℝ, (1 + t ^ 2) / Complex.normSq ((t : ℂ) - w) ∂μ :=
    integral_nonneg fun t ↦ div_nonneg (by positivity) (Complex.normSq_nonneg _)
  linarith [mul_nonneg hw.le hint_nn]

/-- Every forward orbit of `f` on `{w : ℂ | 0 < w.im}` diverges to `cobounded ℂ` when `1 < lam`
and `f w / w → lam` in every upper half-plane sector. -/
theorem uhp_tendsto_cobounded_iterate_of_tendsto_slope {f : ℂ → ℂ} {lam : ℝ}
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hlam : 1 < lam)
    (hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ)))
    {w : ℂ} (hw : 0 < w.im) :
    Tendsto (fun n : ℕ ↦ f^[n] w) atTop (cobounded ℂ) := by
  obtain ⟨_, μ, hμ, hf_rep⟩ := uhp_exists_nevanlinna_of_tendsto_slope hf_diff hf_maps hslope
  have him_ge : ∀ n : ℕ, lam ^ n * w.im ≤ (f^[n] w).im := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc lam ^ (n + 1) * w.im = lam * (lam ^ n * w.im) := by ring
        _ ≤ lam * (f^[n] w).im := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ (f (f^[n] w)).im := uhp_mul_im_le_im hf_rep (hf_maps.iterate n hw)
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun n ↦ (him_ge n).trans ?_)
    ((tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const hw)
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

/-- Uniform comparison `|dist W w₁ - Real.log W.im| ≤ K` for `W ∈ uhpSector C₀` with
`y_min ≤ W.im`. -/
theorem uhp_abs_dist_sub_log_im_le {C₀ y_min : ℝ} (hy : 0 < y_min) (w₁ : ℍ) :
    ∃ K : ℝ, ∀ W : ℍ, (W : ℂ) ∈ uhpSector C₀ → y_min ≤ W.im →
      |dist W w₁ - Real.log W.im| ≤ K := by
  let I_uhp : ℍ := ⟨I, by simp⟩
  refine ⟨C₀ + 2 * max (-Real.log y_min) 0 + dist I_uhp w₁, fun W hW_sec hW_im ↦ ?_⟩
  have hV_im : 0 < (((W.im : ℝ) : ℂ) * I).im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
      mul_zero, add_zero]
    exact W.im_pos
  let V : ℍ := ⟨((W.im : ℝ) : ℂ) * I, hV_im⟩
  have hre_eq : V.re = I_uhp.re := by
    change (((W.im : ℝ) : ℂ) * I).re = I.re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      zero_mul, sub_zero]
  have him_V : V.im = W.im := by
    change (((W.im : ℝ) : ℂ) * I).im = W.im
    rw [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
      mul_zero, add_zero]
  have him_I : I_uhp.im = 1 := by change I.im = 1; simp
  have hVI : dist V I_uhp = |Real.log W.im| := by
    rw [UpperHalfPlane.dist_of_re_eq hre_eq, Real.dist_eq, him_V, him_I, Real.log_one, sub_zero]
  have hWV : dist W V ≤ C₀ := by
    have h1 := UpperHalfPlane.dist_le_dist_coe_div_sqrt W V
    have hcoe : dist (W : ℂ) (V : ℂ) = |W.re| := by
      have hsub : (W : ℂ) - (V : ℂ) = (W.re : ℂ) := by
        apply Complex.ext
        · change W.re - (((W.im : ℝ) : ℂ) * I).re = W.re; simp
        · change W.im - (((W.im : ℝ) : ℂ) * I).im = 0; simp
      rw [Complex.dist_eq, hsub, Complex.norm_real, Real.norm_eq_abs]
    have hsqrt : √(W.im * V.im) = W.im := by rw [him_V, ← sq, Real.sqrt_sq W.im_pos.le]
    rw [hcoe, hsqrt] at h1
    have hsec := mem_uhpSector_iff.mp hW_sec
    rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re] at hsec
    exact h1.trans ((div_le_iff₀ W.im_pos).mpr hsec.2.le)
  have hlog_err : |Real.log W.im| - Real.log W.im ≤ 2 * max (-Real.log y_min) 0 := by
    rcases le_or_gt 1 W.im with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1), sub_self]; positivity
    · rw [abs_of_neg (Real.log_neg W.im_pos h1)]
      have hle : Real.log y_min ≤ Real.log W.im := Real.log_le_log hy hW_im
      linarith [le_max_left (-Real.log y_min) 0]
  have hlog_nn : 0 ≤ |Real.log W.im| - Real.log W.im := sub_nonneg.mpr (le_abs_self _)
  have htri1 : dist W w₁ ≤ dist W V + dist V I_uhp + dist I_uhp w₁ :=
    (dist_triangle W I_uhp w₁).trans (add_le_add (dist_triangle W V I_uhp) le_rfl)
  have htri2 : dist V I_uhp ≤ dist W V + dist W w₁ + dist I_uhp w₁ := by
    have ha := dist_triangle V W I_uhp
    have hb := dist_triangle W w₁ I_uhp
    rw [dist_comm V W] at ha
    rw [dist_comm w₁ I_uhp] at hb
    linarith
  rw [hVI] at htri1 htri2
  rw [abs_le]
  constructor <;> linarith

/-- Along any orbit `(w n)` inside `uhpSector C₀` tending to `cobounded ℂ`, the height ratio
`(w (n + 1)).im / (w n).im` converges to `lam`. -/
theorem uhp_orbit_im_ratio_tendsto {lam C₀ : ℝ} {f : ℂ → ℂ} {w : ℕ → ℍ}
    (hf_w : ∀ n : ℕ, (w (n + 1) : ℂ) = f (w n : ℂ))
    (hsec : ∀ n : ℕ, (w n : ℂ) ∈ uhpSector C₀)
    (htend : Tendsto (fun n : ℕ ↦ (w n : ℂ)) atTop (cobounded ℂ))
    (hslope : ∀ c > 0, Tendsto (fun z ↦ f z / z) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ))) :
    Tendsto (fun n : ℕ ↦ (w (n + 1)).im / (w n).im) atTop (𝓝 lam) := by
  have hC₀ : 0 < C₀ := by
    have hw0 := mem_uhpSector_iff.mp (hsec 0)
    rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re] at hw0
    nlinarith [abs_nonneg (w 0).re, hw0.1, hw0.2]
  have hfilt : Tendsto (fun n : ℕ ↦ (w n : ℂ)) atTop (cobounded ℂ ⊓ 𝓟 (uhpSector C₀)) :=
    tendsto_inf.mpr ⟨htend, tendsto_principal.mpr (Eventually.of_forall hsec)⟩
  have hf_ratio : Tendsto (fun n : ℕ ↦ f (w n : ℂ) / (w n : ℂ)) atTop (𝓝 (lam : ℂ)) :=
    (hslope C₀ hC₀).comp hfilt
  have hre : Tendsto (fun n : ℕ ↦ (f (w n : ℂ) / (w n : ℂ)).re) atTop (𝓝 lam) :=
    ((Complex.continuous_re.tendsto (lam : ℂ)).comp hf_ratio).congr (fun _ ↦ rfl)
  have him : Tendsto (fun n : ℕ ↦ (f (w n : ℂ) / (w n : ℂ)).im) atTop (𝓝 0) :=
    ((Complex.continuous_im.tendsto (lam : ℂ)).comp hf_ratio).congr (fun _ ↦ rfl)
  have hprod : Tendsto (fun n : ℕ ↦ (f (w n : ℂ) / (w n : ℂ)).im * ((w n).re / (w n).im))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
      (by simpa using him.norm.mul_const C₀)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (w n).im_pos]
    have hsec_n := mem_uhpSector_iff.mp (hsec n)
    rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re] at hsec_n
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (w n).im_pos).mpr hsec_n.2.le) (abs_nonneg _)
  have hsum := hre.add hprod
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  have hw_ne : (w n : ℂ) ≠ 0 := fun h ↦ by
    have h0 := (w n).im_pos; rw [← UpperHalfPlane.coe_im, h, Complex.zero_im] at h0
    exact lt_irrefl 0 h0
  have him_eq : f (w n : ℂ) = (f (w n : ℂ) / (w n : ℂ)) * (w n : ℂ) :=
    (div_mul_cancel₀ _ hw_ne).symm
  have hcongr := congrArg Complex.im him_eq
  rw [← hf_w n, Complex.mul_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_re] at hcongr
  rw [hcongr, ← hf_w n]
  field_simp [(w n).im_pos.ne']

end UhpOrbitGeometry

/-! ### Section 3: Cruz-Zamorano–Zarvalis UHP Herglotz Criterion -/

section UhpHerglotzCriterion

/-- Finite geometric-sum upper bound `∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹` for `0 ≤ r < 1`. -/
theorem sum_range_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹ := by
  calc ∑ i ∈ Finset.range n, r ^ i
      = (r ^ n - 1) / (r - 1) := geom_sum_eq hr1.ne n
    _ = (1 - r ^ n) / (1 - r) := by rw [← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n])
        (sub_pos.mpr hr1).le
    _ = (1 - r)⁻¹ := one_div _

/-- Logarithmic threshold count bound: if `y₀ * lam ^ k ≤ R` for all `k < k₀` with `0 < y₀`,
`1 < lam`, and `0 ≤ R`, then
`(k₀ : ℝ) ≤ (1 + |log y₀| / log lam + (log lam)⁻¹) * (1 + log (1 + R))`. -/
theorem nat_find_pow_gt_le {y₀ lam R : ℝ} (hy₀ : 0 < y₀) (hlam : 1 < lam) (hR : 0 ≤ R)
    (k₀ : ℕ) (hk₀ : ∀ k < k₀, y₀ * lam ^ k ≤ R) :
    (k₀ : ℝ) ≤ (1 + |Real.log y₀| / Real.log lam + (Real.log lam)⁻¹) *
      (1 + Real.log (1 + R)) := by
  set K₁ : ℝ := 1 + |Real.log y₀| / Real.log lam + (Real.log lam)⁻¹
  have hlog_lam : 0 < Real.log lam := Real.log_pos hlam
  have hlog_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
  · rw [Nat.cast_zero]; exact mul_nonneg (by positivity) (by linarith)
  · have hprev : y₀ * lam ^ (k₀ - 1) ≤ R := hk₀ (k₀ - 1) (Nat.pred_lt hpos.ne')
    have hR_pos : 0 < R := lt_of_lt_of_le (mul_pos hy₀ (pow_pos (by linarith) _)) hprev
    have hpow : lam ^ (k₀ - 1) ≤ R / y₀ := (le_div_iff₀ hy₀).mpr (by linarith)
    have hlog_pow : ((k₀ - 1 : ℕ) : ℝ) * Real.log lam ≤ Real.log (R / y₀) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by linarith) _) hpow
    rw [Real.log_div hR_pos.ne' hy₀.ne', Nat.cast_sub hpos, Nat.cast_one] at hlog_pow
    have hlog_R : Real.log R ≤ Real.log (1 + R) := Real.log_le_log hR_pos (by linarith)
    have hlog_y : -Real.log y₀ ≤ |Real.log y₀| := neg_le_abs _
    have hk1 : (k₀ : ℝ) ≤ 1 + |Real.log y₀| / Real.log lam +
        (Real.log lam)⁻¹ * Real.log (1 + R) := by
      have hdiv : ((k₀ : ℝ) - 1) ≤ (Real.log (1 + R) + |Real.log y₀|) / Real.log lam := by
        rw [le_div_iff₀ hlog_lam]; linarith
      linarith [show (Real.log (1 + R) + |Real.log y₀|) / Real.log lam =
        |Real.log y₀| / Real.log lam + (Real.log lam)⁻¹ * Real.log (1 + R) by ring]
    have hK1 : 1 + |Real.log y₀| / Real.log lam ≤ K₁ := by
      dsimp only [K₁]; linarith [inv_pos.mpr hlog_lam]
    have hK2 : (Real.log lam)⁻¹ ≤ K₁ := by
      dsimp only [K₁]; linarith [div_nonneg (abs_nonneg (Real.log y₀)) hlog_lam.le]
    nlinarith

private lemma half_mul_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
  rw [Real.log_inv] at h
  have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp [(by linarith : 1 + u ≠ 0)]; ring
  exact (div_le_div_of_nonneg_left hu0 (by linarith : 0 < 1 + u) (by linarith)).trans
    (by linarith)

private lemma sum_one_add_sq_div_dist_sq_le {x y : ℕ → ℝ} {lam C₀ : ℝ}
    (hlam : 1 < lam) (hC₀ : 0 < C₀) (hy0 : 0 < y 0)
    (hlam_step : ∀ n : ℕ, lam * y n ≤ y (n + 1))
    (hsec : ∀ n : ℕ, |x n| < C₀ * y n) :
    ∃ B > 0, ∀ (t : ℝ) (N : ℕ),
      ∑ n ∈ Finset.range N, (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2) ≤
        B * (1 + Real.log (1 + |t|)) := by
  have hy_ge : ∀ {k m : ℕ}, k ≤ m → lam ^ (m - k) * y k ≤ y m := fun {k m} hkm ↦ by
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      rw [Nat.succ_sub hkm, pow_succ']
      calc lam * lam ^ (m - k) * y k = lam * (lam ^ (m - k) * y k) := by ring
        _ ≤ lam * y m := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ y (m + 1) := hlam_step m
  have hy_pos : ∀ n : ℕ, 0 < y n := fun n ↦
    have h0 : lam ^ n * y 0 ≤ y n := by simpa [tsub_zero] using hy_ge (Nat.zero_le n)
    lt_of_lt_of_le (mul_pos (pow_pos (by linarith) n) hy0) h0
  set A₁ : ℝ := 1 + |Real.log (2 * C₀ * y 0)| / Real.log lam + (Real.log lam)⁻¹
  set B₀ : ℝ := 2 / ((y 0) ^ 2 * (1 - lam⁻¹ ^ 2))
  set B₁ : ℝ := 8 * A₁ + 8 * C₀ ^ 2 / (1 - lam⁻¹ ^ 2)
  set B : ℝ := max B₀ B₁ + 1
  have hlam_inv2_lt : lam⁻¹ ^ 2 < 1 :=
    pow_lt_one₀ (inv_pos.mpr (by linarith)).le (inv_lt_one_of_one_lt₀ hlam) two_ne_zero
  have hB₀_pos : 0 < B₀ := div_pos two_pos (mul_pos (sq_pos_of_pos hy0) (sub_pos.mpr hlam_inv2_lt))
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun t N ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hgeom_bound : ∀ (m : ℕ) (a : ℝ), 0 < a → (∀ k : ℕ, a * lam ^ k ≤ y (m + k)) →
      ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 : ℝ) / (y (m + k)) ^ 2 ≤
        1 / (a ^ 2 * (1 - lam⁻¹ ^ 2)) := fun m a ha hya M ↦ by
    calc ∑ k ∈ Finset.range M, (1 : ℝ) / (y (m + k)) ^ 2
        ≤ ∑ k ∈ Finset.range M, (1 / a ^ 2) * (lam⁻¹ ^ 2) ^ k :=
          Finset.sum_le_sum fun k _ ↦ by
            have hk := hya k
            have hpow : (a * lam ^ k) ^ 2 ≤ (y (m + k)) ^ 2 :=
              (sq_le_sq₀ (mul_nonneg ha.le (pow_nonneg (by linarith) k)) (hy_pos (m + k)).le).mpr hk
            have hinv : (1 : ℝ) / (y (m + k)) ^ 2 ≤ 1 / (a * lam ^ k) ^ 2 :=
              one_div_le_one_div_of_le (sq_pos_of_pos (mul_pos ha (pow_pos (by linarith) k))) hpow
            refine hinv.trans_eq ?_
            rw [mul_pow, inv_pow, ← pow_mul, mul_comm k 2, pow_mul, one_div, one_div, mul_inv]
            ring
      _ = (1 / a ^ 2) * ∑ k ∈ Finset.range M, (lam⁻¹ ^ 2) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / a ^ 2) * (1 - lam⁻¹ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le (sq_nonneg _) hlam_inv2_lt M) (by positivity)
      _ = 1 / (a ^ 2 * (1 - lam⁻¹ ^ 2)) := by
          rw [one_div, one_div]; field_simp [ha.ne', (sub_pos.mpr hlam_inv2_lt).ne']
  rcases le_or_gt |t| 1 with ht1 | ht1
  · have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    have h1t : 1 + t ^ 2 ≤ 2 := by linarith
    have h0_bound := hgeom_bound 0 (y 0) hy0
      (fun k ↦ by simpa [mul_comm (y 0), tsub_zero] using hy_ge (Nat.zero_le k)) N
    simp only [zero_add] at h0_bound
    calc ∑ n ∈ Finset.range N, (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)
        ≤ ∑ n ∈ Finset.range N, 2 / (y n) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ div_le_div₀ (by positivity) h1t (sq_pos_of_pos (hy_pos n))
            (by linarith [sq_nonneg (t - x n)])
      _ = 2 * ∑ n ∈ Finset.range N, (1 : ℝ) / (y n) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * (1 / ((y 0) ^ 2 * (1 - lam⁻¹ ^ 2))) :=
          mul_le_mul_of_nonneg_left h0_bound two_pos.le
      _ = B₀ := by ring
      _ ≤ B * (1 + Real.log (1 + |t|)) := by nlinarith [le_max_left B₀ B₁]
  · have ht_pos : 0 < |t| := by linarith
    have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
    have h1t : 1 + t ^ 2 ≤ 2 * t ^ 2 := by
      have : 1 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith
      linarith
    have hex_n : ∃ n : ℕ, |t| / (2 * C₀) < y n := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|t| / (2 * C₀ * y 0)) hlam
      refine ⟨m, ?_⟩
      have h1 : lam ^ m * y 0 ≤ y m := by simpa [tsub_zero] using hy_ge (Nat.zero_le m)
      rw [div_lt_iff₀ (by positivity : 0 < 2 * C₀ * y 0)] at hm
      rw [div_lt_iff₀ (by positivity : 0 < 2 * C₀)]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C₀)
      linarith
    classical
    let n₀ : ℕ := Nat.find hex_n
    have hn₀_spec : ∀ n < n₀, y n ≤ |t| / (2 * C₀) := fun n hn ↦
      not_lt.mp (Nat.find_min hex_n hn)
    have hn₀_gt : |t| / (2 * C₀) < y n₀ := Nat.find_spec hex_n
    have hn₀_bound : (n₀ : ℝ) ≤ A₁ * (1 + Real.log (1 + |t|)) :=
      nat_find_pow_gt_le (by positivity) hlam (abs_nonneg t) n₀ fun k hk ↦ by
        have h1 : lam ^ k * y 0 ≤ y k := by simpa [tsub_zero] using hy_ge (Nat.zero_le k)
        have h2 := hn₀_spec k hk
        rw [le_div_iff₀ (by positivity : 0 < 2 * C₀)] at h2
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C₀)
        linarith
    have hhead : ∀ n < n₀, (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2) ≤ 8 := fun n hn ↦ by
      have hyn := hn₀_spec n hn
      have hxn : |x n| < |t| / 2 := by
        have h2 : C₀ * y n ≤ C₀ * (|t| / (2 * C₀)) := mul_le_mul_of_nonneg_left hyn hC₀.le
        have h3 : C₀ * (|t| / (2 * C₀)) = |t| / 2 := by field_simp [hC₀.ne']
        linarith [hsec n]
      have hsub : |t| / 2 ≤ |t - x n| := by linarith [abs_sub_abs_le_abs_sub t (x n)]
      have hsub2 : t ^ 2 / 4 ≤ (t - x n) ^ 2 := by
        have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hsub
        rwa [div_pow, sq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hy_pos n)))]
      nlinarith [sq_nonneg (y n)]
    have htail : ∀ M : ℕ, ∑ k ∈ Finset.range M,
        (1 + t ^ 2) / ((t - x (n₀ + k)) ^ 2 + (y (n₀ + k)) ^ 2) ≤
        8 * C₀ ^ 2 / (1 - lam⁻¹ ^ 2) := fun M ↦ by
      have h1 : ∑ k ∈ Finset.range M, (1 + t ^ 2) / ((t - x (n₀ + k)) ^ 2 + (y (n₀ + k)) ^ 2) ≤
          (2 * t ^ 2) * ∑ k ∈ Finset.range M, (1 : ℝ) / (y (n₀ + k)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc (1 + t ^ 2) / ((t - x (n₀ + k)) ^ 2 + (y (n₀ + k)) ^ 2)
            ≤ (2 * t ^ 2) / (y (n₀ + k)) ^ 2 :=
              div_le_div₀ (by positivity) h1t (sq_pos_of_pos (hy_pos (n₀ + k)))
                (by linarith [sq_nonneg (t - x (n₀ + k))])
          _ = 2 * t ^ 2 * (1 / (y (n₀ + k)) ^ 2) := by ring
      have h2 := hgeom_bound n₀ (|t| / (2 * C₀)) (by positivity) (fun k ↦ by
        have hge : lam ^ k * y n₀ ≤ y (n₀ + k) := by
          simpa [Nat.add_sub_cancel_left] using hy_ge (Nat.le_add_right n₀ k)
        calc |t| / (2 * C₀) * lam ^ k = lam ^ k * (|t| / (2 * C₀)) := by ring
          _ ≤ lam ^ k * y n₀ := mul_le_mul_of_nonneg_left hn₀_gt.le (pow_nonneg (by linarith) k)
          _ ≤ y (n₀ + k) := hge) M
      calc ∑ k ∈ Finset.range M, (1 + t ^ 2) / ((t - x (n₀ + k)) ^ 2 + (y (n₀ + k)) ^ 2)
          ≤ (2 * t ^ 2) * (1 / ((|t| / (2 * C₀)) ^ 2 * (1 - lam⁻¹ ^ 2))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = 8 * C₀ ^ 2 / (1 - lam⁻¹ ^ 2) := by
            rw [div_pow, sq_abs]
            field_simp [ht_ne, hC₀.ne', (sub_pos.mpr hlam_inv2_lt).ne']
            ring
    have hsplit : ∑ n ∈ Finset.range N, (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2) ≤
        (∑ n ∈ Finset.range (min N n₀), (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)) +
        (∑ k ∈ Finset.range (N - n₀),
          (1 + t ^ 2) / ((t - x (n₀ + k)) ^ 2 + (y (n₀ + k)) ^ 2)) := by
      rcases le_or_gt N n₀ with hNn | hNn
      · rw [Nat.sub_eq_zero_of_le hNn, Finset.range_zero, Finset.sum_empty, add_zero,
          min_eq_left hNn]
      · rw [min_eq_right hNn.le, ← Finset.sum_range_add
          (fun n ↦ (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)) n₀ (N - n₀),
          Nat.add_sub_cancel' hNn.le]
    have hhead_sum : ∑ n ∈ Finset.range (min N n₀),
        (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2) ≤ 8 * A₁ * (1 + Real.log (1 + |t|)) := by
      calc ∑ n ∈ Finset.range (min N n₀), (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)
          ≤ ∑ _n ∈ Finset.range (min N n₀), (8 : ℝ) :=
            Finset.sum_le_sum fun n hn ↦ hhead n
              ((Finset.mem_range.mp hn).trans_le (min_le_right _ _))
        _ = (min N n₀ : ℕ) * (8 : ℝ) := by simp
        _ ≤ (n₀ : ℝ) * 8 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N n₀) (by norm_num)
        _ ≤ (A₁ * (1 + Real.log (1 + |t|))) * 8 :=
            mul_le_mul_of_nonneg_right hn₀_bound (by norm_num)
        _ = 8 * A₁ * (1 + Real.log (1 + |t|)) := by ring
    have htail_sum : ∑ k ∈ Finset.range (N - n₀),
        (1 + t ^ 2) / ((t - x (n₀ + k)) ^ 2 + (y (n₀ + k)) ^ 2) ≤
        (8 * C₀ ^ 2 / (1 - lam⁻¹ ^ 2)) * (1 + Real.log (1 + |t|)) :=
      (htail (N - n₀)).trans (le_mul_of_one_le_right
        (div_nonneg (by positivity) (sub_pos.mpr hlam_inv2_lt).le) (by linarith))
    calc ∑ n ∈ Finset.range N, (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)
        ≤ 8 * A₁ * (1 + Real.log (1 + |t|)) +
            (8 * C₀ ^ 2 / (1 - lam⁻¹ ^ 2)) * (1 + Real.log (1 + |t|)) :=
          hsplit.trans (add_le_add hhead_sum htail_sum)
      _ = B₁ * (1 + Real.log (1 + |t|)) := by ring
      _ ≤ B * (1 + Real.log (1 + |t|)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right B₀ B₁]) (by linarith)

private lemma le_tsum_one_add_sq_div_dist_sq {x y : ℕ → ℝ} {Λ C₀ : ℝ}
    (hΛ : 1 < Λ) (hC₀ : 0 < C₀) (hy_pos : ∀ n : ℕ, 0 < y n)
    (hΛ_step : ∀ n : ℕ, y (n + 1) ≤ Λ * y n)
    (hsec : ∀ n : ℕ, |x n| < C₀ * y n) :
    ∃ A > 0, ∀ t : ℝ, ENNReal.ofReal (A * (1 + Real.log (1 + |t|))) ≤
      ∑' n : ℕ, ENNReal.ofReal ((1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)) := by
  have hy0 : 0 < y 0 := hy_pos 0
  have hy_le : ∀ n : ℕ, y n ≤ Λ ^ n * y 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      calc y (n + 1) ≤ Λ * y n := hΛ_step n
        _ ≤ Λ * (Λ ^ n * y 0) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = Λ * Λ ^ n * y 0 := by ring
  set R₁ : ℝ := max (Real.exp 2) (y 0 ^ 2)
  set c₀ : ℝ := (2 + 2 * (x 0) ^ 2 + (y 0) ^ 2)⁻¹
  set c₁ : ℝ := ((1 + C₀) ^ 2 + 1)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (by positivity)
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (by positivity)
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)
  set D : ℝ := 1 + Real.log (1 + R₁)
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by linarith))
  set A₀ : ℝ := c₀ / D
  set A₁ : ℝ := c₁ / (4 * Real.log Λ)
  set A : ℝ := min A₀ A₁
  have hlog_Λ : 0 < Real.log Λ := Real.log_pos hΛ
  have hA_pos : 0 < A := lt_min (div_pos hc₀_pos hD_pos) (div_pos hc₁_pos (by positivity))
  refine ⟨A, hA_pos, fun t ↦ ?_⟩
  have hterm_nn : ∀ n : ℕ, 0 ≤ (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2) := fun _ ↦ by positivity
  have hlog_nn : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  rcases lt_or_ge |t| R₁ with ht | ht
  · have hn0 : A * (1 + Real.log (1 + |t|)) ≤
        (1 + t ^ 2) / ((t - x 0) ^ 2 + (y 0) ^ 2) := by
      have h0_ge : c₀ ≤ (1 + t ^ 2) / ((t - x 0) ^ 2 + (y 0) ^ 2) := by
        rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div (by positivity)]
        nlinarith [sq_nonneg (t + x 0), sq_nonneg (t * x 0), sq_nonneg (t * y 0)]
      have hlog_le : 1 + Real.log (1 + |t|) ≤ D := by dsimp only [D]; gcongr
      calc A * (1 + Real.log (1 + |t|)) ≤ A₀ * D :=
            mul_le_mul (min_le_left A₀ A₁) hlog_le (by linarith) (div_pos hc₀_pos hD_pos).le
        _ = c₀ := by dsimp only [A₀]; field_simp [hD_pos.ne']
        _ ≤ (1 + t ^ 2) / ((t - x 0) ^ 2 + (y 0) ^ 2) := h0_ge
    calc ENNReal.ofReal (A * (1 + Real.log (1 + |t|)))
        ≤ ENNReal.ofReal ((1 + t ^ 2) / ((t - x 0) ^ 2 + (y 0) ^ 2)) :=
          ENNReal.ofReal_le_ofReal hn0
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)) :=
          CompleteLattice.summable.le_tsum'
            (f := fun n : ℕ ↦ ENNReal.ofReal ((1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2))) 0
  · have hexp2_le : Real.exp 2 ≤ |t| := (le_max_left _ _).trans ht
    have hy02_le : y 0 ^ 2 ≤ |t| := (le_max_right _ _).trans ht
    have ht_ge2 : 2 ≤ |t| := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 1) (Real.add_one_le_exp (1 : ℝ)) 2
      rw [← Real.exp_natCast_mul] at hsq
      norm_num at hsq ⊢
      linarith
    have hsqrt_le : √|t| ≤ |t| / y 0 := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (sq_pos_of_pos hy0)]
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|t| - y 0 ^ 2)]
    have hlog_ratio : (1 / 4 : ℝ) * (1 + Real.log (1 + |t|)) ≤ Real.log (|t| / y 0) := by
      have hlog_sqrt : (1 / 2 : ℝ) * Real.log |t| ≤ Real.log (|t| / y 0) := by
        rw [show (1 / 2 : ℝ) * Real.log |t| = Real.log √|t| by
          rw [Real.log_sqrt (by positivity)]; ring]
        exact Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
      have hlog_t2 : 2 ≤ Real.log |t| := by
        rw [← Real.log_exp 2]
        exact Real.log_le_log (Real.exp_pos 2) hexp2_le
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have hlt : Real.log (1 + |t|) ≤ Real.log 2 + Real.log |t| := by
        rw [← Real.log_mul two_ne_zero (by positivity)]
        exact Real.log_le_log (by positivity) (by linarith)
      linarith
    have hratio_ge1 : 1 ≤ |t| / y 0 := (Real.one_le_sqrt.mpr (by linarith)).trans hsqrt_le
    have hlog_ratio_nn : 0 ≤ Real.log (|t| / y 0) := Real.log_nonneg hratio_ge1
    set N : ℕ := Nat.floor (Real.log (|t| / y 0) / Real.log Λ) + 1
    have hN_ge : (1 + Real.log (1 + |t|)) / (4 * Real.log Λ) ≤ (N : ℝ) := by
      have hfl : Real.log (|t| / y 0) / Real.log Λ ≤ (N : ℝ) := by
        dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one _).le
      calc (1 + Real.log (1 + |t|)) / (4 * Real.log Λ)
          = ((1 / 4 : ℝ) * (1 + Real.log (1 + |t|))) / Real.log Λ := by ring
        _ ≤ Real.log (|t| / y 0) / Real.log Λ := div_le_div_of_nonneg_right hlog_ratio hlog_Λ.le
        _ ≤ (N : ℝ) := hfl
    have hterm_ge : ∀ n ∈ Finset.range N, c₁ ≤ (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2) := by
      intro n hn
      have hn_le : (n : ℝ) ≤ Real.log (|t| / y 0) / Real.log Λ :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans
          (Nat.floor_le (div_nonneg hlog_ratio_nn hlog_Λ.le))
      have hyn_le : y n ≤ |t| := by
        have hpow_le : Λ ^ n ≤ |t| / y 0 := by
          rw [← Real.log_le_log_iff (pow_pos (by linarith) n) (by positivity), Real.log_pow]
          exact (le_div_iff₀ hlog_Λ).mp hn_le
        calc y n ≤ Λ ^ n * y 0 := hy_le n
          _ ≤ (|t| / y 0) * y 0 := mul_le_mul_of_nonneg_right hpow_le hy0.le
          _ = |t| := div_mul_cancel₀ _ hy0.ne'
      have hsub_le : |t - x n| ≤ (1 + C₀) * |t| := by
        have h1 : |t - x n| ≤ |t| + |x n| := abs_sub _ _
        have h2 : |x n| < C₀ * |t| := (hsec n).trans_le (mul_le_mul_of_nonneg_left hyn_le hC₀.le)
        linarith
      have hden_le : (t - x n) ^ 2 + (y n) ^ 2 ≤ ((1 + C₀) ^ 2 + 1) * (1 + t ^ 2) := by
        have h1 : (t - x n) ^ 2 ≤ ((1 + C₀) * |t|) ^ 2 := by
          rw [← sq_abs (t - x n)]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsub_le
        have h2 : (y n) ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs t]
          exact (sq_le_sq₀ (hy_pos n).le (abs_nonneg t)).mpr hyn_le
        rw [mul_pow, sq_abs] at h1
        nlinarith [sq_nonneg C₀]
      dsimp only [c₁]
      rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
        one_le_div (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hy_pos n)))]
      exact hden_le.trans_eq (mul_comm _ _)
    have hsum_ge : A * (1 + Real.log (1 + |t|)) ≤
        ∑ n ∈ Finset.range N, (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2) := by
      calc A * (1 + Real.log (1 + |t|)) ≤ A₁ * (1 + Real.log (1 + |t|)) :=
            mul_le_mul_of_nonneg_right (min_le_right A₀ A₁) (by linarith)
        _ = c₁ * ((1 + Real.log (1 + |t|)) / (4 * Real.log Λ)) := by dsimp only [A₁]; ring
        _ ≤ c₁ * (N : ℝ) := mul_le_mul_of_nonneg_left hN_ge hc₁_pos.le
        _ = ∑ _n ∈ Finset.range N, c₁ := by simp [mul_comm]
        _ ≤ ∑ n ∈ Finset.range N, (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2) :=
            Finset.sum_le_sum hterm_ge
    calc ENNReal.ofReal (A * (1 + Real.log (1 + |t|)))
        ≤ ENNReal.ofReal (∑ n ∈ Finset.range N, (1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)) :=
          ENNReal.ofReal_le_ofReal hsum_ge
      _ = ∑ n ∈ Finset.range N,
            ENNReal.ofReal ((1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)) :=
          ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hterm_nn n
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 + t ^ 2) / ((t - x n) ^ 2 + (y n) ^ 2)) :=
          CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ bot_le)

/-- Equivalence between `μ`-integrability of `log (1 + |t|)` and finiteness of the Lebesgue
integral of `1 + log (1 + |t|)` for any finite Borel measure `μ` on `ℝ`. -/
theorem integrable_log_one_add_abs_iff_lintegral {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun t : ℝ ↦ Real.log (1 + |t|)) μ ↔
      ∫⁻ t : ℝ, ENNReal.ofReal (1 + Real.log (1 + |t|)) ∂μ < ⊤ := by
  have hm : Measurable (fun t : ℝ ↦ 1 + Real.log (1 + |t|)) :=
    measurable_const.add ((measurable_const.add continuous_abs.measurable).log)
  have h1 : Integrable (fun t : ℝ ↦ Real.log (1 + |t|)) μ ↔
      Integrable (fun t : ℝ ↦ 1 + Real.log (1 + |t|)) μ :=
    ⟨fun h ↦ (integrable_const 1).add h,
      fun h ↦ (h.sub (integrable_const 1)).congr (ae_of_all _ fun t ↦ by
        change (1 + Real.log (1 + |t|)) - 1 = Real.log (1 + |t|); ring)⟩
  rw [h1]
  have hcongr : (fun t : ℝ ↦ ‖1 + Real.log (1 + |t|)‖ₑ) =
      fun t : ℝ ↦ ENNReal.ofReal (1 + Real.log (1 + |t|)) := by
    ext t
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
      (by linarith [Real.log_nonneg (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|)])]
  refine ⟨fun h ↦ ?_, fun hlt ↦ ⟨hm.aestronglyMeasurable, ?_⟩⟩
  · have hf := h.hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_eNorm, hcongr] at hf
  · rwa [hasFiniteIntegral_iff_eNorm, hcongr]

/-- **Cruz-Zamorano–Zarvalis UHP Herglotz Criterion**: for a holomorphic self-map `f` of
`{w : ℂ | 0 < w.im}` with `1 < lam`, non-tangential slope `f w / w → lam` in every `uhpSector c`,
and Nevanlinna representation `(a, lam, μ)`, `f` has the extremal hyperbolic rate on `ℍ` if and
only if `Real.log (1 + |t|)` is `μ`-integrable. -/
theorem uhp_extremalRate_iff_integrable_log {f : ℂ → ℂ} {lam a : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ]
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hlam : 1 < lam)
    (hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ)))
    (hf_rep : ∀ w : ℂ, 0 < w.im →
      f w = (a : ℂ) + (lam : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ) :
    (∃ w₀ w₁ : ℍ, ∃ C : ℝ, ∀ n : ℕ,
      |dist (⟨f^[n] (w₀ : ℂ), hf_maps.iterate n w₀.im_pos⟩ : ℍ) w₁ - n * Real.log lam| ≤ C) ↔
    Integrable (fun t : ℝ ↦ Real.log (1 + |t|)) μ := by
  have him_step : ∀ w : ℂ, 0 < w.im → lam * w.im ≤ (f w).im := fun _ hw ↦
    uhp_mul_im_le_im hf_rep hw
  have hindep : (∃ w₀ w₁ : ℍ, ∃ C : ℝ, ∀ n : ℕ,
      |dist (⟨f^[n] (w₀ : ℂ), hf_maps.iterate n w₀.im_pos⟩ : ℍ) w₁ - n * Real.log lam| ≤ C) ↔
      (∃ C : ℝ, ∀ n : ℕ, |dist (⟨f^[n] I, hf_maps.iterate n (by simp)⟩ : ℍ)
        ⟨I, by simp⟩ - n * Real.log lam| ≤ C) := by
    have hiff := hasExtremalHyperbolicRateOn_iff_forall isHyperbolicDomain_upperHalfPlane
      hf_diff hf_maps (α := lam⁻¹)
    have hlog_eq : Real.log (1 / lam⁻¹) = Real.log lam := by simp
    constructor
    · rintro ⟨w₀, w₁, C, hC⟩
      have hex : HasExtremalHyperbolicRateOn {w : ℂ | 0 < w.im} f lam⁻¹ := by
        rw [hasExtremalHyperbolicRateOn_iff]
        refine ⟨(w₀ : ℂ), w₀.im_pos, (w₁ : ℂ), w₁.im_pos, C, fun n ↦ ?_⟩
        rw [domainHyperbolicDist_upperHalfPlane_eq ⟨f^[n] (w₀ : ℂ), hf_maps.iterate n w₀.im_pos⟩ w₁,
          ENNReal.toReal_ofReal dist_nonneg, hlog_eq]
        exact hC n
      obtain ⟨C', hC'⟩ := hiff.mp hex I (by simp) I (by simp)
      refine ⟨C', fun n ↦ ?_⟩
      have h1 := hC' n
      rw [domainHyperbolicDist_upperHalfPlane_eq ⟨f^[n] I, hf_maps.iterate n (by simp)⟩
        ⟨I, by simp⟩, ENNReal.toReal_ofReal dist_nonneg, hlog_eq] at h1
      exact h1
    · rintro ⟨C, hC⟩
      exact ⟨⟨I, by simp⟩, ⟨I, by simp⟩, C, hC⟩
  rw [hindep]
  let w : ℕ → ℍ := fun n ↦ ⟨f^[n] I, hf_maps.iterate n (by simp)⟩
  have hfw : ∀ n : ℕ, (w (n + 1) : ℂ) = f (w n : ℂ) := fun n ↦
    Function.iterate_succ_apply' f n I
  have hw_ge_lam : ∀ n : ℕ, lam ^ n ≤ (w n).im := fun n ↦ by
    induction n with
    | zero => simp [w]
    | succ n ih =>
      have h1 := him_step (w n : ℂ) (w n).im_pos
      have heq : f (w n : ℂ) = (w (n + 1) : ℂ) := (hfw n).symm
      rw [heq] at h1
      change lam * (w n).im ≤ (w (n + 1)).im at h1
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans h1
  have hw_ge_one : ∀ n : ℕ, 1 ≤ (w n).im := fun n ↦
    (one_le_pow₀ hlam.le).trans (hw_ge_lam n)
  obtain ⟨C₀, hC₀_pos, hsec⟩ := uhp_orbit_sector_uniform hf_diff hf_maps hlam him_step
    (S := {I}) (singleton_subset_iff.mpr (by simp)) (C_in := 1)
    (D := dist (⟨f I, hf_maps (by simp)⟩ : ℍ) ⟨I, by simp⟩)
    one_pos (singleton_subset_iff.mpr I_mem_uhpSector_one)
    (fun z hz ↦ by obtain rfl := mem_singleton_iff.mp hz; rfl)
  have hsec_w : ∀ n : ℕ, (w n : ℂ) ∈ uhpSector C₀ := fun n ↦ hsec I (mem_singleton I) n
  have htend_w : Tendsto (fun n : ℕ ↦ (w n : ℂ)) atTop (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono
      (fun n ↦ (hw_ge_lam n).trans ((le_abs_self _).trans (Complex.abs_im_le_norm (w n : ℂ))))
      (tendsto_pow_atTop_atTop_of_one_lt hlam))
  have hratio_lim := uhp_orbit_im_ratio_tendsto hfw hsec_w htend_w hslope
  obtain ⟨K_dist, hK_dist⟩ :=
    uhp_abs_dist_sub_log_im_le (C₀ := C₀) (y_min := 1) one_pos ⟨I, by simp⟩
  let J : ℕ → ℝ := fun n ↦ ∫ t : ℝ, (1 + t ^ 2) / Complex.normSq ((t : ℂ) - w n) ∂μ
  have hJ_nn : ∀ n : ℕ, 0 ≤ J n := fun n ↦
    integral_nonneg fun t ↦ div_nonneg (by positivity) (Complex.normSq_nonneg _)
  have hJ_step : ∀ n : ℕ, (w (n + 1)).im / (lam * (w n).im) = 1 + lam⁻¹ * J n := fun n ↦ by
    have him := uhp_im_eq_of_nevanlinna hf_rep (w n).im_pos
    rw [← hfw n] at him
    change (w (n + 1)).im = lam * (w n).im + (w n).im * J n at him
    rw [him]
    field_simp [(by linarith : lam ≠ 0), (w n).im_pos.ne']
  have hJ_lim : Tendsto J atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (w (n + 1)).im / (lam * (w n).im)) atTop (𝓝 1) := by
      have := hratio_lim.div_const lam
      rw [div_self (by linarith)] at this
      exact this.congr fun n ↦ by ring
    have h2 : Tendsto (fun n : ℕ ↦ lam * ((w (n + 1)).im / (lam * (w n).im) - 1)) atTop
        (𝓝 (lam * (1 - 1))) := (h1.sub tendsto_const_nhds).const_mul lam
    rw [sub_self, mul_zero] at h2
    refine h2.congr fun n ↦ ?_
    rw [hJ_step n]
    field_simp [(by linarith : lam ≠ 0)]
    ring
  have htel_log : ∀ n : ℕ, Real.log (w n).im - n * Real.log lam =
      ∑ k ∈ Finset.range n, Real.log (1 + lam⁻¹ * J k) := fun n ↦ by
    induction n with
    | zero => simp [w]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, ← hJ_step n,
        Real.log_div (w (n + 1)).im_pos.ne' (mul_pos (by linarith) (w n).im_pos).ne',
        Real.log_mul (by linarith) (w n).im_pos.ne']
      push_cast; ring
  have hlam_pos : 0 < lam := by linarith
  have hterm_log_nn : ∀ k : ℕ, 0 ≤ Real.log (1 + lam⁻¹ * J k) := fun k ↦
    Real.log_nonneg (by linarith [mul_nonneg (inv_pos.mpr hlam_pos).le (hJ_nn k)])
  have hsum_J_iff : Summable (fun k : ℕ ↦ Real.log (1 + lam⁻¹ * J k)) ↔ Summable J := by
    have hJ_le1 : ∀ᶠ k in atTop, lam⁻¹ * J k ≤ 1 := by
      have h_mul : Tendsto (fun k ↦ lam⁻¹ * J k) atTop (𝓝 0) := by
        simpa using hJ_lim.const_mul lam⁻¹
      exact h_mul.eventually (Iic_mem_nhds zero_lt_one)
    constructor
    · intro hsum
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hJ_le1
      have hsum_shift : Summable (fun k : ℕ ↦ (2 * lam)⁻¹ * J (k + N₀)) := by
        refine Summable.of_nonneg_of_le (fun k ↦ by positivity [hJ_nn (k + N₀)]) (fun k ↦ ?_)
          ((summable_nat_add_iff N₀).mpr hsum)
        have hhalf := half_mul_le_log_one_add
          (mul_nonneg (inv_pos.mpr hlam_pos).le (hJ_nn (k + N₀)))
          (hN₀ (k + N₀) (Nat.le_add_left _ _))
        exact le_trans (le_of_eq (by ring)) hhalf
      have hsum_ev : Summable (fun k : ℕ ↦ J (k + N₀)) := by
        have hm := hsum_shift.mul_left (2 * lam)
        exact hm.congr fun k ↦ by field_simp [hlam_pos.ne']
      exact (summable_nat_add_iff N₀).mp hsum_ev
    · intro hsum
      refine Summable.of_nonneg_of_le hterm_log_nn (fun k ↦ ?_) (hsum.mul_left lam⁻¹)
      have hpos : 0 < 1 + lam⁻¹ * J k := by
        linarith [mul_nonneg (inv_pos.mpr hlam_pos).le (hJ_nn k)]
      have h1 := Real.log_le_sub_one_of_pos hpos
      linarith
  have hrate_iff_sum : (∃ C : ℝ, ∀ n : ℕ, |dist (w n) ⟨I, by simp⟩ - n * Real.log lam| ≤ C) ↔
      Summable (fun k : ℕ ↦ Real.log (1 + lam⁻¹ * J k)) := by
    constructor
    · rintro ⟨C, hC⟩
      refine summable_of_sum_range_le hterm_log_nn (c := C + K_dist) fun n ↦ ?_
      rw [← htel_log n]
      have h1 := (abs_le.mp (hC n)).2
      have h2 := (abs_le.mp (hK_dist (w n) (hsec_w n) (hw_ge_one n))).1
      linarith
    · intro hsum
      refine ⟨(∑' k : ℕ, Real.log (1 + lam⁻¹ * J k)) + K_dist, fun n ↦ ?_⟩
      have hsum_le : ∑ k ∈ Finset.range n, Real.log (1 + lam⁻¹ * J k) ≤
          ∑' k : ℕ, Real.log (1 + lam⁻¹ * J k) := hsum.sum_le_tsum _ fun k _ ↦ hterm_log_nn k
      rw [← htel_log n] at hsum_le
      have hsum_nn : 0 ≤ Real.log (w n).im - n * Real.log lam := by
        rw [htel_log n]; exact Finset.sum_nonneg fun k _ ↦ hterm_log_nn k
      have hk := abs_le.mp (hK_dist (w n) (hsec_w n) (hw_ge_one n))
      have htsum_nn : 0 ≤ ∑' k : ℕ, Real.log (1 + lam⁻¹ * J k) :=
        by simpa using hsum.sum_le_tsum ∅ fun k _ ↦ hterm_log_nn k
      rw [abs_le]
      constructor <;> linarith
  have htonelli : ∑' n : ℕ, ENNReal.ofReal (J n) =
      ∫⁻ t : ℝ, ∑' n : ℕ,
        ENNReal.ofReal ((1 + t ^ 2) / ((t - (w n).re) ^ 2 + (w n).im ^ 2)) ∂μ := by
    have hof : ∀ n : ℕ, ENNReal.ofReal (J n) =
        ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2) / ((t - (w n).re) ^ 2 + (w n).im ^ 2)) ∂μ := by
      intro n
      have hcongr : J n = ∫ t : ℝ, (1 + t ^ 2) / ((t - (w n).re) ^ 2 + (w n).im ^ 2) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_sub]
        ring
      have hint_w : Integrable (fun t : ℝ ↦ (1 + t ^ 2) / ((t - (w n).re) ^ 2 + (w n).im ^ 2)) μ :=
        (integrable_one_add_sq_div_normSq (w n).im_pos).congr (ae_of_all _ fun t ↦ by
          dsimp only
          rw [Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
            UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_sub]
          ring)
      rw [hcongr, ofReal_integral_eq_lintegral_ofReal hint_w
        (ae_of_all _ fun t ↦ div_nonneg (by positivity) (by positivity))]
    simp_rw [hof]
    exact (lintegral_tsum fun n ↦ (by fun_prop : Measurable fun t : ℝ ↦
      ENNReal.ofReal ((1 + t ^ 2) / ((t - (w n).re) ^ 2 + (w n).im ^ 2))).aemeasurable).symm
  have hsummable_J_iff_lt : Summable J ↔ ∑' n : ℕ, ENNReal.ofReal (J n) < ⊤ :=
    ⟨fun h ↦ by rw [← ENNReal.ofReal_tsum_of_nonneg hJ_nn h]; exact ENNReal.ofReal_lt_top,
    fun hlt ↦ by
      refine summable_of_sum_range_le hJ_nn
        (c := (∑' n : ℕ, ENNReal.ofReal (J n)).toReal) fun N ↦ ?_
      rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hJ_nn n)]
      exact ENNReal.toReal_mono hlt.ne (by
        rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hJ_nn n]
        exact CompleteLattice.summable.sum_le_tsum _ fun _ _ ↦ bot_le)⟩
  rw [hrate_iff_sum, hsum_J_iff, hsummable_J_iff_lt, htonelli,
    integrable_log_one_add_abs_iff_lintegral]
  obtain ⟨N_ev, hN_ev⟩ := eventually_atTop.mp (hratio_lim.eventually
    (Iio_mem_nhds (by linarith : lam < lam + 1)))
  have hratio_bd : ∃ Λ > 1, ∀ n : ℕ, (w (n + 1)).im ≤ Λ * (w n).im := by
    let M₀ : ℝ := (Finset.range (N_ev + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      fun k ↦ (w (k + 1)).im / (w k).im
    refine ⟨max (lam + 1) M₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun n ↦ ?_⟩
    rw [← div_le_iff₀ (w n).im_pos]
    rcases le_or_gt N_ev n with hle | hlt
    · exact (hN_ev n hle).le.trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun k ↦ (w (k + 1)).im / (w k).im)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))).trans (le_max_right _ _)
  obtain ⟨Λ, hΛ_gt1, hΛ_step⟩ := hratio_bd
  obtain ⟨A, hA_pos, hA_le⟩ := le_tsum_one_add_sq_div_dist_sq hΛ_gt1 hC₀_pos
    (fun n ↦ (w n).im_pos) hΛ_step (fun n ↦ (mem_uhpSector_iff.mp (hsec_w n)).2)
  obtain ⟨B, hB_pos, hB_le⟩ := sum_one_add_sq_div_dist_sq_le hlam hC₀_pos (w 0).im_pos
    (fun n ↦ by
      have h1 := him_step (w n : ℂ) (w n).im_pos
      rw [← hfw n, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im] at h1
      exact h1)
    (fun n ↦ (mem_uhpSector_iff.mp (hsec_w n)).2)
  have hB_tsum : ∀ t : ℝ,
      ∑' n : ℕ, ENNReal.ofReal ((1 + t ^ 2) / ((t - (w n).re) ^ 2 + (w n).im ^ 2)) ≤
        ENNReal.ofReal (B * (1 + Real.log (1 + |t|))) := fun t ↦ by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ div_nonneg (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hB_le t N)
  constructor
  · intro hlt
    have hmul : ENNReal.ofReal A * ∫⁻ t : ℝ, ENNReal.ofReal (1 + Real.log (1 + |t|)) ∂μ < ⊤ := by
      calc ENNReal.ofReal A * ∫⁻ t : ℝ, ENNReal.ofReal (1 + Real.log (1 + |t|)) ∂μ
          = ∫⁻ t : ℝ, ENNReal.ofReal A * ENNReal.ofReal (1 + Real.log (1 + |t|)) ∂μ :=
            (lintegral_const_mul _ (by fun_prop)).symm
        _ = ∫⁻ t : ℝ, ENNReal.ofReal (A * (1 + Real.log (1 + |t|))) ∂μ :=
            lintegral_congr_ae (ae_of_all _ fun t ↦ (ENNReal.ofReal_mul hA_pos.le).symm)
        _ ≤ ∫⁻ t : ℝ, ∑' n : ℕ,
              ENNReal.ofReal ((1 + t ^ 2) / ((t - (w n).re) ^ 2 + (w n).im ^ 2)) ∂μ :=
            lintegral_mono hA_le
        _ < ⊤ := hlt
    exact (ENNReal.mul_lt_top_iff.mp hmul).elim (fun h ↦ h.2)
      (fun h ↦ h.elim (fun h0 ↦ absurd h0 (ENNReal.ofReal_ne_zero_iff.mpr hA_pos))
        (fun h0 ↦ by simp [h0]))
  · intro hlt
    calc ∫⁻ t : ℝ, ∑' n : ℕ,
            ENNReal.ofReal ((1 + t ^ 2) / ((t - (w n).re) ^ 2 + (w n).im ^ 2)) ∂μ
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal (B * (1 + Real.log (1 + |t|))) ∂μ :=
          lintegral_mono hB_tsum
      _ = ENNReal.ofReal B * ∫⁻ t : ℝ, ENNReal.ofReal (1 + Real.log (1 + |t|)) ∂μ := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact lintegral_congr_ae (ae_of_all _ fun t ↦ ENNReal.ofReal_mul hB_pos.le)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

/-- Formulation of `Complex.uhp_extremalRate_iff_integrable_log` in terms of
`Complex.HasExtremalHyperbolicRateOn`. -/
theorem uhp_hasExtremalHyperbolicRateOn_iff_integrable_log {f : ℂ → ℂ} {lam a : ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hlam : 1 < lam)
    (hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ)))
    (hf_rep : ∀ w : ℂ, 0 < w.im →
      f w = (a : ℂ) + (lam : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ) :
    HasExtremalHyperbolicRateOn {w : ℂ | 0 < w.im} f lam⁻¹ ↔
      Integrable (fun t : ℝ ↦ Real.log (1 + |t|)) μ := by
  rw [← uhp_extremalRate_iff_integrable_log hf_diff hf_maps hlam hslope hf_rep,
    hasExtremalHyperbolicRateOn_iff]
  constructor
  · rintro ⟨w₀, hw₀, w₁, hw₁, C, hC⟩
    refine ⟨⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩, C, fun n ↦ ?_⟩
    have h1 := hC n
    rw [domainHyperbolicDist_upperHalfPlane_eq ⟨f^[n] w₀, hf_maps.iterate n hw₀⟩ ⟨w₁, hw₁⟩,
      ENNReal.toReal_ofReal dist_nonneg, one_div, inv_inv] at h1
    exact h1
  · rintro ⟨w₀, w₁, C, hC⟩
    refine ⟨(w₀ : ℂ), w₀.im_pos, (w₁ : ℂ), w₁.im_pos, C, fun n ↦ ?_⟩
    rw [domainHyperbolicDist_upperHalfPlane_eq ⟨f^[n] (w₀ : ℂ), hf_maps.iterate n w₀.im_pos⟩ w₁,
      ENNReal.toReal_ofReal dist_nonneg, one_div, inv_inv]
    exact hC n

end UhpHerglotzCriterion

end Complex
