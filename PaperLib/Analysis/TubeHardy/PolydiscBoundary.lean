/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TubeHardy.PolydiscRadial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Multivariate Polydisc Radial Convergence, Boundary $L^p$ Isometry, and Unrestricted NTBL

This module extends the one-dimensional and polynomial-approximation machinery of
`PaperLib.Analysis.TubeHardy.PolydiscRadial` to all dimensions `d : ℕ` and all exponents
`0 < p < ∞`:

1. **Multidimensional slice reduction and radial convergence**: `PolydiscHardy.radOsc` and
   `PolydiscHardy.ae_tendsto_radial` via diagonal torus slices and Haar translation invariance.
2. **Boundary value, strong radial convergence, monomial density, $L^p$ isometry, and unrestricted
   product NTBL**:
   - `PolydiscHardy.boundaryValue`, `PolydiscHardy.ae_tendsto_radial_boundaryValue`, and
     `PolydiscHardy.aestronglyMeasurable_boundaryValue`;
   - `PolydiscHardy.tendsto_integral_radialSlice_sub_boundaryValue` ($L^p(\mathbb{T}^d)$ boundary
     convergence) and `PolydiscHardy.integral_norm_boundaryValue_rpow`
     (`∫ θ, ‖boundaryValue f θ‖ ^ p = ‖f‖ ^ p`);
   - `PolydiscHardy.tendsto_radDil` and `PolydiscHardy.dense_span_monomial`;
   - `PolydiscHardy.ae_exists_nontangential_limit` (simultaneous unrestricted product
     nontangential boundary limit across every aperture `β : Fin d → ℝ` with `0 < β i`).

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Uniformity

namespace PolydiscHardy

open PolydiscHardyCore PolydiscHardyMaximal

/-! ### 1. Multidimensional Slice Reduction and Almost-Everywhere Radial Limits -/

section MultiDimRadialLimits

/-- Countable rational radial oscillation of `F : (Fin d → ℂ) → ℂ` at `θ : Fin d → AddCircle 1`. -/
noncomputable def radOsc {d : ℕ} (F : (Fin d → ℂ) → ℂ) (θ : Fin d → AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ⨅ N : ℕ,
    ⨆ (q₁ : ℚ) (_ : (1 - 1 / ((N : ℝ) + 2) : ℝ) < q₁ ∧ (q₁ : ℝ) < 1)
      (q₂ : ℚ) (_ : (1 - 1 / ((N : ℝ) + 2) : ℝ) < q₂ ∧ (q₂ : ℝ) < 1),
      ‖F (polydiscRadialPoint (fun _ ↦ (q₁ : ℝ)) θ) -
        F (polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ)‖ₑ

private lemma measurable_radOsc {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : ContinuousOn F (unitPolydisc d)) : Measurable (radOsc F) := by
  refine Measurable.iInf fun N ↦ Measurable.iSup fun q₁ ↦ Measurable.iSup fun hq₁ ↦
    Measurable.iSup fun q₂ ↦ Measurable.iSup fun hq₂ ↦ ?_
  have h1mem : ∀ θ, polydiscRadialPoint (fun _ ↦ (q₁ : ℝ)) θ ∈ unitPolydisc d := fun θ ↦
    polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨by
      have : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [hq₁.1], hq₁.2⟩) θ
  have h2mem : ∀ θ, polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ ∈ unitPolydisc d := fun θ ↦
    polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨by
      have : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [hq₂.1], hq₂.2⟩) θ
  have hc1 := hF.comp_continuous (continuous_polydiscRadialPoint (fun _ ↦ (q₁ : ℝ))) h1mem
  have hc2 := hF.comp_continuous (continuous_polydiscRadialPoint (fun _ ↦ (q₂ : ℝ))) h2mem
  exact (hc1.sub hc2).eNorm.measurable

private lemma radOsc_eq_zero_of_tendsto {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    {θ : Fin d → AddCircle (1 : ℝ)} {L : ℂ}
    (hL : Tendsto (fun r : ℝ ↦ F (polydiscRadialPoint (fun _ ↦ r) θ)) (𝓝[<] (1 : ℝ)) (𝓝 L)) :
    radOsc F θ = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  set η : ℝ := (ε : ℝ) / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hL (Metric.ball_mem_nhds L hη))
  set a : ℝ := max (1 / 2) (1 - δ / 2)
  have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr ha1)
  refine iInf_le_of_le N (iSup₂_le fun q₁ hq₁ ↦ iSup₂_le fun q₂ hq₂ ↦ ?_)
  have hN_gt : a < 1 - 1 / ((N : ℝ) + 2) := by
    have hlt : (1 : ℝ) / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith [show (1 : ℝ) / ((N : ℝ) + 1) < 1 - a from by simpa [one_div] using hN]
  have hmem_ball : ∀ q : ℝ, 1 - 1 / ((N : ℝ) + 2) < q → q < 1 →
      q ∈ Metric.ball (1 : ℝ) δ ∩ Set.Iio 1 := fun q hqa hqb ↦ by
    refine ⟨?_, hqb⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hqb), neg_sub]
    have h1 : 1 - δ / 2 ≤ a := le_max_right _ _
    linarith
  have hd1 : dist (F (polydiscRadialPoint (fun _ ↦ (q₁ : ℝ)) θ)) L < η :=
    hδ (hmem_ball q₁ hq₁.1 hq₁.2)
  have hd2 : dist (F (polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ)) L < η :=
    hδ (hmem_ball q₂ hq₂.1 hq₂.2)
  have htri : ‖F (polydiscRadialPoint (fun _ ↦ (q₁ : ℝ)) θ) -
      F (polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ)‖ ≤ (ε : ℝ) := by
    rw [← dist_eq_norm]
    dsimp [η] at hd1 hd2
    exact (dist_triangle_right _ _ L).trans (by linarith)
  calc
    ‖F (polydiscRadialPoint (fun _ ↦ (q₁ : ℝ)) θ) -
        F (polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ)‖ₑ
        = ENNReal.ofReal ‖F (polydiscRadialPoint (fun _ ↦ (q₁ : ℝ)) θ) -
            F (polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ)‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal htri
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

private lemma exists_tendsto_of_radOsc_eq_zero {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : ContinuousOn F (unitPolydisc d)) {θ : Fin d → AddCircle (1 : ℝ)}
    (hθ : radOsc F θ = 0) :
    ∃ L : ℂ, Tendsto (fun r : ℝ ↦ F (polydiscRadialPoint (fun _ ↦ r) θ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  refine cauchy_map_iff_exists_tendsto.mp ?_
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
  have hlt : radOsc F θ < ENNReal.ofReal (ε / 3) := by simp [hθ, hε]
  obtain ⟨N, hN⟩ := iInf_lt_iff.mp hlt
  let a : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have ha1 : a < 1 := by
    dsimp [a]
    have : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
    linarith
  have ha0 : 0 ≤ a := by
    dsimp [a]
    have : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have heq_path : (fun r : ℝ ↦ F (polydiscRadialPoint (fun _ ↦ r) θ)) =
      fun r : ℝ ↦ F (fun i ↦ (r : ℂ) * circleChar (θ i)) := by
    ext r; congr 1; ext i; simp [polydiscRadialPoint_apply, circleChar_def]
  have hcont_r :
      ContinuousOn (fun r : ℝ ↦ F (polydiscRadialPoint (fun _ ↦ r) θ)) (Set.Ioo a 1) := by
    rw [heq_path]
    refine hF.comp
      (continuous_pi fun _ ↦ Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun r hr ↦ mem_unitPolydisc_iff.mpr fun i ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0.trans hr.1.le), norm_circleChar,
      mul_one]
    exact hr.2
  have hbound : ∀ r₁ ∈ Set.Ioo a 1, ∀ r₂ ∈ Set.Ioo a 1,
      dist (F (polydiscRadialPoint (fun _ ↦ r₁) θ))
        (F (polydiscRadialPoint (fun _ ↦ r₂) θ)) < ε := by
    intro r₁ hr₁ r₂ hr₂
    have hq : ∀ r ∈ Set.Ioo a 1, ∃ q : ℚ, a < q ∧ (q : ℝ) < 1 ∧
        dist (F (polydiscRadialPoint (fun _ ↦ r) θ)) (F (polydiscRadialPoint (fun _ ↦ (q : ℝ)) θ)) <
          ε / 3 := by
      intro r hr
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_r.continuousAt
        (isOpen_Ioo.mem_nhds hr)) (ε / 3) (by positivity)
      set lo : ℝ := max a (r - δ / 2)
      set hi : ℝ := min 1 (r + δ / 2)
      have hlohi : lo < hi := max_lt (lt_min ha1 (by linarith [hr.1]))
        (lt_min (by linarith [hr.2]) (by linarith))
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlohi
      have hqa : a < q := (le_max_left _ _).trans_lt hqlo
      have hq1 : (q : ℝ) < 1 := hqhi.trans_le (min_le_left _ _)
      refine ⟨q, hqa, hq1, ?_⟩
      rw [dist_comm]
      exact hδ (by
        rw [Real.dist_eq, abs_lt]
        constructor
        · linarith [(le_max_right a (r - δ / 2)).trans_lt hqlo]
        · linarith [hqhi.trans_le (min_le_right 1 (r + δ / 2))])
    obtain ⟨q₁, hq₁a, hq₁b, hd₁⟩ := hq r₁ hr₁
    obtain ⟨q₂, hq₂a, hq₂b, hd₂⟩ := hq r₂ hr₂
    have hq_dist : ‖F (polydiscRadialPoint (fun _ ↦ (q₁ : ℝ)) θ) -
        F (polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ)‖ ≤ ε / 3 := by
      have hle : ‖F (polydiscRadialPoint (fun _ ↦ (q₁ : ℝ)) θ) -
          F (polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ)‖ₑ ≤ ENNReal.ofReal (ε / 3) := by
        refine le_trans ?_ hN.le
        exact le_iSup₂_of_le q₁ ⟨hq₁a, hq₁b⟩ (le_iSup₂_of_le q₂ ⟨hq₂a, hq₂b⟩ le_rfl)
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    rw [← dist_eq_norm] at hq_dist
    have h12 := dist_triangle (F (polydiscRadialPoint (fun _ ↦ r₁) θ))
      (F (polydiscRadialPoint (fun _ ↦ (q₁ : ℝ)) θ))
      (F (polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ))
    have h23 := dist_triangle (F (polydiscRadialPoint (fun _ ↦ r₁) θ))
      (F (polydiscRadialPoint (fun _ ↦ (q₂ : ℝ)) θ))
      (F (polydiscRadialPoint (fun _ ↦ r₂) θ))
    rw [dist_comm (F (polydiscRadialPoint (fun _ ↦ r₂) θ))] at hd₂
    linarith
  refine ⟨(fun r ↦ F (polydiscRadialPoint (fun _ ↦ r) θ)) '' Set.Ioo a 1,
    Filter.image_mem_map (Ioo_mem_nhdsLT ha1), ?_⟩
  rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
  exact hbound r₁ hr₁ r₂ hr₂

/-- Almost-everywhere radial convergence for every `f : PolydiscHardy p d`, `0 < p < ∞`, and
`d : ℕ`. -/
theorem ae_tendsto_radial {p : ℝ} {d : ℕ} [Fact (0 < p)] (f : PolydiscHardy p d) :
    ∀ᵐ θ : Fin d → AddCircle (1 : ℝ) ∂polydiscTorusMeasure d,
      ∃ L : ℂ, Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ))
        (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  have hp0 : 0 < p := Fact.out
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Eventually.of_forall fun θ ↦ ⟨f 0, ?_⟩
    refine tendsto_const_nhds.congr fun r ↦ ?_
    rw [Subsingleton.elim (polydiscRadialPoint (fun _ ↦ r) θ) 0]
  · let μd := polydiscTorusMeasure d
    let μ1 := polydiscTorusMeasure 1
    let sliceFun : (Fin d → AddCircle (1 : ℝ)) → (Fin 1 → ℂ) → ℂ := fun θ w ↦
      f (fun i ↦ w 0 * circleChar (θ i))
    have hslice_diff : ∀ θ : Fin d → AddCircle (1 : ℝ),
        DifferentiableOn ℂ (sliceFun θ) (unitPolydisc 1) := fun θ ↦
      f.differentiableOn.comp (differentiable_pi.mpr fun i ↦
        (differentiable_apply 0).mul (differentiable_const _)).differentiableOn fun w hw ↦
          mem_unitPolydisc_iff.mpr fun i ↦ by
            rw [norm_mul, norm_circleChar, mul_one]
            exact mem_unitPolydisc_iff.mp hw 0
    let rSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ by
      have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      dsimp [rSeq]; linarith
    have hr_lt : ∀ k : ℕ, rSeq k < 1 := fun k ↦ by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      dsimp [rSeq]; linarith
    have hr_mono : Monotone rSeq := fun j k hjk ↦ by
      dsimp [rSeq]
      have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((j : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 2)
      linarith
    have hjoint_cont : ∀ k : ℕ,
        Continuous (fun p_pair : (Fin d → AddCircle (1 : ℝ)) × (Fin 1 → AddCircle (1 : ℝ)) ↦
          ‖sliceFun p_pair.1 (polydiscRadialPoint (fun _ ↦ rSeq k) p_pair.2)‖ ^ p) := fun k ↦ by
      refine (Continuous.norm ?_).rpow_const fun _ ↦ Or.inr hp0.le
      refine f.continuousOn.comp_continuous (continuous_pi fun i ↦ ?_) fun p_pair ↦
        mem_unitPolydisc_iff.mpr fun i ↦ ?_
      · exact ((continuous_apply 0).comp ((continuous_polydiscRadialPoint (fun _ ↦ rSeq k)).comp
          continuous_snd)).mul
          (continuous_circleChar.comp ((continuous_apply i).comp continuous_fst))
      · rw [norm_mul, norm_polydiscRadialPoint_apply, abs_of_nonneg (hr_pos k).le,
          norm_circleChar, mul_one]
        exact hr_lt k
    have hmean_cont : ∀ k : ℕ,
        Continuous (fun θ : Fin d → AddCircle (1 : ℝ) ↦
          polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq k)) := fun k ↦ by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hjoint_cont k).continuousOn
      rw [continuous_iff_continuousAt]
      intro θ₀
      simp_rw [polydiscRadialMean_def]
      refine MeasureTheory.continuousAt_of_dominated (F := fun θ φ ↦
          ‖sliceFun θ (polydiscRadialPoint (fun _ ↦ rSeq k) φ)‖ ^ p)
          (bound := fun _ ↦ max M 0) ?_ ?_ (integrable_const (μ := μ1) _) ?_
      · refine Eventually.of_forall fun θ ↦ ?_
        exact ((hjoint_cont k).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun θ ↦ Eventually.of_forall fun φ ↦ ?_
        exact (hM (θ, φ) trivial).trans (le_max_left M 0)
      · refine Eventually.of_forall fun φ ↦ ?_
        exact ((hjoint_cont k).comp (continuous_id.prodMk continuous_const)).continuousAt
    let supMean : (Fin d → AddCircle (1 : ℝ)) → ℝ≥0∞ := fun θ ↦
      ⨆ k : ℕ, ENNReal.ofReal (polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq k))
    have hsup_mono : ∀ θ : Fin d → AddCircle (1 : ℝ), Monotone
        (fun k : ℕ ↦ ENNReal.ofReal (polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq k))) :=
      fun θ j k hjk ↦ ENNReal.ofReal_le_ofReal (polydiscRadialMean_mono hp0 (hslice_diff θ)
        (fun _ ↦ (hr_pos j).le) (fun _ ↦ hr_mono hjk) (fun _ ↦ hr_lt k))
    have hshift_eq : ∀ (r : ℝ) (θ : Fin d → AddCircle (1 : ℝ)) (φ : Fin 1 → AddCircle (1 : ℝ)),
        sliceFun θ (polydiscRadialPoint (fun _ ↦ r) φ) =
          f (polydiscRadialPoint (fun _ ↦ r) (fun i ↦ θ i + φ 0)) := fun r θ φ ↦ by
      dsimp only [sliceFun]
      congr 1; ext i
      rw [polydiscRadialPoint_apply, polydiscRadialPoint_apply, ← circleChar_def,
        ← circleChar_def, circleChar_add]
      ring
    have hmean_int : ∀ k : ℕ,
        ∫⁻ θ, ENNReal.ofReal (polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq k)) ∂μd ≤
          ENNReal.ofReal (‖f‖ ^ p) := by
      intro k
      have heq_int : ∫⁻ θ, ENNReal.ofReal (polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq k)) ∂μd =
          ENNReal.ofReal (∫ θ, polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq k) ∂μd) :=
        (ofReal_integral_eq_lintegral_ofReal
          ((hmean_cont k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall fun θ ↦ polydiscRadialMean_nonneg p (sliceFun θ) _)).symm
      rw [heq_int]
      refine ENNReal.ofReal_le_ofReal ?_
      have hswap : (∫ θ, polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq k) ∂μd) =
          ∫ φ, ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ rSeq k) (fun i ↦ θ i + φ 0))‖ ^ p ∂μd ∂μ1 := by
        simp_rw [polydiscRadialMean_def]
        rw [integral_integral_swap ((hjoint_cont k).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
        refine integral_congr_ae (Eventually.of_forall fun φ ↦
          integral_congr_ae (Eventually.of_forall fun θ ↦ ?_))
        dsimp only
        rw [hshift_eq]
      have htrans : ∀ φ : Fin 1 → AddCircle (1 : ℝ),
          (∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ rSeq k) (fun i ↦ θ i + φ 0))‖ ^ p ∂μd) =
            polydiscRadialMean p f (fun _ ↦ rSeq k) := fun φ ↦ by
        have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
        let τ := MeasurableEquiv.addRight (fun _ : Fin d ↦ φ 0)
        have hmp : MeasurePreserving τ μd μd := by
          dsimp [μd]; rw [polydiscTorusMeasure_def]
          exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_add_right _ (φ 0)
        have hc : (∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ rSeq k) (τ θ))‖ ^ p ∂μd) =
            ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ rSeq k) θ)‖ ^ p ∂μd :=
          hmp.integral_comp' (fun θ ↦ ‖f (polydiscRadialPoint (fun _ ↦ rSeq k) θ)‖ ^ p)
        have hc_eq : (fun θ ↦ ‖f (polydiscRadialPoint (fun _ ↦ rSeq k) (τ θ))‖ ^ p) =
            fun θ ↦ ‖f (polydiscRadialPoint (fun _ ↦ rSeq k) (fun i ↦ θ i + φ 0))‖ ^ p := rfl
        rw [hc_eq] at hc
        simpa only [polydiscRadialMean_def, μd] using hc
      rw [hswap]
      simp_rw [htrans]
      rw [integral_const, probReal_univ, one_smul]
      exact polydiscRadialMean_le_norm_rpow f fun _ ↦ ⟨(hr_pos k).le, hr_lt k⟩
    have hsup_lint : ∫⁻ θ, supMean θ ∂μd ≤ ENNReal.ofReal (‖f‖ ^ p) := by
      have hm_meas : ∀ k : ℕ, Measurable (fun θ ↦ ENNReal.ofReal
          (polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq k))) := fun k ↦
        ENNReal.measurable_ofReal.comp (hmean_cont k).measurable
      rw [lintegral_iSup hm_meas (fun j k hjk θ ↦ hsup_mono θ hjk)]
      exact iSup_le hmean_int
    have hae_fin : ∀ᵐ θ ∂μd, supMean θ < ⊤ :=
      ae_lt_top (Measurable.iSup fun k ↦ ENNReal.measurable_ofReal.comp (hmean_cont k).measurable)
        (hsup_lint.trans_lt ENNReal.ofReal_lt_top).ne
    have hae_slice : ∀ᵐ θ ∂μd, ∀ᵐ φ ∂μ1, radOsc (sliceFun θ) φ = 0 := by
      filter_upwards [hae_fin] with θ hθ_lt
      have hb_slice : SatisfiesPolydiscHardyBound p 1 (sliceFun θ) := by
        refine (satisfiesPolydiscHardyBound_iff p 1 (sliceFun θ)).mpr
          ⟨(supMean θ).toReal, fun s hs ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (hs 0).2)
        have hsk : s 0 ≤ rSeq k := by
          have hlt : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          dsimp [rSeq]
          linarith [show (1 : ℝ) / ((k : ℝ) + 1) < 1 - s 0 from by simpa [one_div] using hk]
        have hm := polydiscRadialMean_mono hp0 (hslice_diff θ) (fun _ ↦ (hs 0).1)
          (fun _ ↦ hsk) (fun _ ↦ hr_lt k)
        have hs_const : s = fun _ ↦ s 0 := funext fun i ↦ by fin_cases i; rfl
        rw [← hs_const] at hm
        refine hm.trans ?_
        have hle_sup : ENNReal.ofReal (polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq k)) ≤
            supMean θ := le_iSup (fun m ↦ ENNReal.ofReal
          (polydiscRadialMean p (sliceFun θ) (fun _ ↦ rSeq m))) k
        rwa [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hθ_lt.ne]
      let g_θ : PolydiscHardy p 1 := mkOfDifferentiableOn (sliceFun θ) (hslice_diff θ) hb_slice
      filter_upwards [ae_tendsto_radial_oneD g_θ] with φ ⟨L, hL⟩
      refine radOsc_eq_zero_of_tendsto (hL.congr' ?_)
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      exact mkOfDifferentiableOn_apply_of_mem (hslice_diff θ) hb_slice
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) φ)
    let A : Set (Fin d → AddCircle (1 : ℝ)) := {ψ | radOsc f ψ ≠ 0}
    have hA_meas : MeasurableSet A :=
      (measurable_radOsc f.continuousOn) (measurableSet_singleton (0 : ℝ≥0∞)).compl
    have hrad_shift : ∀ (θ : Fin d → AddCircle (1 : ℝ)) (φ : Fin 1 → AddCircle (1 : ℝ)),
        radOsc (sliceFun θ) φ = radOsc f (fun i ↦ θ i + φ 0) := fun θ φ ↦ by
      dsimp only [radOsc]
      congr 1; ext N; congr 1; ext q₁; congr 1; ext _; congr 1; ext q₂; congr 1; ext _
      rw [hshift_eq, hshift_eq]
    have hswap0 : ∫⁻ φ : Fin 1 → AddCircle (1 : ℝ),
          ∫⁻ θ : Fin d → AddCircle (1 : ℝ), A.indicator 1 (fun i ↦ θ i + φ 0) ∂μd ∂μ1 =
        ∫⁻ θ : Fin d → AddCircle (1 : ℝ),
          ∫⁻ φ : Fin 1 → AddCircle (1 : ℝ), A.indicator 1 (fun i ↦ θ i + φ 0) ∂μ1 ∂μd := by
      have hmeas_ind : Measurable
          (fun p_pair : (Fin 1 → AddCircle (1 : ℝ)) × (Fin d → AddCircle (1 : ℝ)) ↦
            A.indicator (1 : (Fin d → AddCircle (1 : ℝ)) → ℝ≥0∞)
              (fun i ↦ p_pair.2 i + p_pair.1 0)) :=
        (measurable_const.indicator hA_meas).comp <| measurable_pi_iff.mpr fun i ↦
          ((continuous_apply i).comp continuous_snd |>.measurable).add
            ((continuous_apply 0).comp continuous_fst |>.measurable)
      rw [← lintegral_prod (μ := μ1) (ν := μd) _ hmeas_ind.aemeasurable,
        ← lintegral_prod_symm (μ := μ1) (ν := μd) _ hmeas_ind.aemeasurable]
    have hlhs_eq : (∫⁻ φ : Fin 1 → AddCircle (1 : ℝ),
          ∫⁻ θ : Fin d → AddCircle (1 : ℝ), A.indicator 1 (fun i ↦ θ i + φ 0) ∂μd ∂μ1) = μd A := by
      have hinner : ∀ φ : Fin 1 → AddCircle (1 : ℝ),
          (∫⁻ θ : Fin d → AddCircle (1 : ℝ), A.indicator 1 (fun i ↦ θ i + φ 0) ∂μd) = μd A := by
        intro φ
        have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
        let τ := MeasurableEquiv.addRight (fun _ : Fin d ↦ φ 0)
        have hmp : MeasurePreserving τ μd μd := by
          dsimp [μd]; rw [polydiscTorusMeasure_def]
          exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_add_right _ (φ 0)
        calc
          ∫⁻ θ, A.indicator 1 (fun i ↦ θ i + φ 0) ∂μd
              = ∫⁻ θ, A.indicator 1 (τ θ) ∂μd := rfl
          _ = ∫⁻ θ, A.indicator 1 θ ∂μd :=
              hmp.lintegral_comp_emb τ.measurableEmbedding (A.indicator 1)
          _ = μd A := lintegral_indicator_one hA_meas
      simp_rw [hinner, lintegral_const, measure_univ, mul_one]
    have hrhs_eq : (∫⁻ θ : Fin d → AddCircle (1 : ℝ),
          ∫⁻ φ : Fin 1 → AddCircle (1 : ℝ), A.indicator 1 (fun i ↦ θ i + φ 0) ∂μ1 ∂μd) = 0 := by
      refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
      · have hmeas_ind : Measurable
            (fun p_pair : (Fin d → AddCircle (1 : ℝ)) × (Fin 1 → AddCircle (1 : ℝ)) ↦
              A.indicator (1 : (Fin d → AddCircle (1 : ℝ)) → ℝ≥0∞)
                (fun i ↦ p_pair.1 i + p_pair.2 0)) :=
          (measurable_const.indicator hA_meas).comp <| measurable_pi_iff.mpr fun i ↦
            ((continuous_apply i).comp continuous_fst |>.measurable).add
              ((continuous_apply 0).comp continuous_snd |>.measurable)
        exact (hmeas_ind.lintegral_prod_right').aemeasurable
      · filter_upwards [hae_slice] with θ hθ
        refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
        · refine ((measurable_const.indicator hA_meas).comp (measurable_pi_iff.mpr fun i ↦
            measurable_const.add (continuous_apply 0 |>.measurable))).aemeasurable
        · filter_upwards [hθ] with φ hφ
          have hnot : (fun i ↦ θ i + φ 0) ∉ A := by
            change ¬ radOsc f (fun i ↦ θ i + φ 0) ≠ 0
            rw [not_not, ← hrad_shift, hφ]
          simp [Set.indicator_of_notMem hnot]
    have hμA : μd A = 0 := by rw [← hlhs_eq, hswap0, hrhs_eq]
    have hae_rad0 : ∀ᵐ θ ∂μd, radOsc f θ = 0 :=
      ae_iff.mpr (by simpa [A, Classical.not_not] using hμA)
    filter_upwards [hae_rad0] with θ hθ
    exact exists_tendsto_of_radOsc_eq_zero f.continuousOn hθ

end MultiDimRadialLimits

/-! ### 2. Boundary Value, Radial Convergence, Monomial Density, Isometry, and NTBL -/

section BoundaryValueAndIsometry

/-- Canonical boundary limit function of `f : PolydiscHardy p d` on `Fin d → AddCircle (1 : ℝ)`,
defined sequentially along `r_k = 1 - 1 / (k + 2)` (so Borel measurability is automatic) and
agreeing a.e. with the radial and unrestricted product nontangential boundary limits. -/
noncomputable def boundaryValue {p : ℝ} {d : ℕ} (f : PolydiscHardy p d)
    (θ : Fin d → AddCircle (1 : ℝ)) : ℂ :=
  by
    classical
    exact if h : ∃ L : ℂ, Tendsto (fun k : ℕ ↦
        f (polydiscRadialPoint (fun _ ↦ 1 - 1 / ((k : ℝ) + 2)) θ)) atTop (𝓝 L)
      then Classical.choose h else 0

theorem boundaryValue_def {p : ℝ} {d : ℕ} (f : PolydiscHardy p d)
    (θ : Fin d → AddCircle (1 : ℝ)) :
    boundaryValue f θ =
      (by classical exact if h : ∃ L : ℂ, Tendsto (fun k : ℕ ↦
        f (polydiscRadialPoint (fun _ ↦ 1 - 1 / ((k : ℝ) + 2)) θ)) atTop (𝓝 L)
      then Classical.choose h else 0) := rfl

/-- Pointwise radial limits agree with `boundaryValue f θ` a.e. on `Fin d → AddCircle (1 : ℝ)`. -/
theorem ae_tendsto_radial_boundaryValue {p : ℝ} {d : ℕ} [Fact (0 < p)] (f : PolydiscHardy p d) :
    ∀ᵐ θ : Fin d → AddCircle (1 : ℝ) ∂polydiscTorusMeasure d,
      Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (boundaryValue f θ)) := by
  let rSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_lt : ∀ k : ℕ, rSeq k < 1 := fun k ↦ by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    dsimp [rSeq]; linarith
  have hr_tend : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hr_lt⟩
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [rSeq] using tendsto_const_nhds.sub h1
  filter_upwards [ae_tendsto_radial f] with θ ⟨L, hL⟩
  have hLseq : Tendsto (fun k : ℕ ↦ f (polydiscRadialPoint (fun _ ↦ rSeq k) θ)) atTop (𝓝 L) :=
    hL.comp hr_tend
  have hbv : boundaryValue f θ = L := by
    classical
    have hex : ∃ L' : ℂ, Tendsto (fun k : ℕ ↦ f (polydiscRadialPoint (fun _ ↦ rSeq k) θ))
        atTop (𝓝 L') := ⟨L, hLseq⟩
    change (if h : ∃ L' : ℂ, Tendsto (fun k : ℕ ↦ f (polydiscRadialPoint (fun _ ↦ rSeq k) θ))
        atTop (𝓝 L') then Classical.choose h else 0) = L
    rw [dite_eq_left hex]
    exact tendsto_nhds_unique (Classical.choose_spec hex) hLseq
  rwa [hbv]

/-- Strong measurability of `boundaryValue f` with respect to `polydiscTorusMeasure d`. -/
theorem aestronglyMeasurable_boundaryValue {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p d) :
    AEStronglyMeasurable (boundaryValue f) (polydiscTorusMeasure d) := by
  let rSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_mem : ∀ k : ℕ, ∀ _ : Fin d, rSeq k ∈ Set.Ico (0 : ℝ) 1 := fun k _ ↦ by
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    exact ⟨by dsimp [rSeq]; linarith, by dsimp [rSeq]; linarith⟩
  have hr_lt : ∀ k : ℕ, rSeq k < 1 := fun k ↦ by
    have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    dsimp [rSeq]; linarith
  have hr_tend : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hr_lt⟩
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [rSeq] using tendsto_const_nhds.sub h1
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun k θ ↦ f (polydiscRadialPoint (fun _ ↦ rSeq k) θ)) (fun k ↦ ?_) ?_
  · exact (f.continuousOn.comp_continuous (continuous_polydiscRadialPoint (fun _ ↦ rSeq k))
      (polydiscRadialPoint_mem_unitPolydisc (hr_mem k))).aestronglyMeasurable
  · filter_upwards [ae_tendsto_radial_boundaryValue f] with θ hθ
    exact hθ.comp hr_tend

private lemma integrable_productStolzMaximal_rpow {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p d) :
    Integrable (fun θ : Fin d → AddCircle (1 : ℝ) ↦
      ((productStolzMaximalE (fun _ ↦ 2) f θ).toReal) ^ p) (polydiscTorusMeasure d) ∧
    ∀ᵐ θ : Fin d → AddCircle (1 : ℝ) ∂polydiscTorusMeasure d,
      productStolzMaximalE (fun _ ↦ 2) f θ < ⊤ := by
  have hp0 : 0 < p := Fact.out
  set M := productStolzMaximalE (fun _ ↦ 2) f
  have hM_meas : Measurable M := measurable_productStolzMaximalE (fun _ ↦ 2) f
  have hlint := lintegral_productStolzMaximalE_rpow_le f (fun _ ↦ zero_le_two)
  have hlt_top : ∫⁻ θ, M θ ^ p ∂polydiscTorusMeasure d < ⊤ :=
    hlint.trans_lt (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top)
  have hae_fin_pow : ∀ᵐ θ ∂polydiscTorusMeasure d, M θ ^ p < ⊤ :=
    ae_lt_top (hM_meas.pow_const p) hlt_top.ne
  have hae_fin : ∀ᵐ θ ∂polydiscTorusMeasure d, M θ < ⊤ := by
    filter_upwards [hae_fin_pow] with θ hθ
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.top_rpow_of_pos hp0] at hθ
    exact lt_irrefl ⊤ hθ
  refine ⟨⟨((ENNReal.measurable_toReal.comp hM_meas).pow_const p).aestronglyMeasurable,
    ?_⟩, hae_fin⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun θ ↦ ‖(M θ).toReal ^ p‖ₑ) =ᵐ[polydiscTorusMeasure d] fun θ ↦ M θ ^ p := by
    filter_upwards [hae_fin] with θ hθ
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg p),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ENNReal.ofReal_toReal hθ.ne]
  rwa [lintegral_congr_ae hcongr]

/-- Integrability of `‖boundaryValue f θ‖ ^ p` on `Fin d → AddCircle (1 : ℝ)`. -/
theorem integrable_norm_boundaryValue_rpow {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p d) :
    Integrable (fun θ : Fin d → AddCircle (1 : ℝ) ↦ ‖boundaryValue f θ‖ ^ p)
      (polydiscTorusMeasure d) := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨hM_int, hae_fin⟩ := integrable_productStolzMaximal_rpow f
  refine Integrable.mono' hM_int
    ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
      (aestronglyMeasurable_boundaryValue f).norm) ?_
  filter_upwards [ae_tendsto_radial_boundaryValue f, hae_fin] with θ hθ hθ_fin
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
  have hpt : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ≤ (productStolzMaximalE (fun _ ↦ 2) f θ).toReal :=
    fun r hr ↦ by
      have hm := enorm_apply_le_productStolzMaximalE f
        (polydiscRadialPoint_mem_productStolzCone (fun _ ↦ one_lt_two) (fun _ ↦ hr) θ)
      rwa [← ofReal_norm, ← ENNReal.ofReal_toReal hθ_fin.ne,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hm
  have hbv : ‖boundaryValue f θ‖ ≤ (productStolzMaximalE (fun _ ↦ 2) f θ).toReal :=
    le_of_tendsto hθ.norm (by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr; exact hpt r hr)
  exact Real.rpow_le_rpow (_root_.norm_nonneg _) hbv hp0.le

/-- $L^p(\mathbb{T}^d)$ convergence of radial slices to `boundaryValue f` as `r → 1⁻` for all
`0 < p < ∞` and `d : ℕ`. -/
theorem tendsto_integral_radialSlice_sub_boundaryValue {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p d) :
    Tendsto (fun r : ℝ ↦ ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - boundaryValue f θ‖ ^ p
        ∂polydiscTorusMeasure d) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨hM_int, hae_fin⟩ := integrable_productStolzMaximal_rpow f
  rw [show (0 : ℝ) = ∫ _θ, (0 : ℝ) ∂polydiscTorusMeasure d by simp]
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[<] (1 : ℝ))
    (fun θ ↦ (2 : ℝ) ^ p * ((productStolzMaximalE (fun _ ↦ 2) f θ).toReal) ^ p) ?_ ?_
    (hM_int.const_mul ((2 : ℝ) ^ p)) ?_
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hc : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
        f (polydiscRadialPoint (fun _ ↦ r) θ) :=
      f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr))
    exact (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.sub (aestronglyMeasurable_boundaryValue f)).norm
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    filter_upwards [ae_tendsto_radial_boundaryValue f, hae_fin] with θ hθ hθ_fin
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    set Mθ : ℝ := (productStolzMaximalE (fun _ ↦ 2) f θ).toReal
    have hpt : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖f (polydiscRadialPoint (fun _ ↦ s) θ)‖ ≤ Mθ := fun s hs ↦ by
      have hm := enorm_apply_le_productStolzMaximalE f
        (polydiscRadialPoint_mem_productStolzCone (fun _ ↦ one_lt_two) (fun _ ↦ hs) θ)
      rwa [← ofReal_norm, ← ENNReal.ofReal_toReal hθ_fin.ne,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hm
    have h1 : ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ≤ Mθ := hpt r hr
    have h2 : ‖boundaryValue f θ‖ ≤ Mθ :=
      le_of_tendsto hθ.norm
        (by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs; exact hpt s hs)
    have hsub : ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - boundaryValue f θ‖ ≤ 2 * Mθ :=
      (norm_sub_le _ _).trans (by linarith)
    calc
      ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - boundaryValue f θ‖ ^ p
          ≤ (2 * Mθ) ^ p := Real.rpow_le_rpow (_root_.norm_nonneg _) hsub hp0.le
      _ = (2 : ℝ) ^ p * Mθ ^ p := Real.mul_rpow zero_le_two ENNReal.toReal_nonneg
  · filter_upwards [ae_tendsto_radial_boundaryValue f] with θ hθ
    have hsub : Tendsto (fun r : ℝ ↦ ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - boundaryValue f θ‖)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using (hθ.sub (tendsto_const_nhds (x := boundaryValue f θ))).norm
    rw [← Real.zero_rpow hp0.ne']
    exact ((Real.continuous_rpow_const hp0.le).tendsto 0).comp hsub

/-- **Exact boundary $L^p(\mathbb{T}^d)$ isometry** for `PolydiscHardy p d` (`0 < p < ∞`):
`∫ θ, ‖boundaryValue f θ‖ ^ p ∂polydiscTorusMeasure d = ‖f‖ ^ p`. -/
theorem integral_norm_boundaryValue_rpow {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p d) :
    ∫ θ, ‖boundaryValue f θ‖ ^ p ∂polydiscTorusMeasure d = ‖f‖ ^ p := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨hM_int, hae_fin⟩ := integrable_productStolzMaximal_rpow f
  have hlim : Tendsto (fun r : ℝ ↦ polydiscRadialMean p f (fun _ ↦ r)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, ‖boundaryValue f θ‖ ^ p ∂polydiscTorusMeasure d)) := by
    simp_rw [polydiscRadialMean_def]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun θ ↦ ((productStolzMaximalE (fun _ ↦ 2) f θ).toReal) ^ p) ?_ ?_ hM_int ?_
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      have hc : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
          ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ^ p :=
        ((f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
          (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr))).norm).rpow_const
          fun _ ↦ Or.inr hp0.le
      exact hc.aestronglyMeasurable
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      filter_upwards [hae_fin] with θ hθ_fin
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      have hm := enorm_apply_le_productStolzMaximalE f
        (polydiscRadialPoint_mem_productStolzCone (fun _ ↦ one_lt_two) (fun _ ↦ hr) θ)
      have h1 : ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ≤
          (productStolzMaximalE (fun _ ↦ 2) f θ).toReal := by
        rwa [← ofReal_norm, ← ENNReal.ofReal_toReal hθ_fin.ne,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hm
      exact Real.rpow_le_rpow (_root_.norm_nonneg _) h1 hp0.le
    · filter_upwards [ae_tendsto_radial_boundaryValue f] with θ hθ
      exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp hθ.norm
  exact tendsto_nhds_unique hlim (tendsto_polydiscRadialMean_diag f)

private lemma norm_radDil_sub_radDil_rpow {p : ℝ} {d : ℕ} [Fact (0 < p)]
    {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1)
    (f : PolydiscHardy p d) :
    ‖radDil hr₁0 hr₁1 f - radDil hr₂0 hr₂1 f‖ ^ p =
      ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r₁) θ) - f (polydiscRadialPoint (fun _ ↦ r₂) θ)‖ ^ p
        ∂polydiscTorusMeasure d := by
  have hp0 : 0 < p := Fact.out
  let g_diff : PolydiscHardy p d := radDil hr₁0 hr₁1 f - radDil hr₂0 hr₂1 f
  let F : (Fin d → ℂ) → ℂ := fun z ↦ f (fun i ↦ (r₁ : ℂ) * z i) - f (fun i ↦ (r₂ : ℂ) * z i)
  have hcl : IsCompact {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1} := by
    have heq : {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1} =
        Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) 1 := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hc_dil : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ContinuousOn (fun z : Fin d → ℂ ↦ f (fun i ↦ (r : ℂ) * z i)) {z | ∀ i, ‖z i‖ ≤ 1} :=
    fun {r} hr0 hr1 ↦ f.continuousOn.comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn
      fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact (mul_le_of_le_one_right hr0 (hz i)).trans_lt hr1
  have hF_cont : ContinuousOn F {z | ∀ i, ‖z i‖ ≤ 1} := (hc_dil hr₁0 hr₁1).sub (hc_dil hr₂0 hr₂1)
  obtain ⟨MF, hMF⟩ := hcl.exists_bound_of_continuousOn hF_cont
  have hlim_F : Tendsto (fun t : ℝ ↦ polydiscRadialMean p g_diff (fun _ ↦ t)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ p ∂polydiscTorusMeasure d)) := by
    have hcongr : (fun t : ℝ ↦ polydiscRadialMean p g_diff (fun _ ↦ t)) =ᶠ[𝓝[<] (1 : ℝ)]
        fun t : ℝ ↦ ∫ θ, ‖F (polydiscRadialPoint (fun _ ↦ t) θ)‖ ^ p ∂polydiscTorusMeasure d := by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      simp only [polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      have hmem := polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) θ
      dsimp only [g_diff, F]
      rw [sub_apply, radDil_apply_of_mem hr₁0 hr₁1 f hmem, radDil_apply_of_mem hr₂0 hr₂1 f hmem]
    refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (max MF 0) ^ p) ?_ ?_
      (integrable_const _) ?_).congr' hcongr.symm
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      exact ((hF_cont.comp_continuous (continuous_polydiscRadialPoint _) fun θ i ↦ by
        rw [norm_polydiscRadialPoint_apply, abs_of_nonneg ht.1]; exact ht.2.le).norm.rpow_const
        fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      have hmem : polydiscRadialPoint (fun _ ↦ t) θ ∈ {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1} :=
        fun i ↦ by rw [norm_polydiscRadialPoint_apply, abs_of_nonneg ht.1]; exact ht.2.le
      exact Real.rpow_le_rpow (_root_.norm_nonneg _) ((hMF _ hmem).trans (le_max_left _ _)) hp0.le
    · refine Eventually.of_forall fun θ ↦ ?_
      have hmem1 : polydiscRadialPoint (fun _ ↦ 1) θ ∈ {z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1} :=
        fun i ↦ by rw [norm_polydiscRadialPoint_apply, abs_one]
      have hmap_t : Tendsto (fun t : ℝ ↦ polydiscRadialPoint (fun _ ↦ t) θ) (𝓝[<] (1 : ℝ))
          (𝓝[{z : Fin d → ℂ | ∀ i, ‖z i‖ ≤ 1}] polydiscRadialPoint (fun _ ↦ 1) θ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · refine tendsto_pi_nhds.mpr fun i ↦ ?_
          have hc : Continuous fun t : ℝ ↦ (t : ℂ) * circleChar (θ i) := by fun_prop
          simpa [polydiscRadialPoint_apply, circleChar_def] using
            (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht i
          rw [norm_polydiscRadialPoint_apply, abs_of_nonneg ht.1]; exact ht.2.le
      exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp
        ((continuous_norm.tendsto _).comp ((hF_cont _ hmem1).tendsto.comp hmap_t))
  have heq_int : ∫ θ, ‖F (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ p ∂polydiscTorusMeasure d =
      ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r₁) θ) - f (polydiscRadialPoint (fun _ ↦ r₂) θ)‖ ^ p
        ∂polydiscTorusMeasure d := by
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F]
    have hpt1 : (fun i ↦ (r₁ : ℂ) * polydiscRadialPoint (fun _ ↦ 1) θ i) =
        polydiscRadialPoint (fun _ ↦ r₁) θ := by ext i; simp [polydiscRadialPoint_apply]
    have hpt2 : (fun i ↦ (r₂ : ℂ) * polydiscRadialPoint (fun _ ↦ 1) θ i) =
        polydiscRadialPoint (fun _ ↦ r₂) θ := by ext i; simp [polydiscRadialPoint_apply]
    rw [hpt1, hpt2]
  rw [heq_int] at hlim_F
  exact tendsto_nhds_unique (tendsto_polydiscRadialMean_diag g_diff) hlim_F

/-- **Strong radial dilation convergence** in `PolydiscHardy p d` (`0 < p < ∞`, `d : ℕ`):
`radDil hr0 hr1 f → f` as `r → 1⁻`. -/
theorem tendsto_radDil {p : ℝ} {d : ℕ} [Fact (0 < p)] (f : PolydiscHardy p d) :
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil hr.1 hr.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨hM_int, hae_fin⟩ := integrable_productStolzMaximal_rpow f
  let rSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k : ℕ, 0 ≤ rSeq k := fun k ↦ by
    have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rSeq]; linarith
  have hr_lt : ∀ k : ℕ, rSeq k < 1 := fun k ↦ by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    dsimp [rSeq]; linarith
  have hr_tend : Tendsto rSeq atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [rSeq] using tendsto_const_nhds.sub h1
  have hrpow_le : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      ‖radDil hr0 hr1 f - f‖ ^ p ≤
        ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - boundaryValue f θ‖ ^ p
          ∂polydiscTorusMeasure d := by
    intro r hr0 hr1
    rw [norm_rpow_eq_iSup]
    have : Nonempty {s : Fin d → ℝ // ∀ i, s i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
    have hs_max_ex : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i : Fin d, s i ≤ ρ := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ Fin.elim0 i⟩
      · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        let ρ : ℝ := Finset.univ.sup' hne s
        refine ⟨ρ, (hs ⟨0, hd⟩).1.trans (Finset.le_sup' s (Finset.mem_univ _)),
          (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (hs i).2,
          fun i ↦ Finset.le_sup' s (Finset.mem_univ i)⟩
    obtain ⟨ρ, hρ0, hρ1, hsρ⟩ := hs_max_ex
    set Mρ : ℝ := (((1 + ρ) / (1 - ρ)) ^ d) ^ (1 / p) * ‖f‖
    set Ms : ℝ := 2 * Mρ
    have hlim_mean : Tendsto (fun k : ℕ ↦
        polydiscRadialMean p (radDil hr0 hr1 f - radDil (hr_pos k) (hr_lt k) f) s) atTop
        (𝓝 (polydiscRadialMean p (radDil hr0 hr1 f - f) s)) := by
      simp_rw [polydiscRadialMean_def]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (max Ms 0) ^ p) (fun k ↦ ?_)
        (integrable_const _) (fun k ↦ Eventually.of_forall fun θ ↦ ?_)
        (Eventually.of_forall fun θ ↦ ?_)
      · exact (((radDil hr0 hr1 f - radDil (hr_pos k) (hr_lt k) f).continuousOn.comp_continuous
          (continuous_polydiscRadialPoint s)
          (polydiscRadialPoint_mem_unitPolydisc hs)).norm.rpow_const
          fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
        have hmem := polydiscRadialPoint_mem_unitPolydisc hs θ
        rw [sub_apply, radDil_apply_of_mem hr0 hr1 f hmem,
          radDil_apply_of_mem (hr_pos k) (hr_lt k) f hmem]
        have h1 : ‖f (fun i ↦ (r : ℂ) * polydiscRadialPoint s θ i)‖ ≤ Mρ :=
          norm_eval_le_of_le f hρ0 hρ1 fun i ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
              norm_polydiscRadialPoint_apply, abs_of_nonneg (hs i).1]
            exact (mul_le_of_le_one_left (hs i).1 hr1.le).trans (hsρ i)
        have h2 : ‖f (fun i ↦ (rSeq k : ℂ) * polydiscRadialPoint s θ i)‖ ≤ Mρ :=
          norm_eval_le_of_le f hρ0 hρ1 fun i ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos k),
              norm_polydiscRadialPoint_apply, abs_of_nonneg (hs i).1]
            exact (mul_le_of_le_one_left (hs i).1 (hr_lt k).le).trans (hsρ i)
        have h3 : ‖f (fun i ↦ (r : ℂ) * polydiscRadialPoint s θ i) -
            f (fun i ↦ (rSeq k : ℂ) * polydiscRadialPoint s θ i)‖ ≤ Ms :=
          (norm_sub_le _ _).trans (by dsimp [Ms]; linarith)
        exact Real.rpow_le_rpow (_root_.norm_nonneg _) (h3.trans (le_max_left _ _)) hp0.le
      · have hmem := polydiscRadialPoint_mem_unitPolydisc hs θ
        have harg : Tendsto (fun k : ℕ ↦ fun i : Fin d ↦ (rSeq k : ℂ) * polydiscRadialPoint s θ i)
            atTop (𝓝 (polydiscRadialPoint s θ)) := by
          refine tendsto_pi_nhds.mpr fun i ↦ ?_
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend).mul_const
            (polydiscRadialPoint s θ i)
        have hft : Tendsto (fun k : ℕ ↦ f (fun i ↦ (rSeq k : ℂ) * polydiscRadialPoint s θ i))
            atTop (𝓝 (f (polydiscRadialPoint s θ))) :=
          (f.continuousOn.continuousAt ((isOpen_unitPolydisc d).mem_nhds hmem)).tendsto.comp harg
        have hsub : Tendsto (fun k : ℕ ↦
            (radDil hr0 hr1 f - radDil (hr_pos k) (hr_lt k) f) (polydiscRadialPoint s θ)) atTop
            (𝓝 ((radDil hr0 hr1 f - f) (polydiscRadialPoint s θ))) := by
          simp_rw [sub_apply, radDil_apply_of_mem hr0 hr1 f hmem,
            radDil_apply_of_mem (hr_pos _) (hr_lt _) f hmem]
          exact tendsto_const_nhds.sub hft
        exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp hsub.norm
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ) -
          f (polydiscRadialPoint (fun _ ↦ rSeq k) θ)‖ ^ p ∂polydiscTorusMeasure d) atTop
        (𝓝 (∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - boundaryValue f θ‖ ^ p
          ∂polydiscTorusMeasure d)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun θ ↦ (2 : ℝ) ^ p * ((productStolzMaximalE (fun _ ↦ 2) f θ).toReal) ^ p)
        (fun k ↦ ?_) (hM_int.const_mul ((2 : ℝ) ^ p)) (fun k ↦ ?_) ?_
      · have hc1 : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
            f (polydiscRadialPoint (fun _ ↦ r) θ) :=
          f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
            (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨hr0, hr1⟩))
        have hc2 : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
            f (polydiscRadialPoint (fun _ ↦ rSeq k) θ) :=
          f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
            (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨hr_pos k, hr_lt k⟩))
        exact ((hc1.sub hc2).norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
      · filter_upwards [hae_fin] with θ hθ_fin
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
        set Mθ : ℝ := (productStolzMaximalE (fun _ ↦ 2) f θ).toReal
        have hpt : ∀ t ∈ Set.Ico (0 : ℝ) 1,
            ‖f (polydiscRadialPoint (fun _ ↦ t) θ)‖ ≤ Mθ := fun t ht ↦ by
          have hm := enorm_apply_le_productStolzMaximalE f
            (polydiscRadialPoint_mem_productStolzCone (fun _ ↦ one_lt_two) (fun _ ↦ ht) θ)
          rwa [← ofReal_norm, ← ENNReal.ofReal_toReal hθ_fin.ne,
            ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hm
        have h1 : ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ≤ Mθ := hpt r ⟨hr0, hr1⟩
        have h2 : ‖f (polydiscRadialPoint (fun _ ↦ rSeq k) θ)‖ ≤ Mθ :=
          hpt (rSeq k) ⟨hr_pos k, hr_lt k⟩
        have h3 : ‖f (polydiscRadialPoint (fun _ ↦ r) θ) -
            f (polydiscRadialPoint (fun _ ↦ rSeq k) θ)‖ ≤ 2 * Mθ :=
          (norm_sub_le _ _).trans (by linarith)
        calc
          ‖f (polydiscRadialPoint (fun _ ↦ r) θ) -
              f (polydiscRadialPoint (fun _ ↦ rSeq k) θ)‖ ^ p
              ≤ (2 * Mθ) ^ p := Real.rpow_le_rpow (_root_.norm_nonneg _) h3 hp0.le
          _ = (2 : ℝ) ^ p * Mθ ^ p := Real.mul_rpow zero_le_two ENNReal.toReal_nonneg
      · filter_upwards [ae_tendsto_radial_boundaryValue f] with θ hθ
        have hr_nhds : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hr_tend, Eventually.of_forall hr_lt⟩
        have hseq := hθ.comp hr_nhds
        exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp
          (tendsto_const_nhds.sub hseq).norm
    refine le_of_tendsto_of_tendsto' hlim_mean hlim_rhs fun k ↦ ?_
    rw [← norm_radDil_sub_radDil_rpow hr0 hr1 (hr_pos k) (hr_lt k) f]
    exact polydiscRadialMean_le_norm_rpow (radDil hr0 hr1 f - radDil (hr_pos k) (hr_lt k) f) hs
  rw [nhds_hasBasis f |>.tendsto_right_iff]
  intro ε hε
  filter_upwards [Ico_mem_nhdsLT zero_lt_one,
    (tendsto_integral_radialSlice_sub_boundaryValue f) (Iio_mem_nhds (Real.rpow_pos_of_pos hε p))]
    with r ⟨hr0, hr1⟩ hint_lt
  rw [dite_eq_left ⟨hr0, hr1⟩, norm_sub_rev]
  change ‖radDil hr0 hr1 f - f‖ < ε
  have h1 : ‖radDil hr0 hr1 f - f‖ ^ p < ε ^ p := (hrpow_le hr0 hr1).trans_lt hint_lt
  calc
    ‖radDil hr0 hr1 f - f‖ = (‖radDil hr0 hr1 f - f‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ < (ε ^ p) ^ (1 / p) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) h1 (by positivity)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **Polynomial norm-density in $H^p(\mathbb{T}^d)$**: for all `0 < p < ∞` and `d : ℕ`, the
complex span of `Set.range (monomial p d)` is dense in `PolydiscHardy p d`. -/
theorem dense_span_monomial (p : ℝ) (d : ℕ) [Fact (0 < p)] :
    Dense (Submodule.span ℂ (Set.range (monomial p d)) : Set (PolydiscHardy p d)) := by
  intro f
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := (nhds_hasBasis f).mem_iff.mp hU
  set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  obtain ⟨r, hr_mem, hr_dist⟩ := Filter.nonempty_of_mem <| Filter.inter_mem
    (Ioo_mem_nhdsLT zero_lt_one)
    ((nhds_hasBasis f).tendsto_right_iff.mp (tendsto_radDil f) (ε / (2 * K))
      (div_pos hε (by positivity)))
  change ‖f - if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil hr.1 hr.2 f else f‖ < ε / (2 * K)
    at hr_dist
  rw [dite_eq_left ⟨hr_mem.1.le, hr_mem.2⟩] at hr_dist
  obtain ⟨S, c, hc_dist⟩ := exists_monomial_sum_approx_radDil hr_mem.1.le hr_mem.2 f
    (ε := ε / (2 * K)) (by positivity)
  refine ⟨∑ α ∈ S, c α • monomial p d α, hεU ?_, Submodule.sum_mem _ fun α _ ↦
    Submodule.smul_mem _ (c α) (Submodule.subset_span ⟨α, rfl⟩)⟩
  change ‖f - ∑ α ∈ S, c α • monomial p d α‖ < ε
  calc
    ‖f - ∑ α ∈ S, c α • monomial p d α‖
        ≤ K * (‖f - radDil hr_mem.1.le hr_mem.2 f‖ +
            ‖radDil hr_mem.1.le hr_mem.2 f - ∑ α ∈ S, c α • monomial p d α‖) :=
          norm_sub_le_general f (radDil hr_mem.1.le hr_mem.2 f) _
    _ < K * (ε / (2 * K) + ε / (2 * K)) :=
          mul_lt_mul_of_pos_left (add_lt_add hr_dist hc_dist) hK
    _ = ε := by field_simp [hK.ne']; ring

/-- **Full unrestricted product nontangential boundary limit** for `PolydiscHardy p d` (`0 < p < ∞`,
`d : ℕ`): for almost every `θ : Fin d → AddCircle (1 : ℝ)`, `f w → boundaryValue f θ` as
`w → fun i ↦ circleChar (θ i)` simultaneously within `productStolzCone β θ` for EVERY aperture tuple
`β : Fin d → ℝ` (`∀ i, 0 < β i`). -/
theorem ae_exists_nontangential_limit {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p d) :
    ∀ᵐ θ : Fin d → AddCircle (1 : ℝ) ∂polydiscTorusMeasure d,
      ∀ β : Fin d → ℝ, (∀ i, 0 < β i) →
        Tendsto f (𝓝[productStolzCone β θ] (fun i ↦ circleChar (θ i))) (𝓝 (boundaryValue f θ)) := by
  have hcl := ae_nontangential_of_mem_closure_span_monomial f (dense_span_monomial p d f)
  filter_upwards [hcl, ae_tendsto_radial_boundaryValue f] with θ ⟨L, hL⟩ hrad
  have hrad_L : Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ))
      (𝓝[<] (1 : ℝ)) (𝓝 L) := by
    refine (hL (fun _ ↦ 2) (fun _ ↦ zero_lt_two)).comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have hc : Continuous fun r : ℝ ↦ (r : ℂ) * circleChar (θ i) := by fun_prop
      simpa [polydiscRadialPoint_apply, circleChar_def] using
        (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      exact polydiscRadialPoint_mem_productStolzCone (fun _ ↦ one_lt_two) (fun _ ↦ hr) θ
  have heq : L = boundaryValue f θ := tendsto_nhds_unique hrad_L hrad
  rwa [← heq]

end BoundaryValueAndIsometry

end PolydiscHardy
