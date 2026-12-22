module

public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.DensityEstimates
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# One-Dimensional De Giorgi Structure Theorem

This module proves the one-dimensional base case (`Module.finrank ℝ E = 1`) of De Giorgi's
structure theorem for `TauCeti.reducedBoundary`:

- At every point `x ∈ TauCeti.reducedBoundary volume Ω s`, the variation measure of
  `Ω ∩ closedBall x r` converges to `1` as `r → 0⁺`, so `{x}` has unit perimeter mass.
- `TauCeti.reducedBoundary volume Ω s` meets every compact subset of `Ω` in a finite set and is
  therefore countable.
- Pushing `TauCeti.variationMeasure volume Ω (s.indicator 1)` forward along `(↑) : Ω → E` equals
  the `0`-dimensional Euclidean Hausdorff (counting) measure restricted to
  `TauCeti.reducedBoundary volume Ω s`.

## Main declarations

- `TauCeti.tendsto_variationMeasure_closedBall_eq_one_of_finrank_eq_one`: unit closed-ball limit of
  `TauCeti.variationMeasure` at every point of `TauCeti.reducedBoundary` when `finrank ℝ E = 1`.
- `TauCeti.countable_reducedBoundary_of_finrank_eq_one`: countability of
  `TauCeti.reducedBoundary volume Ω s` when `finrank ℝ E = 1`.
- `TauCeti.map_variationMeasure_eq_restrict_of_finrank_eq_one`: exact Hausdorff (counting) measure
  representation of `TauCeti.variationMeasure` when `finrank ℝ E = 1`.
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace TestFunction LineDeriv
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions

namespace TauCeti

private lemma one_le_perimeter_ball_real {Ω : Opens ℝ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ reducedBoundary volume Ω s) {r : ℝ} (hr : 0 < r) (hrΩ : ball x r ⊆ Ω) :
    1 ≤ perimeter volume ⟨ball x r, isOpen_ball⟩ s := by
  by_contra! hlt
  have hne0 : perimeter volume ⟨ball x r, isOpen_ball⟩ s ≠ 0 := perimeter_ball_ne_zero hx hr
  have hs_nm : NullMeasurableSet s (volume.restrict (ball x r)) :=
    (nullMeasurableSet_restrict_of_mem_reducedBoundary hx).mono (Measure.restrict_mono hrΩ le_rfl)
  let t : Set ℝ := toMeasurable (volume.restrict (ball x r)) s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable _ _
  have hPt : perimeter volume ⟨ball x r, isOpen_ball⟩ t =
      perimeter volume ⟨ball x r, isOpen_ball⟩ s := perimeter_congr_ae hs_nm.toMeasurable_ae_eq
  have hu_loc : LocallyIntegrableOn (t.indicator (1 : ℝ → ℝ)) (ball x r) volume :=
    ((locallyIntegrable_const 1).indicator ht_meas).locallyIntegrableOn _
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
    (f := t.indicator (1 : ℝ → ℝ)) ((locallyIntegrable_const 1).indicator ht_meas)
  by_cases ht0 : volume (t ∩ ball x r) = 0
  · refine hne0 (hPt.symm.trans ?_)
    rw [perimeter_congr_ae (t := ∅), perimeter_empty]
    rwa [Opens.coe_mk, ae_eq_empty, Measure.restrict_apply ht_meas]
  by_cases htc0 : volume (tᶜ ∩ ball x r) = 0
  · refine hne0 (hPt.symm.trans ?_)
    rw [perimeter_congr_ae (t := univ), perimeter_univ]
    have hae : (tᶜ : Set ℝ) =ᵐ[volume.restrict (ball x r)] ∅ := by
      rwa [ae_eq_empty, Measure.restrict_apply ht_meas.compl]
    simpa [Opens.coe_mk] using hae.compl
  obtain ⟨y₁, ⟨hy₁t, hy₁B⟩, hy₁L⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ht0
    (ae_restrict_of_ae hleb)
  obtain ⟨y₂, ⟨hy₂tc, hy₂B⟩, hy₂L⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae htc0
    (ae_restrict_of_ae hleb)
  let p0 := min y₁ y₂
  let p1 := max y₁ y₂
  have hp_mono : Monotone ![p0, p1] := Fin.monotone_iff_le_succ.mpr fun i ↦ by
    fin_cases i; exact min_le_max
  have hIcc_B : Icc (![p0, p1] 0) (![p0, p1] (Fin.last 1)) ⊆ ball x r :=
    (convex_ball x r).ordConnected.out (min_rec' (· ∈ ball x r) hy₁B hy₂B)
      (max_rec' (· ∈ ball x r) hy₁B hy₂B)
  have hp_leb (i : Fin 2) : Tendsto (fun ρ ↦ ⨍ z in closedBall (![p0, p1] i) ρ,
      ‖t.indicator (1 : ℝ → ℝ) z - t.indicator 1 (![p0, p1] i)‖) (𝓝[>] 0) (𝓝 0) := by
    fin_cases i
    · rcases min_choice y₁ y₂ with h | h <;> simpa [p0, h]
    · rcases max_choice y₁ y₂ with h | h <;> simpa [p1, h]
  have hle := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn (Ω := ⟨ball x r, isOpen_ball⟩)
    hu_loc hp_mono hIcc_B hp_leb
  rw [Fin.sum_univ_one] at hle
  have hdiff : |t.indicator (1 : ℝ → ℝ) (![p0, p1] 1) - t.indicator 1 (![p0, p1] 0)| = 1 := by
    rcases le_total y₁ y₂ with h12 | h21
    · simp [p0, p1, min_eq_left h12, max_eq_right h12, hy₁t, show y₂ ∉ t from hy₂tc]
    · simp [p0, p1, min_eq_right h21, max_eq_left h21, hy₁t, show y₂ ∉ t from hy₂tc]
  rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, hdiff, ENNReal.ofReal_one,
    ← perimeter_def, hPt] at hle
  exact not_le_of_gt hlt hle

private lemma norm_setIntegral_polarDensity_closedBall_le_one_real {Ω : Opens ℝ} {s : Set ℝ}
    {x : ℝ} (hx : x ∈ reducedBoundary volume Ω s) {r : ℝ} (hr : 0 < r)
    (hrΩ : closedBall x (2 * r) ⊆ Ω) :
    ‖∫ y in ((↑) : Ω → ℝ) ⁻¹' closedBall x r, polarDensity volume Ω (s.indicator 1) y
      ∂variationMeasure volume Ω (s.indicator 1)‖ ≤ 1 := by
  obtain ⟨hu, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  set lam := variationMeasure volume Ω (s.indicator 1)
  set σ := polarDensity volume Ω (s.indicator 1)
  let g (h y : ℝ) : ℝ := Real.smoothTransition (h⁻¹ * (y - (x - r - h))) -
    Real.smoothTransition (h⁻¹ * (y - (x + r)))
  have hg_smooth {h : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (g h) :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hst_one {h p y : ℝ} (hh : 0 < h) (hp : p + h ≤ y) :
      Real.smoothTransition (h⁻¹ * (y - p)) = 1 :=
    Real.smoothTransition.one_of_one_le
      ((inv_mul_cancel₀ hh.ne').symm.trans_le (by gcongr; linarith))
  have hst_zero {h p y : ℝ} (hh : 0 < h) (hp : y ≤ p) :
      Real.smoothTransition (h⁻¹ * (y - p)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le) (by linarith))
  have hg_supp {h : ℝ} (hh : 0 < h) : Function.support (g h) ⊆ ball x (r + 2 * h) :=
    Function.support_subset_iff'.mpr fun y hy ↦ by
      rcases not_and_or.mp (Real.ball_eq_Ioo x (r + 2 * h) ▸ hy) with hyl | hyr
      · simp [g, hst_zero hh (by linarith : y ≤ x - r - h), hst_zero hh (by linarith : y ≤ x + r)]
      · simp [g, hst_one hh (by linarith : x - r - h + h ≤ y),
          hst_one hh (by linarith : x + r + h ≤ y)]
  have hg_one {h : ℝ} (hh : 0 < h) : EqOn (g h) 1 (closedBall x r) := fun y hy ↦ by
    rw [Real.closedBall_eq_Icc] at hy
    simp [g, hst_one hh (by linarith [hy.1] : x - r - h + h ≤ y), hst_zero hh hy.2]
  have hg_01 {h : ℝ} (hh : 0 < h) (y : ℝ) : g h y ∈ Icc 0 1 :=
    ⟨by dsimp [g]; linarith [Real.smoothTransition.monotone (show h⁻¹ * (y - (x + r)) ≤
          h⁻¹ * (y - (x - r - h)) by gcongr; linarith)],
     by dsimp [g]; linarith [Real.smoothTransition.le_one (h⁻¹ * (y - (x - r - h))),
          Real.smoothTransition.nonneg (h⁻¹ * (y - (x + r)))]⟩
  have hpair_le {h : ℝ} (hh : 0 < h) (hhr : h < r / 2) : |∫ y : Ω, g h y * σ y ∂lam| ≤ 1 := by
    have hts : tsupport (g h) ⊆ closedBall x (2 * r) :=
      (closure_mono (hg_supp hh)).trans (closure_ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)))
    let T : 𝓓(Ω, ℝ) := ⟨g h, hg_smooth,
      (isCompact_closedBall x (2 * r)).of_isClosed_subset (isClosed_tsupport _) hts,
      hts.trans hrΩ⟩
    have hT_apply (z : ℝ) : T z = g h z := rfl
    have hid := integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity hu hfin T 1
    have hinner : (∫ y : Ω, T y * ⟪(1 : ℝ), σ y⟫ ∂lam) = ∫ y : Ω, g h y * σ y ∂lam :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by simp [hT_apply, inner])
    rw [← abs_neg, ← hinner, ← hid]
    have hstep (p y : ℝ) : HasDerivAt (fun z ↦ Real.smoothTransition (h⁻¹ * (z - p)))
        (h⁻¹ * deriv Real.smoothTransition (h⁻¹ * (y - p))) y :=
      (((hasDerivAt_id y).sub_const p).const_mul h⁻¹).smoothTransition.congr_deriv
        (by rw [id, mul_one, mul_comm])
    have hd (y : ℝ) : lineDeriv ℝ (T : ℝ → ℝ) y 1 =
        h⁻¹ * deriv Real.smoothTransition (h⁻¹ * (y - (x - r - h))) -
        h⁻¹ * deriv Real.smoothTransition (h⁻¹ * (y - (x + r))) := by
      have hT_fn : (T : ℝ → ℝ) = g h := rfl
      rw [← lineDerivOp_apply, lineDerivOp_one_apply_eq_deriv, hT_fn]
      exact ((hstep (x - r - h) y).sub (hstep (x + r) y)).deriv
    have hu_cb : IntegrableOn (s.indicator (1 : ℝ → ℝ)) (closedBall x (2 * r)) volume :=
      hu.integrableOn_compact_subset hrΩ (isCompact_closedBall x (2 * r))
    have hk_int (p : ℝ) (hp : closedBall p h ⊆ closedBall x (2 * r)) : Integrable
        (fun y ↦ h⁻¹ * deriv Real.smoothTransition (h⁻¹ * (y - p)) * s.indicator 1 y) := by
      have hi := Real.smoothTransition.integrable_mul_deriv_mul_sub_smul
        (inv_pos.mpr hh) (a := p) (by simpa only [inv_inv] using hu_cb.mono_set hp)
      exact hi.congr (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
    have hp1 : closedBall (x - r - h) h ⊆ closedBall x (2 * r) := fun _ hy ↦ by
      rw [Real.closedBall_eq_Icc] at hy ⊢; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hp2 : closedBall (x + r) h ⊆ closedBall x (2 * r) := fun _ hy ↦ by
      rw [Real.closedBall_eq_Icc] at hy ⊢; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hk_bounds (p : ℝ) (hp : closedBall p h ⊆ closedBall x (2 * r)) :
        0 ≤ ∫ y, h⁻¹ * deriv Real.smoothTransition (h⁻¹ * (y - p)) * s.indicator 1 y ∧
        (∫ y, h⁻¹ * deriv Real.smoothTransition (h⁻¹ * (y - p)) * s.indicator 1 y) ≤ 1 := by
      have hnn (y : ℝ) : 0 ≤ h⁻¹ * deriv Real.smoothTransition (h⁻¹ * (y - p)) :=
        mul_nonneg (inv_nonneg.mpr hh.le) Real.smoothTransition.monotone.deriv_nonneg
      have hk1 : Integrable (fun y ↦ h⁻¹ * deriv Real.smoothTransition (h⁻¹ * (y - p))) := by
        simpa using Real.smoothTransition.integrable_mul_deriv_mul_sub_smul (inv_pos.mpr hh)
          (u := fun _ : ℝ ↦ (1 : ℝ)) (integrableOn_const measure_closedBall_lt_top.ne) (a := p)
      refine ⟨integral_nonneg fun y ↦ mul_nonneg (hnn y)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) y), ?_⟩
      rw [← Real.smoothTransition.integral_mul_deriv_mul_sub p (inv_pos.mpr hh)]
      refine integral_mono (hk_int p hp) hk1 fun y ↦ ?_
      by_cases hys : y ∈ s <;> simp [hys, hnn y]
    simp_rw [hd, sub_mul]
    rw [integral_sub (hk_int _ hp1) (hk_int _ hp2), abs_le]
    exact ⟨by linarith [(hk_bounds _ hp1).1, (hk_bounds _ hp2).2],
      by linarith [(hk_bounds _ hp1).2, (hk_bounds _ hp2).1]⟩
  have hint_σ : IntegrableOn σ (((↑) : Ω → ℝ) ⁻¹' closedBall x (2 * r)) lam :=
    (locallyIntegrable_polarDensity : LocallyIntegrable σ lam).integrableOn_isCompact
      (Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x (2 * r))
        (by rwa [Subtype.range_coe]))
  have hlim : Tendsto (fun h ↦ ∫ y : Ω, g (h / 2) y * σ y ∂lam) (𝓝[>] 0)
      (𝓝 (∫ y in ((↑) : Ω → ℝ) ⁻¹' closedBall x r, σ y ∂lam)) := by
    simpa only [smul_eq_mul] using
      tendsto_integral_smul_of_cutoff (g := σ) measurable_subtypeVal hr
        (by simpa [two_mul] using hint_σ) (ψ := fun ε ↦ g (ε / 2))
        (fun _ _ ↦ hg_smooth.continuous.measurable)
        (fun ε hε y ↦ abs_le.mpr ⟨by linarith [(hg_01 (half_pos hε) y).1],
          (hg_01 (half_pos hε) y).2⟩)
        (fun ε hε ↦ hg_one (half_pos hε))
        (fun ε hε ↦ by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hg_supp (half_pos hε))
  rw [Real.norm_eq_abs]
  refine le_of_tendsto ((continuous_abs.tendsto _).comp hlim) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  exact hpair_le (half_pos hε.1) (by linarith [hε.2])

private lemma tendsto_variationMeasure_closedBall_eq_one_real {Ω : Opens ℝ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ reducedBoundary volume Ω s) :
    Tendsto (fun r ↦ variationMeasure volume Ω (s.indicator 1)
      (((↑) : Ω → ℝ) ⁻¹' closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hu, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  obtain ⟨r₀, hr₀, hr₀Ω⟩ :=
    nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  set lam := variationMeasure volume Ω (s.indicator 1)
  have hlow : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 ≤ lam (((↑) : Ω → ℝ) ⁻¹' closedBall x r) := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hbΩ : ball x r ⊆ Ω := (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hr.2.le)).trans hr₀Ω
    calc (1 : ℝ≥0∞) ≤ perimeter volume ⟨ball x r, isOpen_ball⟩ s :=
          one_le_perimeter_ball_real hx hr.1 hbΩ
      _ = lam (((↑) : Ω → ℝ) ⁻¹' ball x r) := by
          rw [perimeter_def, ← variationMeasure_preimage_coe hu hfin
            (U := ⟨ball x r, isOpen_ball⟩) hbΩ, Opens.coe_mk]
      _ ≤ lam (((↑) : Ω → ℝ) ⁻¹' closedBall x r) :=
          measure_mono (preimage_mono ball_subset_closedBall)
  have hup_t (t : ℝ≥0) (ht : 1 < t) :
      limsup (fun r ↦ lam (((↑) : Ω → ℝ) ⁻¹' closedBall x r)) (𝓝[>] 0) ≤ t := by
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ fun _ ↦ zero_le) ?_
    filter_upwards [eventually_variationMeasure_closedBall_le_mul_enorm_setIntegral hx ht,
      Ioo_mem_nhdsGT (half_pos hr₀)] with r hr1 hr2
    have hnle := norm_setIntegral_polarDensity_closedBall_le_one_real hx hr2.1
      ((closedBall_subset_closedBall (by linarith [hr2.2])).trans hr₀Ω)
    have henorm : ‖∫ y in ((↑) : Ω → ℝ) ⁻¹' closedBall x r,
        polarDensity volume Ω (s.indicator 1) y ∂lam‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hnle
    exact hr1.trans ((mul_le_mul_right henorm _).trans_eq (mul_one _))
  have hlimsup : limsup (fun r ↦ lam (((↑) : Ω → ℝ) ⁻¹' closedBall x r)) (𝓝[>] 0) ≤ 1 := by
    have ht_coe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) (𝓝[>] 1) (𝓝 (1 : ℝ≥0)) :=
      ENNReal.tendsto_coe.mpr (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [ENNReal.coe_one] at ht_coe
    exact ge_of_tendsto ht_coe (eventually_mem_nhdsWithin.mono hup_t)
  exact tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le (isCoboundedUnder_ge_of_le _ fun _ ↦ le_top) hlow) hlimsup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unit perimeter density in dimension one.** When `Module.finrank ℝ E = 1`, at every point
`x ∈ TauCeti.reducedBoundary volume Ω s`, the variation measure of `Ω ∩ closedBall x r` converges
to `1` as `r → 0⁺`. -/
theorem tendsto_variationMeasure_closedBall_eq_one_of_finrank_eq_one (h1 : finrank ℝ E = 1)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    Tendsto (fun r ↦ variationMeasure volume Ω (s.indicator 1)
      (((↑) : Ω → E) ⁻¹' closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
  let e : ℝ ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (by rw [finrank_self, h1]))).repr.trans
      (stdOrthonormalBasis ℝ E).repr.symm
  have hxR :
      e.symm x ∈ reducedBoundary volume (Opens.comap (ContinuousMap.ofClass e) Ω) (e ⁻¹' s) :=
    (mem_reducedBoundary_preimage_lie e e.measurePreserving).mpr (by simpa using hx)
  refine (tendsto_variationMeasure_closedBall_eq_one_real hxR).congr fun r ↦ ?_
  simpa using
    variationMeasure_preimage_closedBall_preimage_lie e e.measurePreserving Ω s (e.symm x) r

private lemma variationMeasure_singleton_eq_one_of_finrank_eq_one (h1 : finrank ℝ E = 1)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    variationMeasure volume Ω (s.indicator 1) {⟨x, reducedBoundary_subset hx⟩} = 1 := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure volume Ω (s.indicator 1)
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  let S : ℝ → Set Ω := fun r ↦ ((↑) : Ω → E) ⁻¹' closedBall x r
  have hS_meas (r : ℝ) : MeasurableSet (S r) :=
    (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet
  have hS_comp : IsCompact (S r₀) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x r₀)
      (by rwa [Subtype.range_coe])
  have hinter : (⋂ r > (0 : ℝ), S r) = {⟨x, reducedBoundary_subset hx⟩} := by
    ext y
    simp only [mem_iInter₂, S, mem_preimage, mem_closedBall, mem_singleton_iff, Subtype.ext_iff]
    exact ⟨fun h ↦ dist_le_zero.mp (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ h r hr),
      fun h _ hr ↦ by rw [h, dist_self]; exact hr.le⟩
  have ht2 : Tendsto (fun r ↦ lam (S r)) (𝓝[>] 0) (𝓝 (lam {⟨x, reducedBoundary_subset hx⟩})) :=
    hinter ▸ tendsto_measure_biInter_gt (fun r _ ↦ (hS_meas r).nullMeasurableSet)
      (fun _ _ _ hle ↦ preimage_mono (closedBall_subset_closedBall hle))
      ⟨r₀, hr₀, hS_comp.measure_lt_top.ne⟩
  exact tendsto_nhds_unique ht2 (tendsto_variationMeasure_closedBall_eq_one_of_finrank_eq_one h1 hx)

private lemma finite_reducedBoundary_inter_isCompact_of_finrank_eq_one (h1 : finrank ℝ E = 1)
    {Ω : Opens E} {s : Set E} {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    (reducedBoundary volume Ω s ∩ K).Finite := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure volume Ω (s.indicator 1)
  let KΩ : Set Ω := ((↑) : Ω → E) ⁻¹' K
  have hKΩ_comp : IsCompact KΩ :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])
  have hKΩ_fin : lam KΩ < ∞ := hKΩ_comp.measure_lt_top
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((lam KΩ).toReal + 1)
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  let FΩ : Finset Ω := F.attach.map ⟨fun z ↦ ⟨z.val, reducedBoundary_subset (hFsub z.property).1⟩,
    fun _ _ hab ↦ Subtype.ext (by simpa using hab)⟩
  have hsum : (N : ℝ≥0∞) ≤ lam KΩ := by
    calc (N : ℝ≥0∞) = ∑ _ ∈ FΩ, (1 : ℝ≥0∞) := by simp [FΩ, hFcard]
      _ = ∑ y ∈ FΩ, lam {y} := Finset.sum_congr rfl fun y hy ↦ by
          rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
          exact (variationMeasure_singleton_eq_one_of_finrank_eq_one h1 (hFsub z.property).1).symm
      _ = lam (FΩ : Set Ω) := sum_measure_singleton
      _ ≤ lam KΩ := measure_mono fun y hy ↦ by
          rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩; exact (hFsub z.property).2
  have hle_real := ENNReal.toReal_mono hKΩ_fin.ne hsum
  rw [ENNReal.toReal_natCast] at hle_real; linarith

/-- **Countability of the one-dimensional reduced boundary.** When `Module.finrank ℝ E = 1`,
`TauCeti.reducedBoundary volume Ω s` is countable for every open set `Ω ⊆ E` and subset `s ⊆ E`. -/
theorem countable_reducedBoundary_of_finrank_eq_one (h1 : finrank ℝ E = 1) (Ω : Opens E)
    (s : Set E) : (reducedBoundary volume Ω s).Countable := by
  have := Ω.isOpen.locallyCompactSpace
  let K : ℕ → Set Ω := CompactExhaustion.choice Ω
  have hsub : reducedBoundary volume Ω s ⊆
      ⋃ n : ℕ, reducedBoundary volume Ω s ∩ ((↑) : Ω → E) '' K n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp
      ((CompactExhaustion.choice Ω).iUnion_eq ▸ mem_univ (⟨x, reducedBoundary_subset hx⟩ : Ω))
    exact mem_iUnion.mpr ⟨n, hx, ⟨x, reducedBoundary_subset hx⟩, hn, rfl⟩
  exact Countable.mono hsub <| countable_iUnion fun n ↦
    (finite_reducedBoundary_inter_isCompact_of_finrank_eq_one h1
      (((CompactExhaustion.choice Ω).isCompact n).image continuous_subtypeVal)
      (Subtype.coe_image_subset _ _)).countable

/-- **One-dimensional De Giorgi measure representation.** When `Module.finrank ℝ E = 1`, pushing
`TauCeti.variationMeasure volume Ω (s.indicator 1)` forward along `(↑) : Ω → E` equals
`μHE[Module.finrank ℝ E - 1]` (counting measure) restricted to
`TauCeti.reducedBoundary volume Ω s`. -/
theorem map_variationMeasure_eq_restrict_of_finrank_eq_one (h1 : finrank ℝ E = 1)
    (Ω : Opens E) (s : Set E) :
    Measure.map ((↑) : Ω → E) (variationMeasure volume Ω (s.indicator 1)) =
      μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s) := by
  set lam := variationMeasure volume Ω (s.indicator 1)
  set R := reducedBoundary volume Ω s
  have hcnt := countable_reducedBoundary_of_finrank_eq_one h1 Ω s
  rw [show finrank ℝ E - 1 = 0 by omega, Measure.euclideanHausdorffMeasure_zero,
    hausdorffMeasure_zero_eq_count]
  ext A hA
  rw [Measure.map_apply measurable_subtypeVal hA, Measure.restrict_apply hA]
  have hsub_compl : (((↑) : Ω → E) ⁻¹' A) \ (((↑) : Ω → E) ⁻¹' (A ∩ R)) ⊆
      {y : Ω | (y : E) ∉ R} := fun _ ⟨hyA, hyAR⟩ hyR ↦ hyAR ⟨hyA, hyR⟩
  have hdiff0 : lam ((((↑) : Ω → E) ⁻¹' A) \ (((↑) : Ω → E) ⁻¹' (A ∩ R))) = 0 :=
    measure_mono_null hsub_compl (ae_iff.mp ae_mem_reducedBoundary)
  have heq_m : lam (((↑) : Ω → E) ⁻¹' A) = lam (((↑) : Ω → E) ⁻¹' (A ∩ R)) := by
    have hadd := measure_inter_add_sdiff (μ := lam) (s := ((↑) : Ω → E) ⁻¹' A)
      (t := ((↑) : Ω → E) ⁻¹' (A ∩ R))
      ((hA.inter measurableSet_reducedBoundary_measurability).preimage measurable_subtypeVal)
    rwa [inter_eq_right.mpr (preimage_mono inter_subset_left), hdiff0, add_zero, eq_comm] at hadd
  rw [heq_m]
  let S : Set Ω := ((↑) : Ω → E) ⁻¹' (A ∩ R)
  have himg : ((↑) : Ω → E) '' S = A ∩ R := image_preimage_eq_of_subset <| by
    rw [Subtype.range_coe]; exact inter_subset_right.trans reducedBoundary_subset
  have : Countable S := (countable_of_injective_of_countable_image Subtype.val_injective.injOn
    (himg ▸ hcnt.mono inter_subset_right)).to_subtype
  have hdisj : Pairwise fun a b : S ↦ Disjoint ({a.val} : Set Ω) {b.val} :=
    fun _ _ hab ↦ Set.disjoint_singleton.mpr fun h ↦ hab (Subtype.ext h)
  rw [show ((↑) : Ω → E) ⁻¹' (A ∩ R) = S from rfl, ← himg,
    Measure.count_injective_image Subtype.val_injective,
    show S = ⋃ y : S, ({y.val} : Set Ω) by ext; simp,
    measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _),
    measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _)]
  exact tsum_congr fun y ↦ by
    rw [variationMeasure_singleton_eq_one_of_finrank_eq_one h1 y.property.2,
        Measure.count_singleton]

end TauCeti
