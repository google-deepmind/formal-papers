/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.Defs
public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Singular First-Order Flux ODEs for Degenerate Traveling Waves

Theory of the singular first-order reduction

`z'(φ) = h(φ) - c - (D(φ) g(φ)) / z(φ)`, `z(φ) < 0` on `(p, q)`,

on a compact interval `[p, q]` (`p < q`) with `h, D, g ∈ C⁰[p, q]` and `D g > 0` on `(p, q)`:

1. **Dini derivatives, difference quotients, and Marcelli–Papalini integrability**: bridges
   between `Real.upperRightDini`/`Real.lowerRightDini` and `ODE.diffQuot`, `L¹` integrability of
   `s ↦ F s / (s - p)` when `upperRightDini F p < ⊤`, and right-differentiability of `D * g` at a
   zero of `D`.
2. **Comparison and uniqueness at the right endpoint `q`**: backward uniqueness from `z₁ q = z₂ q`,
   backward barrier comparison, and speed/terminal-value monotonicity.
3. **Existence and stability for all `c ∈ ℝ` and `ℓ ≤ 0`**: pointwise convergence stability
   (`ODE.singularFlux_of_tendsto`), nonautonomous Picard construction and continuous extension for
   `ℓ < 0`, monotone limit construction for `ℓ = 0`, and canonical selection `ODE.singularFlux`.

Threshold speed bounds, characterization of `c_*`, and critical boundary slope asymptotics appear
in `PaperLib.Analysis.ODE.DegenerateWavefront.Threshold`.

## Main declarations

* `ODE.diffQuot_eq_slope`, `ODE.upperRightDini_eq_limsup_diffQuot`,
  `ODE.lowerRightDini_eq_liminf_diffQuot`,
  `ODE.intervalIntegrable_div_sub_of_upperRightDini_lt_top`,
  `ODE.hasDerivWithinAt_mul_zero_of_left_zero`,
  `ODE.upperRightDini_mul_lt_top_of_hasDerivWithinAt_zero`: Dini derivative and difference-quotient
  integrability API.
* `ODE.eqOn_of_singularFlux_right_eq`, `ODE.le_of_singularFlux_barrier_right`,
  `ODE.singularFlux_mono_speed`, `ODE.singularFlux_strict_of_lt_speed_or_right`: backward
  comparison, uniqueness, and strict monotonicity.
* `ODE.singularFlux_of_tendsto`, `ODE.exists_singularFlux_of_neg`,
  `ODE.exists_singularFlux_of_zero`, `ODE.existsUnique_singularFlux_of_nonpos`, `ODE.singularFlux`,
  `ODE.singularFlux_spec`, `ODE.eqOn_singularFlux`: stability, existence, uniqueness, and canonical
  selection for `z q = ℓ ≤ 0`.

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Set Topology
open scoped NNReal

noncomputable section

namespace ODE

/-! ### 1. Dini Derivatives, Difference Quotients, and Integrability -/

section DiniHelpers

/-- `ODE.diffQuot` coincides with Mathlib's `slope`. -/
theorem diffQuot_eq_slope (F : ℝ → ℝ) (p s : ℝ) : diffQuot F p s = slope F p s := by
  rw [diffQuot_def, slope_def_field]

/-- The upper right Dini derivative equals the right `limsup` of `ODE.diffQuot`. -/
theorem upperRightDini_eq_limsup_diffQuot (F : ℝ → ℝ) (p : ℝ) :
    Real.upperRightDini F p =
      Filter.limsup (fun s ↦ ((diffQuot F p s : ℝ) : EReal)) (𝓝[>] p) := by
  rw [Real.upperRightDini_def]; simp_rw [diffQuot_eq_slope]

/-- The lower right Dini derivative equals the right `liminf` of `ODE.diffQuot`. -/
theorem lowerRightDini_eq_liminf_diffQuot (F : ℝ → ℝ) (p : ℝ) :
    Real.lowerRightDini F p =
      Filter.liminf (fun s ↦ ((diffQuot F p s : ℝ) : EReal)) (𝓝[>] p) := by
  rw [Real.lowerRightDini_def]; simp_rw [diffQuot_eq_slope]

/-- A uniform lower bound on `ODE.diffQuot F p` over `(p, q]` yields a lower bound on
`Real.lowerRightDini F p`. -/
theorem le_lowerRightDini_of_le_diffQuot {F : ℝ → ℝ} {p q κ : ℝ} (hpq : p < q)
    (h : ∀ s ∈ Ioc p q, κ ≤ diffQuot F p s) : (κ : EReal) ≤ Real.lowerRightDini F p := by
  rw [lowerRightDini_eq_liminf_diffQuot]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hpq] with s hs
  exact EReal.coe_le_coe_iff.mpr (h s (Ioo_subset_Ioc_self hs))

/-- A uniform upper bound on `ODE.diffQuot F p` over `(p, q]` yields an upper bound on
`Real.upperRightDini F p`. -/
theorem upperRightDini_le_of_diffQuot_le {F : ℝ → ℝ} {p q M : ℝ} (hpq : p < q)
    (h : ∀ s ∈ Ioc p q, diffQuot F p s ≤ M) : Real.upperRightDini F p ≤ (M : EReal) := by
  rw [upperRightDini_eq_limsup_diffQuot]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hpq] with s hs
  exact EReal.coe_le_coe_iff.mpr (h s (Ioo_subset_Ioc_self hs))

/-- If `F` is continuous on `[p, q]` (`p < q`) and `Real.upperRightDini F p < ⊤`, then
`ODE.diffQuot F p` is bounded above on `(p, q]`. -/
theorem exists_bddAbove_diffQuot_of_upperRightDini_lt_top {F : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hF : ContinuousOn F (Icc p q)) (htop : Real.upperRightDini F p < ⊤) :
    ∃ M : ℝ, ∀ s ∈ Ioc p q, diffQuot F p s ≤ M := by
  rw [upperRightDini_eq_limsup_diffQuot] at htop
  let L := Filter.limsup (fun s ↦ ((diffQuot F p s : ℝ) : EReal)) (𝓝[>] p); let M₀ := L.toReal + 1
  have hL_lt : L < (M₀ : EReal) := by
    by_cases hbot : L = ⊥
    · rw [hbot]; exact EReal.bot_lt_coe M₀
    · have heq : L = (L.toReal : EReal) := (EReal.coe_toReal htop.ne hbot).symm
      rw [heq, EReal.coe_lt_coe_iff]; dsimp [M₀]; linarith
  obtain ⟨u, hpu, hu⟩ := (nhdsGT_basis p).eventually_iff.mp
    (Filter.eventually_lt_of_limsup_lt hL_lt (by isBoundedDefault))
  let r₀ : ℝ := (p + min q u) / 2
  have hr₀_gt : p < r₀ := by dsimp [r₀]; linarith [lt_min hpq hpu]
  have hr₀_lt_u : r₀ < u := by dsimp [r₀]; linarith [min_le_right q u, lt_min hpq hpu]
  have hcont_dq : ContinuousOn (diffQuot F p) (Icc r₀ q) :=
    (((hF.mono (Icc_subset_Icc hr₀_gt.le le_rfl)).sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const)
      fun s hs ↦ sub_ne_zero.mpr (hr₀_gt.trans_le hs.1).ne').congr fun s _ ↦ diffQuot_def F p s
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hcont_dq
  refine ⟨max M₀ M₁, fun s hs ↦ (lt_or_ge s r₀).elim
    (fun hlt ↦ (EReal.coe_lt_coe_iff.mp (hu ⟨hs.1, hlt.trans hr₀_lt_u⟩)).le.trans
      (le_max_left _ _))
    (fun hge ↦ (hM₁ ⟨s, ⟨hge, hs.2⟩, rfl⟩).trans (le_max_right _ _))⟩

/-- Boundedness above of `ODE.diffQuot F p '' Ioc p q` under `Real.upperRightDini F p < ⊤`. -/
theorem bddAbove_diffQuot_of_upperRightDini_lt_top {F : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hF : ContinuousOn F (Icc p q)) (htop : Real.upperRightDini F p < ⊤) :
    BddAbove (diffQuot F p '' Ioc p q) :=
  let ⟨M, hM⟩ := exists_bddAbove_diffQuot_of_upperRightDini_lt_top hpq hF htop
  ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s hs⟩

/-- If `F` is continuous on `[p, q]`, vanishes at `p`, is nonnegative on `(p, q]`, and
`ODE.diffQuot F p` is bounded above by `M` on `(p, q]`, then `s ↦ F s / (s - p)` is interval
integrable on `[p, φ]` for every `φ ∈ [p, q]`. -/
theorem intervalIntegrable_div_sub_of_bddAbove {F : ℝ → ℝ} {p q M : ℝ}
    (hF : ContinuousOn F (Icc p q)) (hFp : F p = 0) (hF_nn : ∀ s ∈ Ioc p q, 0 ≤ F s)
    (hM : ∀ s ∈ Ioc p q, diffQuot F p s ≤ M) {φ : ℝ} (hφ : φ ∈ Icc p q) :
    IntervalIntegrable (fun s ↦ F s / (s - p)) volume p φ := by
  rcases hφ.1.eq_or_lt with rfl | hpφ
  · exact IntervalIntegrable.refl
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpφ.le]
    have hcont : ContinuousOn (fun s ↦ F s / (s - p)) (Ioc p φ) :=
      (hF.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hφ.2))).div
        (continuousOn_id.sub continuousOn_const) fun s hs ↦ sub_ne_zero.mpr hs.1.ne'
    refine (integrableOn_const (C := max M 0) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_mem := Ioc_subset_Ioc_right hφ.2 hs
    rw [Real.norm_of_nonneg (div_nonneg (hF_nn s hs_mem) (sub_pos.mpr hs.1).le)]
    have hle : F s / (s - p) ≤ M := by
      have hd := hM s hs_mem; rwa [diffQuot_def, hFp, sub_zero] at hd
    exact hle.trans (le_max_left M 0)

/-- If `F` is continuous on `[p, q]` (`p < q`), vanishes at `p`, is nonnegative on `(p, q]`, and
satisfies `Real.upperRightDini F p < ⊤`, then `s ↦ F s / (s - p)` is interval integrable on
`[p, φ]` for every `φ ∈ [p, q]`. -/
theorem intervalIntegrable_div_sub_of_upperRightDini_lt_top {F : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hF : ContinuousOn F (Icc p q)) (hFp : F p = 0) (hF_nn : ∀ s ∈ Ioc p q, 0 ≤ F s)
    (htop : Real.upperRightDini F p < ⊤) {φ : ℝ} (hφ : φ ∈ Icc p q) :
    IntervalIntegrable (fun s ↦ F s / (s - p)) volume p φ :=
  let ⟨_, hM⟩ := exists_bddAbove_diffQuot_of_upperRightDini_lt_top hpq hF htop
  intervalIntegrable_div_sub_of_bddAbove hF hFp hF_nn hM hφ

/-- Mean-value integral of `F s / (s - p)` over `[p, φ]` is bounded above by the supremum of
`ODE.diffQuot F p` on `(p, q]`. -/
theorem inv_mul_integral_div_sub_le_sSup_diffQuot {F : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hF : ContinuousOn F (Icc p q)) (hFp : F p = 0) (hF_nn : ∀ s ∈ Ioc p q, 0 ≤ F s)
    (htop : Real.upperRightDini F p < ⊤) {φ : ℝ} (hφ : φ ∈ Ioc p q) :
    (φ - p)⁻¹ * ∫ s in p..φ, F s / (s - p) ≤ sSup (diffQuot F p '' Ioc p q) := by
  have hbdd := bddAbove_diffQuot_of_upperRightDini_lt_top hpq hF htop
  let S := sSup (diffQuot F p '' Ioc p q)
  have hle : ∫ s in p..φ, F s / (s - p) ≤ ∫ _ in p..φ, S := by
    refine intervalIntegral.integral_mono_on hφ.1.le
      (intervalIntegrable_div_sub_of_upperRightDini_lt_top
        hpq hF hFp hF_nn htop (Ioc_subset_Icc_self hφ))
      intervalIntegrable_const fun s hs ↦ ?_
    rcases hs.1.eq_or_lt with rfl | hps
    · have hq_nn : 0 ≤ diffQuot F p q := by
        rw [diffQuot_def, hFp, sub_zero]
        exact div_nonneg (hF_nn q ⟨hpq, le_rfl⟩) (sub_nonneg.mpr hpq.le)
      simpa [hFp] using hq_nn.trans (le_csSup hbdd ⟨q, ⟨hpq, le_rfl⟩, rfl⟩)
    · have hd : diffQuot F p s ≤ S := le_csSup hbdd ⟨s, ⟨hps, hs.2.trans hφ.2⟩, rfl⟩
      rwa [diffQuot_def, hFp, sub_zero] at hd
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hpos : 0 < φ - p := sub_pos.mpr hφ.1
  calc (φ - p)⁻¹ * ∫ s in p..φ, F s / (s - p) ≤ (φ - p)⁻¹ * ((φ - p) * S) := by gcongr
    _ = S := by field_simp [hpos.ne']

/-- If `D p = 0`, `D` has right derivative `d` at `p`, and `g` is continuous from the right at `p`,
then `r ↦ D r * g r` has right derivative `d * g p` at `p`. -/
theorem hasDerivWithinAt_mul_of_left_zero {D g : ℝ → ℝ} {p d : ℝ} (hDp : D p = 0)
    (hDd : HasDerivWithinAt D d (Ici p) p) (hgc : ContinuousWithinAt g (Ici p) p) :
    HasDerivWithinAt (fun r ↦ D r * g r) (d * g p) (Ici p) p := by
  have hIci : Ici p \ {p} = Ioi p := by
    ext r; simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi, lt_iff_le_and_ne]
    exact and_congr_right fun _ ↦ ne_comm
  rw [hasDerivWithinAt_iff_tendsto_slope, hIci] at hDd ⊢
  refine (hDd.mul (hgc.mono_left (nhdsWithin_mono p Ioi_subset_Ici_self))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [slope_def_field, hDp, sub_zero, zero_mul]; ring

/-- If `D p = 0`, `D` has right derivative `d` at `p`, `g` is continuous from the right at `p`, and
`g p = 0`, then `r ↦ D r * g r` has right derivative `0` at `p`. -/
theorem hasDerivWithinAt_mul_zero_of_left_zero {D g : ℝ → ℝ} {p d : ℝ} (hDp : D p = 0)
    (hDd : HasDerivWithinAt D d (Ici p) p) (hgc : ContinuousWithinAt g (Ici p) p)
    (hgp : g p = 0) : HasDerivWithinAt (fun r ↦ D r * g r) 0 (Ici p) p := by
  simpa only [hgp, mul_zero] using hasDerivWithinAt_mul_of_left_zero hDp hDd hgc

/-- If `D p = 0`, `D` has right derivative `d` at `p`, and `g` is continuous from the right at `p`,
then `Real.upperRightDini (fun r ↦ D r * g r) p < ⊤`. -/
theorem upperRightDini_mul_lt_top_of_hasDerivWithinAt_zero {D g : ℝ → ℝ} {p d : ℝ} (hDp : D p = 0)
    (hDd : HasDerivWithinAt D d (Ici p) p) (hgc : ContinuousWithinAt g (Ici p) p) :
    Real.upperRightDini (fun r ↦ D r * g r) p < ⊤ := by
  have hd := (hasDerivWithinAt_mul_of_left_zero hDp hDd hgc).mono Ioi_subset_Ici_self
  rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hd).1]; exact EReal.coe_lt_top (d * g p)

/-- If `D p = 0`, `D` has right derivative `d` at `p`, `g` is continuous from the right at `p`, and
`g p = 0`, then both right Dini derivatives of `r ↦ D r * g r` at `p` vanish. -/
theorem rightDini_mul_eq_zero_of_left_zero {D g : ℝ → ℝ} {p d : ℝ} (hDp : D p = 0)
    (hDd : HasDerivWithinAt D d (Ici p) p) (hgc : ContinuousWithinAt g (Ici p) p)
    (hgp : g p = 0) :
    Real.upperRightDini (fun r ↦ D r * g r) p = 0 ∧
      Real.lowerRightDini (fun r ↦ D r * g r) p = 0 := by
  have hd := (hasDerivWithinAt_mul_zero_of_left_zero hDp hDd hgc hgp).mono Ioi_subset_Ici_self
  simpa only [EReal.coe_zero] using Real.hasDerivWithinAt_Ioi_iff_dini.mp hd

end DiniHelpers

/-! ### 2. Backward Comparison, Uniqueness, and Monotonicity -/

section Comparison

/-- **Backward uniqueness at `q`**: if `z₁, z₂` are continuous on `[p, q]`, strictly negative on
`(p, q)`, satisfy `z' = h - c - (D * g) / z` on `(p, q)` with `D * g ≥ 0` on `(p, q)`, and agree
at `q`, then they coincide on `[p, q]`. -/
theorem eqOn_of_singularFlux_right_eq {p q : ℝ} (hpq : p ≤ q) {h D g : ℝ → ℝ} {c : ℝ}
    (hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ) {z₁ z₂ : ℝ → ℝ}
    (hz₁c : ContinuousOn z₁ (Icc p q))
    (hz₁ : ∀ φ ∈ Ioo p q, z₁ φ < 0 ∧ HasDerivAt z₁ (h φ - c - D φ * g φ / z₁ φ) φ)
    (hz₂c : ContinuousOn z₂ (Icc p q))
    (hz₂ : ∀ φ ∈ Ioo p q, z₂ φ < 0 ∧ HasDerivAt z₂ (h φ - c - D φ * g φ / z₂ φ) φ)
    (hq : z₁ q = z₂ q) : EqOn z₁ z₂ (Icc p q) := by
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · intro φ hφ; rw [le_antisymm hφ.2 hφ.1, hq]
  · have hw_mono : MonotoneOn (fun φ ↦ (z₁ φ - z₂ φ) ^ 2) (Icc p q) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q) ((hz₁c.sub hz₂c).pow 2)
        (f' := fun φ ↦ 2 * (z₁ φ - z₂ φ) *
          ((h φ - c - D φ * g φ / z₁ φ) - (h φ - c - D φ * g φ / z₂ φ)))
        (fun φ hφ ↦ by
          rw [interior_Icc] at hφ
          exact (((hz₁ φ hφ).2.sub (hz₂ φ hφ).2).pow 2 |>.congr_deriv
            (by simp only [Pi.sub_apply]; ring)).hasDerivWithinAt)
        fun φ hφ ↦ ?_
      rw [interior_Icc] at hφ; have h1 := (hz₁ φ hφ).1; have h2 := (hz₂ φ hφ).1
      rw [show 2 * (z₁ φ - z₂ φ) * ((h φ - c - D φ * g φ / z₁ φ) -
          (h φ - c - D φ * g φ / z₂ φ)) = 2 * (D φ * g φ) * (z₁ φ - z₂ φ) ^ 2 /
          (z₁ φ * z₂ φ) by field_simp [h1.ne, h2.ne]; ring]
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hdg_nn φ hφ)) (sq_nonneg _))
        (mul_pos_of_neg_of_neg h1 h2).le
    intro φ hφ
    have hsq0 : (z₁ φ - z₂ φ) ^ 2 ≤ 0 := by
      have := hw_mono hφ (right_mem_Icc.mpr hpq_lt.le) hφ.2; simpa [hq] using this
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))

private lemma absurd_of_neg_to_nonneg_deriv_nonpos {φ₀ q : ℝ} (hφ₀q : φ₀ < q)
    {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc φ₀ q)) (hφ₀ : u φ₀ < 0) (hq : 0 ≤ u q)
    (hderiv : ∀ φ ∈ Ioo φ₀ q, HasDerivAt u (u' φ) φ)
    (hnonpos : ∀ φ ∈ Ioo φ₀ q, u φ < 0 → u' φ ≤ 0) : False := by
  let S := Icc φ₀ q ∩ u ⁻¹' Ici 0; let b := sInf S
  have hb_mem : b ∈ S := (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨q, right_mem_Icc.mpr hφ₀q.le, hq⟩ ⟨φ₀, fun _ hx ↦ hx.1.1⟩
  have hφ₀_lt_b : φ₀ < b := lt_of_le_of_ne hb_mem.1.1 fun hEq ↦ by
    have : 0 ≤ u φ₀ := hEq ▸ hb_mem.2; linarith
  have hu_anti : AntitoneOn u (Icc φ₀ b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc φ₀ b)
      (hu_cont.mono (Icc_subset_Icc_right hb_mem.1.2)) (f' := u')
      (fun φ hφ ↦ by
        rw [interior_Icc] at hφ
        exact (hderiv φ ⟨hφ.1, hφ.2.trans_le hb_mem.1.2⟩).hasDerivWithinAt)
      fun φ hφ ↦ ?_
    rw [interior_Icc] at hφ
    have hu_neg : u φ < 0 := by
      by_contra hge; push Not at hge
      exact hφ.2.not_ge (csInf_le ⟨φ₀, fun _ hx ↦ hx.1.1⟩
        ⟨⟨hφ.1.le, hφ.2.le.trans hb_mem.1.2⟩, hge⟩)
    exact hnonpos φ ⟨hφ.1, hφ.2.trans_le hb_mem.1.2⟩ hu_neg
  have hle := hu_anti (left_mem_Icc.mpr hφ₀_lt_b.le) (right_mem_Icc.mpr hφ₀_lt_b.le) hφ₀_lt_b.le
  have hb_nn : 0 ≤ u b := hb_mem.2; linarith

private lemma singularFlux_barrier_step {dg a b : ℝ} (hdg : 0 ≤ dg) (ha : a < 0) (hb : b < 0)
    (hdiff : b - a ≤ 0) : dg / a - dg / b ≤ 0 := by
  rw [show dg / a - dg / b = dg * (b - a) / (a * b) by field_simp [ha.ne, hb.ne]]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hdg hdiff)
    (mul_pos_of_neg_of_neg ha hb).le

private lemma le_Icc_of_le_Ioc {p q : ℝ} (hpq : p < q) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hIoc : ∀ φ ∈ Ioc p q, f φ ≤ g φ) : ∀ φ ∈ Icc p q, f φ ≤ g φ := fun φ hφ ↦
  hφ.1.eq_or_lt.elim (fun heq ↦ heq ▸ by
    have hne : (𝓝[Ioo p q] p).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hpq]; infer_instance
    exact le_of_tendsto_of_tendsto
      ((hf p (left_mem_Icc.mpr hpq.le)).mono_left (nhdsWithin_mono p Ioo_subset_Icc_self))
      ((hg p (left_mem_Icc.mpr hpq.le)).mono_left (nhdsWithin_mono p Ioo_subset_Icc_self))
      (eventually_mem_nhdsWithin.mono fun s hs ↦ hIoc s (Ioo_subset_Ioc_self hs)))
    fun hpφ ↦ hIoc φ ⟨hpφ, hφ.2⟩

/-- **Backward lower-barrier comparison on `(p, q]`**: if `w` is a supersolution
(`h - c - (D * g) / w ≤ w'`) on `(p, q)`, `z` is a solution on `(p, q)` continuous on `(p, q]`,
and `w q ≤ z q`, then `w φ ≤ z φ` for all `φ ∈ (p, q]`. -/
theorem le_of_singularFlux_barrier_right_Ioc {p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    (hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ) {w w' z : ℝ → ℝ}
    (hwc : ContinuousOn w (Ioc p q)) (hw_neg : ∀ φ ∈ Ioo p q, w φ < 0)
    (hw_deriv : ∀ φ ∈ Ioo p q, HasDerivAt w (w' φ) φ)
    (hw_super : ∀ φ ∈ Ioo p q, h φ - c - D φ * g φ / w φ ≤ w' φ)
    (hzc : ContinuousOn z (Ioc p q))
    (hz : ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ)
    (hq : w q ≤ z q) : ∀ φ ∈ Ioc p q, w φ ≤ z φ := fun φ₀ hφ₀ ↦ by
  by_contra! hlt
  refine absurd_of_neg_to_nonneg_deriv_nonpos (lt_of_le_of_ne hφ₀.2 fun hEq ↦ not_lt_of_ge hq
    (hEq ▸ hlt)) (u := fun φ ↦ z φ - w φ) (u' := fun φ ↦ (h φ - c - D φ * g φ / z φ) - w' φ)
    ((hzc.mono (Icc_subset_Ioc_left hφ₀.1)).sub (hwc.mono (Icc_subset_Ioc_left hφ₀.1)))
    (sub_neg.mpr hlt) (sub_nonneg.mpr hq)
    (fun φ hφ ↦ (hz φ ⟨hφ₀.1.trans hφ.1, hφ.2⟩).2.sub (hw_deriv φ ⟨hφ₀.1.trans hφ.1, hφ.2⟩))
    fun φ hφ hu_neg ↦ ?_
  have hIoo : φ ∈ Ioo p q := ⟨hφ₀.1.trans hφ.1, hφ.2⟩
  linarith [singularFlux_barrier_step (hdg_nn φ hIoo) (hw_neg φ hIoo) (hz φ hIoo).1 hu_neg.le,
    hw_super φ hIoo]

/-- **Backward lower-barrier comparison on `[p, q]`**: if `w` is continuous on `[p, q]`, negative
and a supersolution (`h - c - (D * g) / w ≤ w'`) on `(p, q)`, `z` is a solution continuous on
`[p, q]`, and `w q ≤ z q`, then `w φ ≤ z φ` on `[p, q]`. -/
theorem le_of_singularFlux_barrier_right {p q : ℝ} (hpq : p ≤ q) {h D g : ℝ → ℝ} {c : ℝ}
    (hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ) {w w' z : ℝ → ℝ}
    (hwc : ContinuousOn w (Icc p q)) (hw_neg : ∀ φ ∈ Ioo p q, w φ < 0)
    (hw_deriv : ∀ φ ∈ Ioo p q, HasDerivAt w (w' φ) φ)
    (hw_super : ∀ φ ∈ Ioo p q, h φ - c - D φ * g φ / w φ ≤ w' φ)
    (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ)
    (hq : w q ≤ z q) : ∀ φ ∈ Icc p q, w φ ≤ z φ :=
  hpq.eq_or_lt.elim (fun heq ↦ by subst heq; intro φ hφ; rwa [le_antisymm hφ.2 hφ.1])
    fun hpq_lt ↦ le_Icc_of_le_Ioc hpq_lt hwc hzc (le_of_singularFlux_barrier_right_Ioc hdg_nn
      (hwc.mono Ioc_subset_Icc_self) hw_neg hw_deriv hw_super (hzc.mono Ioc_subset_Icc_self) hz hq)

private lemma singularFlux_le_barrier_right {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ} {c : ℝ}
    (hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ) {w w' z : ℝ → ℝ}
    (hwc : ContinuousOn w (Icc p q)) (hw_neg : ∀ φ ∈ Ioo p q, w φ < 0)
    (hw_deriv : ∀ φ ∈ Ioo p q, HasDerivAt w (w' φ) φ)
    (hw_sub : ∀ φ ∈ Ioo p q, w' φ ≤ h φ - c - D φ * g φ / w φ)
    (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ)
    (hq : z q ≤ w q) : ∀ φ ∈ Icc p q, z φ ≤ w φ :=
  le_Icc_of_le_Ioc hpq hzc hwc fun φ₀ hφ₀ ↦ by
    by_contra! hlt
    refine absurd_of_neg_to_nonneg_deriv_nonpos (lt_of_le_of_ne hφ₀.2 fun hEq ↦ not_lt_of_ge hq
      (hEq ▸ hlt)) (u := fun φ ↦ w φ - z φ) (u' := fun φ ↦ w' φ - (h φ - c - D φ * g φ / z φ))
      ((hwc.mono (Icc_subset_Ioc_left hφ₀.1 |>.trans Ioc_subset_Icc_self)).sub
        (hzc.mono (Icc_subset_Ioc_left hφ₀.1 |>.trans Ioc_subset_Icc_self)))
      (sub_neg.mpr hlt) (sub_nonneg.mpr hq)
      (fun φ hφ ↦ (hw_deriv φ ⟨hφ₀.1.trans hφ.1, hφ.2⟩).sub (hz φ ⟨hφ₀.1.trans hφ.1, hφ.2⟩).2)
      fun φ hφ hu_neg ↦ ?_
    have hIoo : φ ∈ Ioo p q := ⟨hφ₀.1.trans hφ.1, hφ.2⟩
    linarith [singularFlux_barrier_step (hdg_nn φ hIoo) (hz φ hIoo).1 (hw_neg φ hIoo) hu_neg.le,
      hw_sub φ hIoo]

/-- **Speed and terminal-value monotonicity**: if `c₁ ≤ c₂`, `z₁` solves for `c₁`, `z₂` solves for
`c₂`, `D * g ≥ 0` on `(p, q)`, and `z₁ q ≤ z₂ q`, then `z₁ φ ≤ z₂ φ` for all `φ ∈ [p, q]`. -/
theorem singularFlux_mono_speed {p q : ℝ} (hpq : p ≤ q) {h D g : ℝ → ℝ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ) {z₁ z₂ : ℝ → ℝ}
    (hz₁c : ContinuousOn z₁ (Icc p q))
    (hz₁ : ∀ φ ∈ Ioo p q, z₁ φ < 0 ∧ HasDerivAt z₁ (h φ - c₁ - D φ * g φ / z₁ φ) φ)
    (hz₂c : ContinuousOn z₂ (Icc p q))
    (hz₂ : ∀ φ ∈ Ioo p q, z₂ φ < 0 ∧ HasDerivAt z₂ (h φ - c₂ - D φ * g φ / z₂ φ) φ)
    (hq : z₁ q ≤ z₂ q) : ∀ φ ∈ Icc p q, z₁ φ ≤ z₂ φ :=
  le_of_singularFlux_barrier_right hpq hdg_nn hz₁c (fun φ hφ ↦ (hz₁ φ hφ).1)
    (fun φ hφ ↦ (hz₁ φ hφ).2) (fun φ _ ↦ by linarith) hz₂c hz₂ hq

/-- **Strict speed and terminal-value comparison**: under the hypotheses of
`ODE.singularFlux_mono_speed` with `p < q` and `ContinuousOn (fun φ ↦ D φ * g φ) (Ioo p q)`, if
either `c₁ < c₂` or `z₁ q < z₂ q`, then `z₁ φ < z₂ φ` everywhere on `(p, q)`. -/
theorem singularFlux_strict_of_lt_speed_or_right {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hdg_cont : ContinuousOn (fun φ ↦ D φ * g φ) (Ioo p q))
    (hdg_nn : ∀ φ ∈ Ioo p q, 0 ≤ D φ * g φ) {z₁ z₂ : ℝ → ℝ}
    (hz₁c : ContinuousOn z₁ (Icc p q))
    (hz₁ : ∀ φ ∈ Ioo p q, z₁ φ < 0 ∧ HasDerivAt z₁ (h φ - c₁ - D φ * g φ / z₁ φ) φ)
    (hz₂c : ContinuousOn z₂ (Icc p q))
    (hz₂ : ∀ φ ∈ Ioo p q, z₂ φ < 0 ∧ HasDerivAt z₂ (h φ - c₂ - D φ * g φ / z₂ φ) φ)
    (hq : z₁ q ≤ z₂ q) (hstrict : c₁ < c₂ ∨ z₁ q < z₂ q) : ∀ φ ∈ Ioo p q, z₁ φ < z₂ φ := by
  have hle := singularFlux_mono_speed hpq.le hc hdg_nn hz₁c hz₁ hz₂c hz₂ hq
  intro φ₀ hφ₀; refine lt_of_le_of_ne (hle φ₀ (Ioo_subset_Icc_self hφ₀)) fun heq ↦ ?_
  rcases hstrict with hc_lt | hq_lt
  · let u : ℝ → ℝ := fun φ ↦ z₂ φ - z₁ φ
    have hslope : Tendsto (fun φ ↦ (u φ - u φ₀) / (φ - φ₀)) (𝓝[>] φ₀) (𝓝 (c₁ - c₂)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (((hz₂ φ₀ hφ₀).2.sub (hz₁ φ₀ hφ₀).2).congr_deriv
        (by rw [heq]; ring))).mono_left
        (nhdsWithin_mono (s := Ioi φ₀) (t := {φ₀}ᶜ) φ₀ fun _ h ↦ ne_of_gt h)).congr
        fun φ ↦ slope_def_field u φ₀ φ
    obtain ⟨φ₁, hφ₁_neg, hφ₁_mem⟩ :=
      ((hslope.eventually (Iio_mem_nhds (sub_neg.mpr hc_lt))).and (Ioo_mem_nhdsGT hφ₀.2)).exists
    have h0 : u φ₀ = 0 := sub_eq_zero.mpr heq.symm
    have h1 : 0 ≤ u φ₁ := sub_nonneg.mpr (hle φ₁ ⟨hφ₀.1.le.trans hφ₁_mem.1.le, hφ₁_mem.2.le⟩)
    linarith [div_nonneg (by linarith : 0 ≤ u φ₁ - u φ₀) (sub_pos.mpr hφ₁_mem.1).le]
  · have hq_le : z₂ q - z₁ q ≤ 0 := by
      have hu_cont := (hz₂c.sub hz₁c).mono (Icc_subset_Icc_left hφ₀.1.le)
      have hle_b : ∀ b ∈ Ioo φ₀ q, z₂ b - z₁ b ≤ 0 := fun b hb ↦ by
        have hIcc_sub : Icc φ₀ b ⊆ Ioo p q := fun s hs ↦ ⟨hφ₀.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
        let coef : ℝ → ℝ := fun s ↦ D s * g s / (z₁ s * z₂ s)
        have hcoef_cont : ContinuousOn coef (Icc φ₀ b) :=
          (hdg_cont.mono hIcc_sub).div ((hz₁c.mono (hIcc_sub.trans Ioo_subset_Icc_self)).mul
            (hz₂c.mono (hIcc_sub.trans Ioo_subset_Icc_self)))
            fun s hs ↦ mul_ne_zero (hz₁ s (hIcc_sub hs)).1.ne (hz₂ s (hIcc_sub hs)).1.ne
        simpa [heq] using TauCeti.le_mul_exp_integral_of_deriv_le_mul hb.1.le
          (hu_cont.mono (Icc_subset_Icc_right hb.2.le)) (hcoef_cont.mono Ioo_subset_Icc_self)
          (hcoef_cont.intervalIntegrable_of_Icc hb.1.le)
          (f' := fun s ↦ (h s - c₂ - D s * g s / z₂ s) - (h s - c₁ - D s * g s / z₁ s))
          (fun s hs ↦ (hz₂ s (hIcc_sub (Ioo_subset_Icc_self hs))).2.sub
            (hz₁ s (hIcc_sub (Ioo_subset_Icc_self hs))).2)
          fun s hs ↦ by
            have hs_Ioo := hIcc_sub (Ioo_subset_Icc_self hs)
            rw [show (h s - c₂ - D s * g s / z₂ s) - (h s - c₁ - D s * g s / z₁ s) =
                (c₁ - c₂) + coef s * (z₂ s - z₁ s) by
              dsimp [coef]; field_simp [(hz₁ s hs_Ioo).1.ne, (hz₂ s hs_Ioo).1.ne]; ring]
            simp only [Pi.sub_apply]; linarith
      have hne : (𝓝[Ioo φ₀ q] q).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hφ₀.2]; infer_instance
      exact le_of_tendsto ((hu_cont q (right_mem_Icc.mpr hφ₀.2.le)).mono_left
        (nhdsWithin_mono q Ioo_subset_Icc_self))
        (eventually_mem_nhdsWithin.mono fun b hb ↦ hle_b b hb)
    linarith

end Comparison

/-! ### 3. Existence for Negative and Zero Terminal Values -/

section Existence

private lemma compact_abs_bound {F : ℝ → ℝ} {p q : ℝ} (hF : ContinuousOn F (Icc p q)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ φ ∈ Icc p q, |F φ| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  exact ⟨max M₀ 1, le_max_right _ _, fun φ hφ ↦
    (Real.norm_eq_abs _ ▸ hM₀ φ hφ).trans (le_max_left _ _)⟩

private lemma nonneg_Icc_of_Ioo {p q : ℝ} (hpq : p < q) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc p q)) (hnn : ∀ φ ∈ Ioo p q, 0 ≤ f φ) :
    ∀ φ ∈ Icc p q, 0 ≤ f φ := fun φ hφ ↦ by
  have hne : (𝓝[Ioo p q] φ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact hφ)
  exact ge_of_tendsto ((hf φ hφ).mono_left (nhdsWithin_mono φ Ioo_subset_Icc_self))
    (eventually_mem_nhdsWithin.mono fun s hs ↦ hnn s hs)

private lemma singularFlux_nonpos_Icc {p q : ℝ} (hpq : p < q) {z : ℝ → ℝ}
    (hzc : ContinuousOn z (Icc p q)) (hz : ∀ φ ∈ Ioo p q, z φ < 0) :
    ∀ φ ∈ Icc p q, z φ ≤ 0 := fun φ hφ ↦
  neg_nonneg.mp (nonneg_Icc_of_Ioo hpq hzc.neg (fun s hs ↦ neg_nonneg.mpr (hz s hs).le) φ hφ)

private lemma lipschitz_Icc_of_Ioo {p q L : ℝ} (hpq : p < q) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc p q))
    (hlip : ∀ φ₁ ∈ Ioo p q, ∀ φ₂ ∈ Ioo p q, |F φ₁ - F φ₂| ≤ L * |φ₁ - φ₂|) :
    ∀ φ₁ ∈ Icc p q, ∀ φ₂ ∈ Icc p q, |F φ₁ - F φ₂| ≤ L * |φ₁ - φ₂| := by
  have hstep : ∀ (a : ℝ), (∀ b ∈ Ioo p q, |F a - F b| ≤ L * |a - b|) →
      ∀ b ∈ Icc p q, |F a - F b| ≤ L * |a - b| := fun a hIoo b hb ↦ by
    have hne : (𝓝[Ioo p q] b).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact hb)
    exact le_of_tendsto_of_tendsto
      ((continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp
        ((hF b hb).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)))
      (((continuous_const.mul (continuous_abs.comp (continuous_const.sub continuous_id))
        ).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun s hs ↦ hIoo s hs)
  intro φ₁ hφ₁ φ₂ hφ₂
  refine hstep φ₁ (fun b hb ↦ ?_) φ₂ hφ₂
  rw [abs_sub_comm (F φ₁), abs_sub_comm φ₁]
  exact hstep b (hlip b hb) φ₁ hφ₁

/-- **Pointwise limit stability** of solutions to `z' = h - c_n - (D * g) / z` under uniform
lower boundedness and local negative separation on compact subintervals `(a, b) ⊂ (p, q)`. -/
theorem singularFlux_of_tendsto {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) {z : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {z_inf : ℝ → ℝ} {c_lim : ℝ}
    (hc_tend : Tendsto c atTop (𝓝 c_lim))
    (hz_sol : ∀ n, ContinuousOn (z n) (Icc p q) ∧
      ∀ φ ∈ Ioo p q, z n φ < 0 ∧ HasDerivAt (z n) (h φ - c n - D φ * g φ / z n φ) φ)
    (hz_tend : ∀ φ ∈ Icc p q, Tendsto (fun n ↦ z n φ) atTop (𝓝 (z_inf φ)))
    (hz_bdd_below : ∃ B : ℝ, ∀ n, ∀ φ ∈ Icc p q, -B ≤ z n φ)
    (hz_neg_ab : ∀ a b, p < a → a ≤ b → b < q → ∃ δ > 0, ∀ n, ∀ φ ∈ Icc a b, z n φ ≤ -δ) :
    ContinuousOn z_inf (Icc p q) ∧
      ∀ φ ∈ Ioo p q, z_inf φ < 0 ∧ HasDerivAt z_inf (h φ - c_lim - D φ * g φ / z_inf φ) φ := by
  have hz_np : ∀ n, ∀ φ ∈ Icc p q, z n φ ≤ 0 := fun n ↦
    singularFlux_nonpos_Icc hpq (hz_sol n).1 fun s hs ↦ ((hz_sol n).2 s hs).1
  have hz_inf_np : ∀ φ ∈ Icc p q, z_inf φ ≤ 0 := fun φ hφ ↦
    le_of_tendsto (hz_tend φ hφ) (Eventually.of_forall fun n ↦ hz_np n φ hφ)
  have hz_inf_neg : ∀ φ ∈ Ioo p q, z_inf φ < 0 := fun φ hφ ↦ by
    obtain ⟨δ, _, hle⟩ := hz_neg_ab φ φ hφ.1 le_rfl hφ.2
    linarith [le_of_tendsto (hz_tend φ (Ioo_subset_Icc_self hφ))
      (Eventually.of_forall fun n ↦ hle n φ ⟨le_rfl, le_rfl⟩)]
  obtain ⟨B, hB⟩ := hz_bdd_below; let B' := max B 0
  have hz_abs : ∀ n, ∀ φ ∈ Icc p q, |z n φ| ≤ B' := fun n φ hφ ↦
    abs_le.mpr ⟨by linarith [hB n φ hφ, le_max_left B 0],
      (hz_np n φ hφ).trans (le_max_right B 0)⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hc_tend 1 zero_lt_one
  let C_c := max (|c_lim| + 1) (Finset.sup' (Finset.range (N₀ + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun k ↦ |c k|)
  have hCc_nn : 0 ≤ C_c := (abs_nonneg c_lim).trans
    (by linarith [le_max_left (|c_lim| + 1) (Finset.sup' (Finset.range (N₀ + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun k ↦ |c k|)])
  have hc_bdd : ∀ n, |c n| ≤ C_c := fun n ↦ (le_or_gt N₀ n).elim
    (fun hn ↦ by
      have hd := hN₀ n hn; rw [Real.dist_eq] at hd
      exact (by linarith [abs_sub_abs_le_abs_sub (c n) c_lim] : |c n| ≤ |c_lim| + 1).trans
        (le_max_left _ _))
    fun hn ↦ (Finset.le_sup' (fun k ↦ |c k|) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))).trans
      (le_max_right _ _)
  obtain ⟨M_h, _, hMh⟩ := compact_abs_bound hh
  obtain ⟨M_dg, _, hMdg⟩ := compact_abs_bound (hD.mul hg)
  let L_sq := 2 * (M_h + C_c) * B' + 2 * M_dg
  have hL_nn : 0 ≤ L_sq := by have := le_max_right B 0; positivity
  have hlip_inf : ∀ φ₁ ∈ Icc p q, ∀ φ₂ ∈ Icc p q,
      |z_inf φ₁ ^ 2 - z_inf φ₂ ^ 2| ≤ L_sq * |φ₁ - φ₂| := by
    have hlip_n : ∀ n, ∀ φ₁ ∈ Icc p q, ∀ φ₂ ∈ Icc p q,
        |z n φ₁ ^ 2 - z n φ₂ ^ 2| ≤ L_sq * |φ₁ - φ₂| := fun n ↦
      lipschitz_Icc_of_Ioo hpq ((hz_sol n).1.pow 2) fun φ₁ hφ₁ φ₂ hφ₂ ↦ by
        have hbd : ∀ s ∈ Ioo p q, ‖2 * z n s * (h s - c n) - 2 * D s * g s‖ ≤ L_sq := fun s hs ↦ by
          have hsI := Ioo_subset_Icc_self hs
          have h1 : |2 * z n s * (h s - c n) - 2 * D s * g s| ≤
              |2 * z n s * (h s - c n)| + |2 * (D s * g s)| := by
            rw [show 2 * D s * g s = 2 * (D s * g s) by ring]; exact abs_sub _ _
          rw [abs_mul (2 * z n s), abs_mul 2 (z n s), abs_mul 2 (D s * g s), Nat.abs_ofNat] at h1
          rw [Real.norm_eq_abs]
          calc |2 * z n s * (h s - c n) - 2 * D s * g s|
              ≤ 2 * |z n s| * |h s - c n| + 2 * |D s * g s| := h1
            _ ≤ 2 * B' * (M_h + C_c) + 2 * M_dg := add_le_add (mul_le_mul
                (mul_le_mul_of_nonneg_left (hz_abs n s hsI) zero_le_two)
                ((abs_sub _ _).trans (add_le_add (hMh s hsI) (hc_bdd n))) (abs_nonneg _)
                (by positivity)) (mul_le_mul_of_nonneg_left (hMdg s hsI) zero_le_two)
            _ = L_sq := by dsimp [L_sq]; ring
        have hderiv : ∀ s ∈ Ioo p q,
            HasDerivAt (fun t ↦ z n t ^ 2) (2 * z n s * (h s - c n) - 2 * D s * g s) s :=
          fun s hs ↦ ((hz_sol n).2 s hs).2.pow 2 |>.congr_deriv
            (by field_simp [((hz_sol n).2 s hs).1.ne]; ring)
        rw [abs_sub_comm (z n φ₁ ^ 2), abs_sub_comm φ₁ φ₂]
        simpa only [Real.dist_eq, Real.norm_eq_abs] using
          (convex_Ioo p q).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbd hφ₁ hφ₂
    exact fun φ₁ hφ₁ φ₂ hφ₂ ↦ le_of_tendsto
      (((hz_tend φ₁ hφ₁).pow 2 |>.sub ((hz_tend φ₂ hφ₂).pow 2)).abs)
      (Eventually.of_forall fun n ↦ hlip_n n φ₁ hφ₁ φ₂ hφ₂)
  have hcont_sq : ContinuousOn (fun φ ↦ z_inf φ ^ 2) (Icc p q) :=
    LipschitzOnWith.continuousOn (K := ⟨L_sq, hL_nn⟩) (LipschitzOnWith.of_dist_le_mul
      fun φ₁ hφ₁ φ₂ hφ₂ ↦ by rw [Real.dist_eq, Real.dist_eq]; exact hlip_inf φ₁ hφ₁ φ₂ hφ₂)
  have hcont_inf : ContinuousOn z_inf (Icc p q) :=
    (Real.continuous_sqrt.comp_continuousOn hcont_sq).neg.congr fun φ hφ ↦ by
      simp only [Pi.neg_apply, Function.comp_apply]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (hz_inf_np φ hφ), neg_neg]
  refine ⟨hcont_inf, fun φ₀ hφ₀ ↦ ⟨hz_inf_neg φ₀ hφ₀, ?_⟩⟩
  let a := (p + φ₀) / 2; let b := (φ₀ + q) / 2
  have hpa : p < a := by dsimp [a]; linarith [hφ₀.1]
  have haφ₀ : a < φ₀ := by dsimp [a]; linarith [hφ₀.1]
  have hφ₀b : φ₀ < b := by dsimp [b]; linarith [hφ₀.2]
  have hbq : b < q := by dsimp [b]; linarith [hφ₀.2]
  have hsub_ab : Icc a b ⊆ Ioo p q := fun s hs ↦ ⟨hpa.trans_le hs.1, hs.2.trans_lt hbq⟩
  obtain ⟨δ, hδ, hz_le_negδ⟩ := hz_neg_ab a b hpa (haφ₀.trans hφ₀b).le hbq
  have hint_eq : ∀ φ ∈ Icc a b,
      z_inf φ = z_inf a + ∫ s in a..φ, (h s - c_lim - D s * g s / z_inf s) := fun φ hφ ↦ by
    have hIcc_aφ : Icc a φ ⊆ Icc a b := Icc_subset_Icc_right hφ.2
    have h_int_n : ∀ n, z n φ = z n a + ∫ s in a..φ, (h s - c n - D s * g s / z n s) := fun n ↦ by
      have hsub' := (hIcc_aφ.trans hsub_ab).trans Ioo_subset_Icc_self
      have hcont_rhs : ContinuousOn (fun s ↦ h s - c n - D s * g s / z n s) (Icc a φ) :=
        ((hh.mono hsub').sub continuousOn_const).sub (((hD.mono hsub').mul (hg.mono hsub')).div
          ((hz_sol n).1.mono hsub') fun s hs ↦ ((hz_sol n).2 s (hsub_ab (hIcc_aφ hs))).1.ne)
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := φ) (f := z n)
        (fun s hs ↦ ((hz_sol n).2 s (hsub_ab (hIcc_aφ (uIcc_of_le hφ.1 ▸ hs)))).2)
        (hcont_rhs.intervalIntegrable_of_Icc hφ.1)]
    have h_lim_int : Tendsto (fun n ↦ z n a + ∫ s in a..φ, (h s - c n - D s * g s / z n s))
        atTop (𝓝 (z_inf a + ∫ s in a..φ, (h s - c_lim - D s * g s / z_inf s))) := by
      refine (hz_tend a (Ioo_subset_Icc_self (hsub_ab ⟨le_rfl, (haφ₀.trans hφ₀b).le⟩))).add
        (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ M_h + C_c + M_dg / δ) ?_ ?_ intervalIntegrable_const ?_)
      · refine Eventually.of_forall fun n ↦ ?_
        have hsub_uIoc : uIoc a φ ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_of_le hφ.1 ▸ hIcc_aφ)
        have hsub' := (hsub_uIoc.trans hsub_ab).trans Ioo_subset_Icc_self
        exact (((hh.mono hsub').sub continuousOn_const).sub (((hD.mono hsub').mul
          (hg.mono hsub')).div ((hz_sol n).1.mono hsub') fun s hs ↦ ((hz_sol n).2 s
          (hsub_ab (hsub_uIoc hs))).1.ne)).aestronglyMeasurable measurableSet_uIoc
      · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ ?_
        have hs_ab := hIcc_aφ (Ioc_subset_Icc_self (uIoc_of_le hφ.1 ▸ hs))
        have hsI := Ioo_subset_Icc_self (hsub_ab hs_ab)
        have hz_abs : δ ≤ |z n s| := by
          have := hz_le_negδ n s hs_ab; rw [abs_of_nonpos (by linarith)]; linarith
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hMh s hsI)
          (hc_bdd n))) (by rw [abs_div]; exact div_le_div₀ (by positivity) (hMdg s hsI) hδ hz_abs))
      · refine Eventually.of_forall fun s hs ↦ ?_
        have hs_Ioo := hsub_ab (hIcc_aφ (Ioc_subset_Icc_self (uIoc_of_le hφ.1 ▸ hs)))
        exact (tendsto_const_nhds.sub hc_tend).sub
          (tendsto_const_nhds.div (hz_tend s (Ioo_subset_Icc_self hs_Ioo)) (hz_inf_neg s hs_Ioo).ne)
    have ht_zφ := hz_tend φ (Ioo_subset_Icc_self (hsub_ab hφ))
    rw [show (fun n ↦ z n φ) = _ from funext h_int_n] at ht_zφ
    exact tendsto_nhds_unique ht_zφ h_lim_int
  have hcont_lim : ContinuousOn (fun s ↦ h s - c_lim - D s * g s / z_inf s) (Icc a b) :=
    ((hh.mono (hsub_ab.trans Ioo_subset_Icc_self)).sub continuousOn_const).sub
      (((hD.mono (hsub_ab.trans Ioo_subset_Icc_self)).mul (hg.mono
        (hsub_ab.trans Ioo_subset_Icc_self))).div (hcont_inf.mono (hsub_ab.trans
        Ioo_subset_Icc_self)) fun s hs ↦ (hz_inf_neg s (hsub_ab hs)).ne)
  exact ((intervalIntegral.integral_hasDerivAt_right
    ((hcont_lim.mono (Icc_subset_Icc_right hφ₀b.le)).intervalIntegrable_of_Icc haφ₀.le)
    ((hcont_lim.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo φ₀ ⟨haφ₀, hφ₀b⟩)
    (hcont_lim.continuousAt (Icc_mem_nhds haφ₀ hφ₀b))).const_add (z_inf a)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds haφ₀ hφ₀b) fun φ hφ ↦ hint_eq φ hφ)

private lemma singularFlux_neg_approx {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    {c ℓ M_h M_dg B δ : ℝ} (hℓ : ℓ < 0) (hMh_pos : 1 ≤ M_h)
    (hMh : ∀ φ ∈ Icc p q, |h φ - c| ≤ M_h) (hMdg_nn : 0 ≤ M_dg)
    (hMdg : ∀ φ ∈ Icc p q, D φ * g φ ≤ M_dg) (hδ : 0 < δ)
    (hB : (1 + ℓ ^ 2) * Real.exp ((M_h + 2 * M_dg) * (q - p)) ≤ B ^ 2) (hB_nn : 0 ≤ B) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 (q - p)) ∧ y 0 = -ℓ ∧
      ∀ {t₀ T m_T : ℝ}, 0 < t₀ → M_h * t₀ ≤ (-ℓ) / 2 → t₀ ≤ T → T < q - p →
        (∀ φ ∈ Icc (q - T) (q - t₀), m_T ≤ D φ * g φ) → 0 < m_T →
        δ ≤ min ((-ℓ) / 2) (m_T / (M_h + 1)) →
        (∀ t ∈ Icc 0 T, min ((-ℓ) / 2) (m_T / (M_h + 1)) ≤ y t ∧ y t ≤ B) ∧
        (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          |y t₁ ^ 2 - y t₂ ^ 2| ≤ (2 * M_h * B + 2 * M_dg) * |t₁ - t₂|) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt y (h (q - t) - c + D (q - t) * g (q - t) / y t) t := by
  let T_tot := q - p; have hT_tot : 0 < T_tot := sub_pos.mpr hpq
  have hdg_nn := nonneg_Icc_of_Ioo hpq (hD.mul hg) fun φ hφ ↦ (hdg φ hφ).le
  have hsub_qt : MapsTo (fun t ↦ q - t) (Icc 0 T_tot) (Icc p q) :=
    fun t ht ↦ ⟨by dsimp [T_tot] at ht; linarith [ht.2], by linarith [ht.1]⟩
  let F_δ : ℝ → ℝ → ℝ := fun t y ↦ h (q - Set.projIcc 0 T_tot hT_tot.le t) - c +
    D (q - Set.projIcc 0 T_tot hT_tot.le t) * g (q - Set.projIcc 0 T_tot hT_tot.le t) / max y δ
  have hF_cont : ContinuousOn (Function.uncurry F_δ) (Icc 0 T_tot ×ˢ univ) := by
    have hq_c : Continuous (fun p' : ℝ × ℝ ↦ q - (Set.projIcc 0 T_tot hT_tot.le p'.1 : ℝ)) :=
      continuous_const.sub (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst))
    have hq_m : ∀ p' : ℝ × ℝ, q - (Set.projIcc 0 T_tot hT_tot.le p'.1 : ℝ) ∈ Icc p q :=
      fun p' ↦ hsub_qt (Set.projIcc 0 T_tot hT_tot.le p'.1).property
    exact (((hh.comp_continuous hq_c hq_m).sub continuous_const).add (((hD.comp_continuous hq_c
      hq_m).mul (hg.comp_continuous hq_c hq_m)).div (continuous_snd.max continuous_const)
      fun p' ↦ (hδ.trans_le (le_max_right _ _)).ne')).continuousOn
  have hF_lip : ∀ t ∈ Icc 0 T_tot, ∀ y₁ y₂ : ℝ,
      ‖F_δ t y₁ - F_δ t y₂‖ ≤ (M_dg / δ ^ 2) * ‖y₁ - y₂‖ := fun t _ y₁ y₂ ↦ by
    let φ := q - Set.projIcc 0 T_tot hT_tot.le t
    have hm₁ : δ ≤ max y₁ δ := le_max_right _ _; have hm₂ : δ ≤ max y₂ δ := le_max_right _ _
    have hEq : F_δ t y₁ - F_δ t y₂ =
        D φ * g φ * ((max y₂ δ - max y₁ δ) / (max y₁ δ * max y₂ δ)) := by
      dsimp [F_δ, φ]; field_simp [(hδ.trans_le hm₁).ne', (hδ.trans_le hm₂).ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hEq, abs_mul, abs_div,
      abs_of_pos (mul_pos (hδ.trans_le hm₁) (hδ.trans_le hm₂))]
    have hdg_le : |D φ * g φ| ≤ M_dg := (abs_of_nonneg
      (hdg_nn φ (hsub_qt (Set.projIcc 0 T_tot hT_tot.le t).property))).symm ▸
      hMdg φ (hsub_qt (Set.projIcc 0 T_tot hT_tot.le t).property)
    have hmax : |max y₂ δ - max y₁ δ| ≤ |y₁ - y₂| :=
      (abs_max_sub_max_le_abs y₂ y₁ δ).trans_eq (abs_sub_comm y₂ y₁)
    have hprod : δ ^ 2 ≤ max y₁ δ * max y₂ δ := by nlinarith [hδ.le, hm₁, hm₂]
    calc |D φ * g φ| * (|max y₂ δ - max y₁ δ| / (max y₁ δ * max y₂ δ))
        ≤ M_dg * (|y₁ - y₂| / δ ^ 2) := by gcongr
      _ = (M_dg / δ ^ 2) * |y₁ - y₂| := by ring
  let y := nonautFlow F_δ 0 T_tot 0 (-ℓ)
  have hy0 : y 0 = -ℓ := nonautFlow_init F_δ ⟨le_rfl, hT_tot.le⟩ (-ℓ)
  have hy_cont := continuousOn_nonautFlow ⟨le_rfl, hT_tot.le⟩ hF_cont hF_lip (-ℓ)
  have hy_wderiv : ∀ t ∈ Icc 0 T_tot, HasDerivWithinAt y (F_δ t (y t)) (Icc 0 T_tot) t :=
    fun t ht ↦ hasDerivWithinAt_nonautFlow ⟨le_rfl, hT_tot.le⟩ hF_cont hF_lip (-ℓ) ht
  have hy_deriv : ∀ t ∈ Ioo 0 T_tot, HasDerivAt y (F_δ t (y t)) t :=
    fun t ht ↦ (hy_wderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨y, hy_cont, hy0, fun {t₀ T m_T} ht₀_pos ht₀_le hT_ge hT_lt hm_ge hm_pos hδ_le ↦ ?_⟩
  let δ_T := min ((-ℓ) / 2) (m_T / (M_h + 1))
  have hδT_pos : 0 < δ_T := lt_min (half_pos (neg_pos.mpr hℓ)) (div_pos hm_pos (by linarith))
  have hy_ge_half : ∀ t ∈ Icc 0 t₀, (-ℓ) / 2 ≤ y t := fun t ht ↦ by
    have hmono : MonotoneOn (fun s ↦ y s + M_h * s) (Icc 0 t₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
        ((hy_cont.mono (Icc_subset_Icc_right (hT_ge.trans hT_lt.le))).add
          (continuousOn_const.mul continuousOn_id)) (f' := fun s ↦ F_δ s (y s) + M_h)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (((hy_deriv s ⟨hs.1, lt_trans hs.2 (hT_ge.trans_lt hT_lt)⟩).add
            ((hasDerivAt_id s).const_mul M_h)).congr_deriv (by ring)).hasDerivWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_mem : s ∈ Icc 0 T_tot := ⟨hs.1.le, hs.2.le.trans (hT_ge.trans hT_lt.le)⟩
          have hproj : (Set.projIcc 0 T_tot hT_tot.le s : ℝ) = s :=
            congrArg Subtype.val (Set.projIcc_of_mem hT_tot.le hs_mem)
          have hdiv : 0 ≤ D (q - s) * g (q - s) / max (y s) δ :=
            div_nonneg (hdg_nn _ (hsub_qt hs_mem)) (hδ.le.trans (le_max_right _ _))
          dsimp [F_δ]; rw [hproj]; linarith [(abs_le.mp (hMh _ (hsub_qt hs_mem))).1]
    have hle := hmono ⟨le_rfl, ht₀_pos.le⟩ ht ht.1
    simp only [hy0, mul_zero, add_zero] at hle; nlinarith [ht.2, zero_le_one.trans hMh_pos]
  have hy_ge_δ : ∀ t ∈ Icc 0 T, δ_T ≤ y t := fun t₁ ht₁ ↦ by
    rcases le_or_gt t₁ t₀ with ht₁_le | ht₁_gt
    · exact (min_le_left _ _).trans (hy_ge_half t₁ ⟨ht₁.1, ht₁_le⟩)
    · by_contra! hlt
      let S := Icc t₀ t₁ ∩ y ⁻¹' Ici δ_T; let sstar := sSup S
      have hsstar_mem : sstar ∈ S := ((hy_cont.mono (Icc_subset_Icc ht₀_pos.le
        (ht₁.2.trans hT_lt.le))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
        ⟨t₀, left_mem_Icc.mpr ht₁_gt.le, (min_le_left _ _).trans
          (hy_ge_half t₀ ⟨ht₀_pos.le, le_rfl⟩)⟩ ⟨t₁, fun _ hx ↦ hx.1.2⟩
      have hsstar_lt : sstar < t₁ := lt_of_le_of_ne hsstar_mem.1.2 fun hEq ↦ by
        have : δ_T ≤ y t₁ := hEq ▸ hsstar_mem.2; linarith
      have hy_mono : MonotoneOn y (Icc sstar t₁) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc sstar t₁)
          (hy_cont.mono (Icc_subset_Icc (ht₀_pos.le.trans hsstar_mem.1.1) (ht₁.2.trans hT_lt.le)))
          (f' := fun s ↦ F_δ s (y s))
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hy_deriv s ⟨ht₀_pos.trans (hsstar_mem.1.1.trans_lt hs.1),
              lt_trans hs.2 (ht₁.2.trans_lt hT_lt)⟩).hasDerivWithinAt)
          fun s hs ↦ by
            rw [interior_Icc] at hs
            have hs_Icc : s ∈ Icc t₀ t₁ := ⟨hsstar_mem.1.1.trans hs.1.le, hs.2.le⟩
            have hs_lt_δ : y s < δ_T := by
              by_contra hge; push Not at hge
              exact hs.1.not_ge (le_csSup ⟨t₁, fun _ hx ↦ hx.1.2⟩ ⟨hs_Icc, hge⟩)
            have hs_memT : s ∈ Icc 0 T_tot := ⟨ht₀_pos.le.trans hs_Icc.1,
              (hs_Icc.2.trans ht₁.2).trans hT_lt.le⟩
            have hproj : (Set.projIcc 0 T_tot hT_tot.le s : ℝ) = s :=
              congrArg Subtype.val (Set.projIcc_of_mem hT_tot.le hs_memT)
            have hdiv_ge : M_h + 1 ≤ D (q - s) * g (q - s) / max (y s) δ := by
              rw [le_div_iff₀ (hδ.trans_le (le_max_right _ _))]
              have h1 : (M_h + 1) * δ_T ≤ m_T := by
                calc (M_h + 1) * δ_T
                    ≤ (M_h + 1) * (m_T / (M_h + 1)) :=
                      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
                  _ = m_T := by field_simp [(by linarith : M_h + 1 ≠ 0)]
              exact (mul_le_mul_of_nonneg_left (max_le hs_lt_δ.le hδ_le) (by positivity)).trans
                (h1.trans (hm_ge _ ⟨by linarith [hs_Icc.2, ht₁.2], by linarith [hs_Icc.1]⟩))
            dsimp [F_δ]; rw [hproj]; linarith [(abs_le.mp (hMh _ (hsub_qt hs_memT))).1]
      have hle := hy_mono (left_mem_Icc.mpr hsstar_lt.le) (right_mem_Icc.mpr hsstar_lt.le)
        hsstar_lt.le
      have hsstar_ge : δ_T ≤ y sstar := hsstar_mem.2; linarith
  have hy_ode : ∀ t ∈ Ioo 0 T, HasDerivAt y (h (q - t) - c + D (q - t) * g (q - t) / y t) t := by
    intro t ht; have hmem : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hproj : (Set.projIcc 0 T_tot hT_tot.le t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem hT_tot.le ⟨hmem.1, hmem.2.trans hT_lt.le⟩)
    simpa only [F_δ, hproj, max_eq_left (hδ_le.trans (hy_ge_δ t hmem))] using
      hy_deriv t ⟨ht.1, ht.2.trans hT_lt⟩
  have hy_le_B : ∀ t ∈ Icc 0 T, y t ≤ B := fun t ht ↦ by
    have hraw := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1
      (continuousOn_const.add ((hy_cont.mono (Icc_subset_Icc_right (ht.2.trans hT_lt.le))).pow 2))
      (continuousOn_const (c := M_h + 2 * M_dg)) intervalIntegrable_const
      (f' := fun s ↦ 2 * y s * (h (q - s) - c + D (q - s) * g (q - s) / y s))
      (fun s hs ↦ ((hy_ode s ⟨hs.1, hs.2.trans_le ht.2⟩).pow 2 |>.congr_deriv
        (by ring)).const_add 1)
      fun s hs ↦ by
        have hs_T : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hy_pos : 0 < y s := hδT_pos.trans_le (hy_ge_δ s hs_T)
        have hEq : 2 * y s * (h (q - s) - c + D (q - s) * g (q - s) / y s) =
            2 * y s * (h (q - s) - c) + 2 * (D (q - s) * g (q - s)) := by field_simp [hy_pos.ne']
        have hmh := abs_le.mp (hMh (q - s) (hsub_qt ⟨hs_T.1, hs_T.2.trans hT_lt.le⟩))
        have hdg_b := hMdg (q - s) (hsub_qt ⟨hs_T.1, hs_T.2.trans hT_lt.le⟩)
        simp only [Pi.add_apply, Pi.pow_apply]
        change 2 * y s * (h (q - s) - c + D (q - s) * g (q - s) / y s) ≤
          (M_h + 2 * M_dg) * (1 + y s ^ 2)
        nlinarith [hy_pos.le, sq_nonneg (y s - 1), sq_nonneg (y s),
          zero_le_one.trans hMh_pos, hMdg_nn]
    simp only [Pi.add_apply, Pi.pow_apply] at hraw
    change 1 + y t ^ 2 ≤ (1 + y 0 ^ 2) * Real.exp (∫ _ in (0 : ℝ)..t, M_h + 2 * M_dg) at hraw
    rw [hy0, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hraw
    have hexp := Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2.trans_lt hT_lt, hMh_pos, hMdg_nn] :
      t * (M_h + 2 * M_dg) ≤ (M_h + 2 * M_dg) * T_tot)
    have hsq : y t ^ 2 ≤ B ^ 2 := by
      have : 1 + (-ℓ) ^ 2 = 1 + ℓ ^ 2 := by ring
      nlinarith [hraw, hexp, sq_nonneg ℓ, hB]
    calc y t ≤ |y t| := le_abs_self _
      _ = Real.sqrt (y t ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hsq
      _ = B := Real.sqrt_sq hB_nn
  refine ⟨fun t ht ↦ ⟨hy_ge_δ t ht, hy_le_B t ht⟩, fun t₁ ht₁ t₂ ht₂ ↦ ?_, hy_ode⟩
  have hbd : ∀ s ∈ Icc 0 T, ‖2 * y s * F_δ s (y s)‖ ≤ 2 * M_h * B + 2 * M_dg := fun s hs ↦ by
    have hs_tot : s ∈ Icc 0 T_tot := ⟨hs.1, hs.2.trans hT_lt.le⟩
    have hproj : (Set.projIcc 0 T_tot hT_tot.le s : ℝ) = s :=
      congrArg Subtype.val (Set.projIcc_of_mem hT_tot.le hs_tot)
    have hy_pos : 0 < y s := hδT_pos.trans_le (hy_ge_δ s hs)
    have hEq : 2 * y s * F_δ s (y s) =
        2 * y s * (h (q - s) - c) + 2 * (D (q - s) * g (q - s)) := by
      dsimp [F_δ]; rw [hproj, max_eq_left (hδ_le.trans (hy_ge_δ s hs))]; field_simp [hy_pos.ne']
    rw [hEq, Real.norm_eq_abs]
    have ha := abs_add_le (2 * y s * (h (q - s) - c)) (2 * (D (q - s) * g (q - s)))
    rw [abs_mul (2 * y s), abs_mul 2 (y s), abs_mul 2 (D (q - s) * g (q - s)), Nat.abs_ofNat,
      abs_of_pos hy_pos] at ha
    have h3 : |D (q - s) * g (q - s)| ≤ M_dg :=
      (abs_of_nonneg (hdg_nn _ (hsub_qt hs_tot))).symm ▸ hMdg _ (hsub_qt hs_tot)
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left (hy_le_B s hs) zero_le_two)
      (hMh (q - s) (hsub_qt hs_tot)) (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left h3 zero_le_two]
  have hwd : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun t ↦ y t ^ 2) (2 * y s * F_δ s (y s)) (Icc 0 T) s :=
    fun s hs ↦ (((hy_wderiv s ⟨hs.1, hs.2.trans hT_lt.le⟩).mono
      (Icc_subset_Icc_right hT_lt.le)).pow 2).congr_deriv (by ring)
  rw [abs_sub_comm (y t₁ ^ 2), abs_sub_comm t₁ t₂]
  simpa only [Real.dist_eq, Real.norm_eq_abs] using
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hwd hbd ht₁ ht₂

/-- **Existence for negative terminal values `ℓ < 0`**: for every `c : ℝ` and every `ℓ < 0`,
there exists a solution `z` continuous on `[p, q]`, strictly negative on `(p, q)`, solving
`z' = h - c - (D * g) / z` on `(p, q)`, and satisfying `z q = ℓ`. -/
theorem exists_singularFlux_of_neg {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    (c : ℝ) {ℓ : ℝ} (hℓ : ℓ < 0) :
    ∃ z : ℝ → ℝ, ContinuousOn z (Icc p q) ∧
      (∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) ∧ z q = ℓ := by
  classical
  have hdg_nn := nonneg_Icc_of_Ioo hpq (hD.mul hg) fun φ hφ ↦ (hdg φ hφ).le
  obtain ⟨M_h, hMh_pos, hMh⟩ := compact_abs_bound (hh.sub (continuousOn_const (c := c)))
  obtain ⟨M_dg, _, hMdg0⟩ := compact_abs_bound (hD.mul hg)
  have hMdg : ∀ φ ∈ Icc p q, D φ * g φ ≤ M_dg := fun φ hφ ↦ (le_abs_self _).trans (hMdg0 φ hφ)
  let T_tot := q - p; have hT_tot : 0 < T_tot := sub_pos.mpr hpq
  let t₀ := min (T_tot / 2) ((-ℓ) / (2 * M_h))
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hT_tot) (div_pos (neg_pos.mpr hℓ) (by positivity))
  have ht₀_lt : t₀ < T_tot := (min_le_left _ _).trans_lt (half_lt_self hT_tot)
  have ht₀_le_ℓ : M_h * t₀ ≤ (-ℓ) / 2 := calc M_h * t₀
      ≤ M_h * ((-ℓ) / (2 * M_h)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = (-ℓ) / 2 := by field_simp [(zero_lt_one.trans_le hMh_pos).ne']
  let B := Real.sqrt ((1 + ℓ ^ 2) * Real.exp ((M_h + 2 * M_dg) * T_tot))
  let δ_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  choose yN hyN_cont hyN0 hyN_sub using fun n : ℕ ↦ singularFlux_neg_approx hpq hh hD hg hdg
    hℓ hMh_pos hMh (by positivity) hMdg (by dsimp [δ_seq]; positivity : 0 < δ_seq n)
    (Real.sq_sqrt (by positivity)).ge (Real.sqrt_nonneg _)
  let y_open : ℝ → ℝ := fun t ↦ Filter.limUnder atTop (fun n ↦ yN n t)
  have hy_open_eq : ∀ {T : ℝ}, t₀ ≤ T → T < T_tot →
      ∃ N δ_T, 0 < δ_T ∧ (∀ t ∈ Icc 0 T, δ_T ≤ y_open t ∧ y_open t ≤ B) ∧
      (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        |y_open t₁ ^ 2 - y_open t₂ ^ 2| ≤ (2 * M_h * B + 2 * M_dg) * |t₁ - t₂|) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt y_open (h (q - t) - c + D (q - t) * g (q - t) / y_open t) t) ∧
      EqOn y_open (yN N) (Icc 0 T) := by
    intro T hT_ge hT_lt
    have hIcc_dg_sub : Icc (q - T) (q - t₀) ⊆ Ioo p q :=
      fun φ hφ ↦ ⟨by dsimp [T_tot] at hT_lt; linarith [hφ.1], by linarith [hφ.2]⟩
    obtain ⟨φ_m, hφ_m_mem, hφ_m_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith : q - T ≤ q - t₀))
      ((hD.mul hg).mono (hIcc_dg_sub.trans Ioo_subset_Icc_self))
    let m_T := D φ_m * g φ_m; let δ_T := min ((-ℓ) / 2) (m_T / (M_h + 1))
    have hmT_pos : 0 < m_T := hdg φ_m (hIcc_dg_sub hφ_m_mem)
    have hδT_pos : 0 < δ_T := lt_min (half_pos (neg_pos.mpr hℓ)) (div_pos hmT_pos (by linarith))
    let N := Nat.ceil (δ_T⁻¹)
    have h_all := fun n (hn : N ≤ n) ↦ hyN_sub n ht₀_pos ht₀_le_ℓ hT_ge hT_lt hφ_m_min hmT_pos
      (by dsimp [δ_seq]; rw [one_div]; exact inv_le_of_inv_le₀ hδT_pos
            ((Nat.le_ceil _).trans (by exact_mod_cast hn.trans (Nat.le_succ n))))
    have h_eq : ∀ n ≥ N, EqOn (yN n) (yN N) (Icc 0 T) := fun n hn ↦ by
      have hT_lt' : T < q - p := hT_lt
      have hmaps : MapsTo (fun φ ↦ q - φ) (Icc (q - T) q) (Icc 0 T) :=
        fun φ hφ ↦ ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      have hsol_k : ∀ k (hk : N ≤ k), ContinuousOn (fun φ ↦ -yN k (q - φ)) (Icc (q - T) q) ∧
          ∀ φ ∈ Ioo (q - T) q, -yN k (q - φ) < 0 ∧
            HasDerivAt (fun φ ↦ -yN k (q - φ)) (h φ - c - D φ * g φ / (-yN k (q - φ))) φ := by
        intro k hk
        refine ⟨((hyN_cont k).comp (continuous_const.sub continuous_id).continuousOn
          fun φ hφ ↦ ⟨(hmaps hφ).1, (hmaps hφ).2.trans hT_lt.le⟩).neg, fun φ hφ ↦ ?_⟩
        have ht : q - φ ∈ Ioo 0 T := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
        have hpos := hδT_pos.trans_le ((h_all k hk).1 (q - φ) (Ioo_subset_Icc_self ht)).1
        have hd := (((h_all k hk).2.2 (q - φ) ht).comp φ
          ((hasDerivAt_const φ q).sub (hasDerivAt_id φ))).neg
        change HasDerivAt (fun s ↦ -yN k (q - s)) _ φ at hd
        refine ⟨neg_neg_iff_pos.mpr hpos, hd.congr_deriv ?_⟩
        simp only [sub_sub_cancel, zero_sub, mul_neg, mul_one, neg_neg]; field_simp [hpos.ne']; ring
      have heq_z := eqOn_of_singularFlux_right_eq (by linarith : q - T ≤ q)
        (fun φ hφ ↦ hdg_nn φ ⟨by linarith [hφ.1, hT_lt'], hφ.2.le⟩)
        (hsol_k n hn).1 (hsol_k n hn).2 (hsol_k N le_rfl).1 (hsol_k N le_rfl).2
        (by simp [hyN0 n, hyN0 N])
      intro t ht
      have hφ_mem : q - t ∈ Icc (q - T) q := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := neg_inj.mp (heq_z hφ_mem); simpa only [sub_sub_cancel] using h1
    have heq_open : EqOn y_open (yN N) (Icc 0 T) := fun t ht ↦
      (tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨N, fun n hn ↦ (h_eq n hn ht).symm⟩)).limUnder_eq
    refine ⟨N, δ_T, hδT_pos, fun t ht ↦ heq_open ht ▸ (h_all N le_rfl).1 t ht,
      fun t₁ ht₁ t₂ ht₂ ↦ by
        rw [heq_open ht₁, heq_open ht₂]; exact (h_all N le_rfl).2.1 t₁ ht₁ t₂ ht₂,
      fun t ht ↦ ?_, heq_open⟩
    have hd := ((h_all N le_rfl).2.2 t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ heq_open hs)
    simpa only [heq_open (Ioo_subset_Icc_self ht)] using hd
  have hy_open0 : y_open 0 = -ℓ :=
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hyN0 n).symm)).limUnder_eq
  have hy_open_cont : ContinuousOn y_open (Ico 0 T_tot) := fun t ht ↦ by
    let T := max t₀ ((t + T_tot) / 2); have hT_lt : T < T_tot := max_lt ht₀_lt (by linarith [ht.2])
    have ht_lt_T : t < T := lt_of_lt_of_le (by linarith [ht.2]) (le_max_right _ _)
    obtain ⟨N, _, _, _, _, _, heq⟩ := hy_open_eq (le_max_left _ _) hT_lt
    have hmem : Icc 0 T ∈ 𝓝[Ico 0 T_tot] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ico 0 T_tot) (Iio_mem_nhds ht_lt_T))
        fun s hs ↦ ⟨hs.1.1, hs.2.le⟩
    have hcN' : ContinuousWithinAt (yN N) (Ico 0 T_tot) t :=
      ((hyN_cont N).mono (Icc_subset_Icc_right hT_lt.le) t ⟨ht.1, ht_lt_T.le⟩).mono_left
        (nhdsWithin_le_iff.mpr hmem)
    exact hcN'.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun s hs ↦ heq hs)
      (heq ⟨ht.1, ht_lt_T.le⟩)
  have hy_open_bnd : ∀ t ∈ Ico 0 T_tot, 0 < y_open t := fun t ht ↦ by
    obtain ⟨_, δ_T, hδT_pos, hbnd, _⟩ := hy_open_eq (le_max_left t₀ ((t + T_tot) / 2))
      (max_lt ht₀_lt (by linarith [ht.2]))
    exact hδT_pos.trans_le (hbnd t ⟨ht.1, (by linarith [ht.2] : t ≤ (t + T_tot) / 2).trans
      (le_max_right _ _)⟩).1
  have hy_open_ode : ∀ t ∈ Ioo 0 T_tot,
      HasDerivAt y_open (h (q - t) - c + D (q - t) * g (q - t) / y_open t) t := fun t ht ↦
    (hy_open_eq (le_max_left t₀ ((t + T_tot) / 2)) (max_lt ht₀_lt
      (by linarith [ht.2]))).choose_spec.choose_spec.2.2.2.1 t
      ⟨ht.1, lt_of_lt_of_le (by linarith [ht.2]) (le_max_right _ _)⟩
  let L_sq := 2 * M_h * B + 2 * M_dg
  have hL_sq_nn : 0 ≤ L_sq := by have := Real.sqrt_nonneg ((1 + ℓ ^ 2) *
    Real.exp ((M_h + 2 * M_dg) * T_tot)); positivity
  have hcauchy : Cauchy (Filter.map (fun t ↦ y_open t ^ 2) (𝓝[<] T_tot)) := by
    rw [Metric.cauchy_iff]; refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    let δ := min T_tot (ε / (2 * (L_sq + 1)))
    refine ⟨(fun t ↦ y_open t ^ 2) '' Ioo (T_tot - δ) T_tot, Filter.image_mem_map
      (Ioo_mem_nhdsLT (sub_lt_self T_tot (lt_min hT_tot (div_pos hε (by positivity))))), ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    obtain ⟨_, _, _, _, hlip, _⟩ := hy_open_eq (le_max_left t₀ (max t₁ t₂))
      (max_lt ht₀_lt (max_lt ht₁.2 ht₂.2))
    have hδ_le : δ ≤ T_tot := min_le_left _ _
    have ht₁_mem : t₁ ∈ Icc 0 (max t₀ (max t₁ t₂)) :=
      ⟨by linarith [ht₁.1], (le_max_left _ _).trans (le_max_right _ _)⟩
    have ht₂_mem : t₂ ∈ Icc 0 (max t₀ (max t₁ t₂)) :=
      ⟨by linarith [ht₂.1], (le_max_right _ _).trans (le_max_right _ _)⟩
    have hdist_t : |t₁ - t₂| < δ :=
      abs_lt.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    have hL_mul : L_sq * δ < ε := by
      have hdiv : L_sq / (2 * (L_sq + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith [min_le_right T_tot (ε / (2 * (L_sq + 1))), hL_sq_nn,
        show L_sq * (ε / (2 * (L_sq + 1))) = ε * (L_sq / (2 * (L_sq + 1))) by ring]
    rw [Real.dist_eq]
    exact (hlip t₁ ht₁_mem t₂ ht₂_mem).trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdist_t.le hL_sq_nn) hL_mul)
  obtain ⟨L_lim, hL_tend⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  have hy_tend_T : Tendsto y_open (𝓝[<] T_tot) (𝓝 (Real.sqrt L_lim)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hL_tend).congr'
      (by filter_upwards [Ioo_mem_nhdsLT hT_tot] with t ht
          rw [Function.comp_apply, Real.sqrt_sq (hy_open_bnd t (Ioo_subset_Ico_self ht)).le])
  let z : ℝ → ℝ := fun φ ↦ if φ = p then -Real.sqrt L_lim else -y_open (q - φ)
  refine ⟨z, fun φ hφ ↦ hφ.1.eq_or_lt.elim (fun heq ↦ heq ▸ ?_) (fun hpφ ↦ ?_), fun φ hφ ↦ ?_,
    by simp [z, hpq.ne', hy_open0]⟩
  · have hmap_tend : Tendsto (fun s ↦ q - s) (𝓝[Ioc p q] p) (𝓝[<] T_tot) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_lt_sub_left hs.1 q⟩
    have hIoc_tend : Tendsto z (𝓝[Ioc p q] p) (𝓝 (z p)) := by
      rw [show z p = -Real.sqrt L_lim from ite_eq_left rfl]
      exact (hy_tend_T.neg.comp hmap_tend).congr'
        (by filter_upwards [self_mem_nhdsWithin] with s hs; simp [z, hs.1.ne'])
    have hcc_eq : Icc p q = insert p (Ioc p q) := by
      ext s; refine ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr ⟨h, h2⟩,
        ?_⟩
      rintro (rfl | ⟨h1, h2⟩); exacts [⟨le_rfl, hpq.le⟩, ⟨h1.le, h2⟩]
    rw [ContinuousWithinAt, hcc_eq, nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds z p, hIoc_tend⟩
  · have hIoc_mem : Ioc p q ∈ 𝓝[Icc p q] φ :=
      mem_of_superset (inter_mem_nhdsWithin (Icc p q) (Ioi_mem_nhds hpφ)) fun s hs ↦ ⟨hs.2, hs.1.2⟩
    have hc_neg : ContinuousOn (fun s ↦ -y_open (q - s)) (Ioc p q) :=
      (hy_open_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun s (hs : s ∈ Ioc p q) ↦ ⟨sub_nonneg.mpr hs.2, by dsimp [T_tot]; linarith [hs.1]⟩).neg
    have hc_at : ContinuousWithinAt (fun s ↦ -y_open (q - s)) (Icc p q) φ :=
      (hc_neg φ ⟨hpφ, hφ.2⟩).mono_left (nhdsWithin_le_iff.mpr hIoc_mem)
    exact hc_at.congr_of_eventuallyEq (Filter.eventually_of_mem hIoc_mem fun s hs ↦ by
      simp [z, hs.1.ne']) (by simp [z, hpφ.ne'])
  · have hqt : q - φ ∈ Ioo 0 T_tot := ⟨sub_pos.mpr hφ.2, by dsimp [T_tot]; linarith [hφ.1]⟩
    have hpos := hy_open_bnd (q - φ) (Ioo_subset_Ico_self hqt)
    have hzeq : z φ = -y_open (q - φ) := ite_eq_right hφ.1.ne'
    have hd := ((hy_open_ode (q - φ) hqt).comp φ ((hasDerivAt_const φ q).sub (hasDerivAt_id φ))).neg
    change HasDerivAt (fun s ↦ -y_open (q - s)) _ φ at hd
    refine ⟨by rw [hzeq]; linarith, (hd.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hφ.1 hφ.2) fun s hs ↦ ite_eq_right hs.1.ne')⟩
    rw [hzeq]; simp only [sub_sub_cancel, zero_sub, mul_neg, mul_one, neg_neg]
    field_simp [hpos.ne']; ring

/-- **Existence for zero terminal value `ℓ = 0`**: for every `c : ℝ`, there exists a solution `z`
continuous on `[p, q]`, strictly negative on `(p, q)`, solving `z' = h - c - (D * g) / z` on
`(p, q)`, and satisfying `z q = 0`. -/
theorem exists_singularFlux_of_zero {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ) (c : ℝ) :
    ∃ z : ℝ → ℝ, ContinuousOn z (Icc p q) ∧
      (∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) ∧ z q = 0 := by
  classical
  let ℓ_seq : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
  have hℓ_neg : ∀ n : ℕ, ℓ_seq n < 0 := fun n ↦ neg_lt_zero.mpr (div_pos one_pos (by positivity))
  have hℓ_tend : Tendsto ℓ_seq atTop (𝓝 0) := by
    simpa only [ℓ_seq, neg_zero] using (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).neg
  choose zN hzN_cont hzN_sol hzN_q using
    fun n : ℕ ↦ exists_singularFlux_of_neg hpq hh hD hg hdg c (hℓ_neg n)
  have hz_mono : ∀ {m n : ℕ}, m ≤ n → ∀ φ ∈ Icc p q, zN m φ ≤ zN n φ := fun {m n} hmn ↦
    singularFlux_mono_speed hpq.le le_rfl (fun φ hφ ↦ (hdg φ hφ).le) (hzN_cont m) (hzN_sol m)
      (hzN_cont n) (hzN_sol n) (by
        rw [hzN_q m, hzN_q n]; exact neg_le_neg (one_div_le_one_div_of_le (by positivity)
          (by gcongr)))
  have hz_nonpos : ∀ n, ∀ φ ∈ Icc p q, zN n φ ≤ 0 := fun n ↦
    singularFlux_nonpos_Icc hpq (hzN_cont n) fun s hs ↦ (hzN_sol n s hs).1
  let z_inf : ℝ → ℝ := fun φ ↦ ⨆ n : ℕ, zN n φ
  have hz_tend : ∀ φ ∈ Icc p q, Tendsto (fun n ↦ zN n φ) atTop (𝓝 (z_inf φ)) := fun φ hφ ↦
    tendsto_atTop_ciSup (fun m n hmn ↦ hz_mono hmn φ hφ)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact hz_nonpos n φ hφ⟩
  obtain ⟨B0, _, hB0⟩ := compact_abs_bound (hzN_cont 0)
  obtain ⟨M_h, _, hMh⟩ := compact_abs_bound (hh.sub (continuousOn_const (c := c)))
  have hz_neg_ab : ∀ a b, p < a → a ≤ b → b < q → ∃ δ > 0, ∀ n, ∀ φ ∈ Icc a b, zN n φ ≤ -δ := by
    intro a b hpa hab hbq; let b' := (b + q) / 2
    have hbb' : b < b' := by dsimp [b']; linarith
    have hab' : a < b' := hab.trans_lt hbb'
    have hIcc_sub : Icc a b' ⊆ Ioo p q :=
      fun φ hφ ↦ ⟨hpa.trans_le hφ.1, hφ.2.trans_lt (by dsimp [b']; linarith)⟩
    obtain ⟨φ_m, hφ_m_mem, hφ_m_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hab'.le) ((hD.mul hg).mono (hIcc_sub.trans Ioo_subset_Icc_self))
    let m := D φ_m * g φ_m; let ε := min 1 (m / ((b' - a) * (M_h + 1)))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (hdg φ_m (hIcc_sub hφ_m_mem))
      (mul_pos (sub_pos.mpr hab') (by positivity)))
    let w : ℝ → ℝ := fun φ ↦ -ε * (b' - φ)
    have hle_w : ∀ n, ∀ φ ∈ Icc a b', zN n φ ≤ w φ := fun n ↦ singularFlux_le_barrier_right hab'
      (fun φ hφ ↦ (hdg φ (hIcc_sub (Ioo_subset_Icc_self hφ))).le)
      (w' := fun _ ↦ ε) (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun φ hφ ↦ by dsimp [w]; nlinarith [hε_pos, hφ.2])
      (fun φ _ ↦
        (((hasDerivAt_const φ b').sub (hasDerivAt_id φ)).const_mul (-ε)).congr_deriv (by ring))
      (fun φ hφ ↦ by
        have hwb : 0 < -w φ ∧ -w φ ≤ ε * (b' - a) := by
          dsimp [w]; constructor <;> nlinarith [hε_pos, hφ.1, hφ.2]
        have hε_le : ε * (b' - a) * (M_h + 1) ≤ m := by
          calc ε * (b' - a) * (M_h + 1) = ε * ((b' - a) * (M_h + 1)) := by ring
            _ ≤ (m / ((b' - a) * (M_h + 1))) * ((b' - a) * (M_h + 1)) := by
                gcongr; exact min_le_right _ _
            _ = m := by field_simp [(sub_pos.mpr hab').ne', (by positivity : M_h + 1 ≠ 0)]
        have hdg_ge : m ≤ D φ * g φ := hφ_m_min (Ioo_subset_Icc_self hφ)
        have hdiv_ge : M_h + 1 ≤ D φ * g φ / (-w φ) := by
          rw [le_div_iff₀ hwb.1]
          exact (mul_le_mul_of_nonneg_left hwb.2 (by positivity)).trans (by linarith)
        have hhc : -M_h ≤ h φ - c :=
          (abs_le.mp (hMh φ (Ioo_subset_Icc_self (hIcc_sub (Ioo_subset_Icc_self hφ))))).1
        have heq_neg : -(D φ * g φ / w φ) = D φ * g φ / (-w φ) := by rw [← div_neg]
        have hε1 : ε ≤ 1 := min_le_left _ _; linarith)
      ((hzN_cont n).mono (hIcc_sub.trans Ioo_subset_Icc_self))
      (fun φ hφ ↦ hzN_sol n φ (hIcc_sub (Ioo_subset_Icc_self hφ)))
      (by
        dsimp [w]; simp only [sub_self, mul_zero]
        exact hz_nonpos n b' (Ioo_subset_Icc_self (hIcc_sub ⟨hab'.le, le_rfl⟩)))
    exact ⟨ε * (b' - b), mul_pos hε_pos (sub_pos.mpr hbb'), fun n φ hφ ↦ by
      have := hle_w n φ ⟨hφ.1, hφ.2.trans hbb'.le⟩; dsimp [w] at this; nlinarith [hε_pos, hφ.2]⟩
  obtain ⟨hcont_inf, hsol_inf⟩ := singularFlux_of_tendsto hpq hh hD hg tendsto_const_nhds
    (fun n ↦ ⟨hzN_cont n, hzN_sol n⟩) hz_tend
    ⟨B0, fun n φ hφ ↦ by linarith [(abs_le.mp (hB0 φ hφ)).1, hz_mono (Nat.zero_le n) φ hφ]⟩
    hz_neg_ab
  refine ⟨z_inf, hcont_inf, hsol_inf, tendsto_nhds_unique (hz_tend q (right_mem_Icc.mpr hpq.le))
    (by simpa only [hzN_q] using hℓ_tend)⟩

/-- **Existence and uniqueness for all nonpositive terminal values `ℓ ≤ 0`**: for every `c : ℝ`
and `ℓ ≤ 0`, there exists a unique solution on `[p, q]` with `z q = ℓ`. -/
theorem existsUnique_singularFlux_of_nonpos {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    (c : ℝ) {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    ∃ z : ℝ → ℝ, (ContinuousOn z (Icc p q) ∧
      (∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) ∧ z q = ℓ) ∧
      ∀ z' : ℝ → ℝ, ContinuousOn z' (Icc p q) →
        (∀ φ ∈ Ioo p q, z' φ < 0 ∧ HasDerivAt z' (h φ - c - D φ * g φ / z' φ) φ) →
        z' q = ℓ → EqOn z' z (Icc p q) := by
  obtain ⟨z, hzc, hzsol, hzq⟩ := hℓ.eq_or_lt.elim
    (fun h0 ↦ h0 ▸ exists_singularFlux_of_zero hpq hh hD hg hdg c)
    (fun hlt ↦ exists_singularFlux_of_neg hpq hh hD hg hdg c hlt)
  exact ⟨z, ⟨hzc, hzsol, hzq⟩, fun z' hz'c hz'sol hz'q ↦
    eqOn_of_singularFlux_right_eq hpq.le (fun φ hφ ↦ (hdg φ hφ).le)
      hz'c hz'sol hzc hzsol (hz'q.trans hzq.symm)⟩

/-- Canonical solution `z_{c, ℓ}` of `z' = h - c - (D * g) / z` on `[p, q]` with `z < 0` on
`(p, q)` and `z q = ℓ ≤ 0`; defaults to `0` when the domain hypotheses fail. -/
def singularFlux (p q : ℝ) (h D g : ℝ → ℝ) (c ℓ : ℝ) : ℝ → ℝ :=
  @dite _ (p < q ∧ ContinuousOn h (Icc p q) ∧ ContinuousOn D (Icc p q) ∧
      ContinuousOn g (Icc p q) ∧ (∀ φ ∈ Ioo p q, 0 < D φ * g φ) ∧ ℓ ≤ 0)
    (Classical.propDecidable _)
    (fun hex ↦ Classical.choose (existsUnique_singularFlux_of_nonpos
      hex.1 hex.2.1 hex.2.2.1 hex.2.2.2.1 hex.2.2.2.2.1 c hex.2.2.2.2.2))
    (fun _ ↦ 0)

/-- Definitional expansion of `ODE.singularFlux`. -/
theorem singularFlux_def (p q : ℝ) (h D g : ℝ → ℝ) (c ℓ : ℝ) :
    singularFlux p q h D g c ℓ =
      @dite _ (p < q ∧ ContinuousOn h (Icc p q) ∧ ContinuousOn D (Icc p q) ∧
          ContinuousOn g (Icc p q) ∧ (∀ φ ∈ Ioo p q, 0 < D φ * g φ) ∧ ℓ ≤ 0)
        (Classical.propDecidable _)
        (fun hex ↦ Classical.choose (existsUnique_singularFlux_of_nonpos
          hex.1 hex.2.1 hex.2.2.1 hex.2.2.2.1 hex.2.2.2.2.1 c hex.2.2.2.2.2))
        (fun _ ↦ 0) := rfl

/-- Specification of `ODE.singularFlux` under valid domain and terminal hypotheses. -/
theorem singularFlux_spec {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    (c : ℝ) {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    ContinuousOn (singularFlux p q h D g c ℓ) (Icc p q) ∧
      (∀ φ ∈ Ioo p q, singularFlux p q h D g c ℓ φ < 0 ∧
        HasDerivAt (singularFlux p q h D g c ℓ)
          (h φ - c - D φ * g φ / singularFlux p q h D g c ℓ φ) φ) ∧
      singularFlux p q h D g c ℓ q = ℓ := by
  have hex : p < q ∧ ContinuousOn h (Icc p q) ∧ ContinuousOn D (Icc p q) ∧
      ContinuousOn g (Icc p q) ∧ (∀ φ ∈ Ioo p q, 0 < D φ * g φ) ∧ ℓ ≤ 0 :=
    ⟨hpq, hh, hD, hg, hdg, hℓ⟩
  rw [singularFlux_def, dite_eq_left hex]
  exact (Classical.choose_spec (existsUnique_singularFlux_of_nonpos
    hex.1 hex.2.1 hex.2.2.1 hex.2.2.2.1 hex.2.2.2.2.1 c hex.2.2.2.2.2)).1

/-- Uniqueness characterization of `ODE.singularFlux` on `[p, q]`. -/
theorem eqOn_singularFlux {p q : ℝ} (hpq : p < q) {h D g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hdg : ∀ φ ∈ Ioo p q, 0 < D φ * g φ)
    (c : ℝ) {ℓ : ℝ} (hℓ : ℓ ≤ 0) {z : ℝ → ℝ}
    (hzc : ContinuousOn z (Icc p q))
    (hz : ∀ φ ∈ Ioo p q, z φ < 0 ∧ HasDerivAt z (h φ - c - D φ * g φ / z φ) φ)
    (hzq : z q = ℓ) : EqOn z (singularFlux p q h D g c ℓ) (Icc p q) := by
  have hs := singularFlux_spec hpq hh hD hg hdg c hℓ
  exact eqOn_of_singularFlux_right_eq hpq.le (fun φ hφ ↦ (hdg φ hφ).le)
    hzc hz hs.1 hs.2.1 (hzq.trans hs.2.2.symm)

end Existence

end ODE

end
