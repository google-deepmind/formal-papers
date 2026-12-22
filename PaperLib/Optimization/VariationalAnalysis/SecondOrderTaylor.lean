module

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
public import Mathlib.Analysis.Convex.Segment

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Second-Order Subdifferential Calculus and Feng–Li Second-Order Taylor Inequalities

Calculus for the Mordukhovich second-order subdifferential
`VariationalAnalysis.innerSecondOrderSubdiff` of $C^{1,1}$ and $C^2$ real-valued functions,
together with the Feng–Li (2020) second-order Taylor remainder inequality:

1. **Structural properties in arbitrary / complete real inner product spaces**:
   - Exact strict positive homogeneity `∂²g(x)(c • d) = c • ∂²g(x)(d)` for `c > 0` in any real
     inner product space (`innerSecondOrderSubdiff_coe_smul_of_pos`).
   - Exact zero-direction collapse `∂²g(x)(0) = {0}` (`innerSecondOrderSubdiff_coe_zero`),
     positive homogeneity whenever `∂²g(x)(d)` is nonempty
     (`innerSecondOrderSubdiff_coe_smul_of_nonempty`), local boundedness
     (`locallyBounded_innerSecondOrderSubdiff_coe`), and closed-graph robustness
     (`mem_innerSecondOrderSubdiff_coe_of_tendsto`) in any complete real inner product space.
   - For $C^2$ functions on any complete real inner product space: nonemptiness, compactness,
     positive homogeneity, extremal inner-product attainment, and the open- and closed-segment
     second-order Taylor remainder formulas (`nonempty_innerSecondOrderSubdiff_coe_of_contDiff`,
     `isCompact_innerSecondOrderSubdiff_coe_of_contDiff`,
     `innerSecondOrderSubdiff_coe_smul_of_contDiff`,
     `exists_mem_innerSecondOrderSubdiff_isMaxOn_of_contDiff`,
     `exists_mem_innerSecondOrderSubdiff_isMinOn_of_contDiff`,
     `exists_mem_openSegment_innerSecondOrderSubdiff_le_and_ge_of_contDiff`,
     `exists_mem_segment_innerSecondOrderSubdiff_le_and_ge_of_contDiff`).
2. **Finite-dimensional $C^{1,1}$ calculus and Feng–Li Second-Order Taylor Inequality Formula**:
   - Nonemptiness, compactness, positive homogeneity, and min/max linear-functional attainment
     over `∂²g(x)(d)` (`nonempty_innerSecondOrderSubdiff_coe`,
     `isCompact_innerSecondOrderSubdiff_coe`, `innerSecondOrderSubdiff_coe_smul`,
     `exists_mem_innerSecondOrderSubdiff_isMaxOn`, `exists_mem_innerSecondOrderSubdiff_isMinOn`).
   - Along any segment `[a, b]` on which `g` is $C^1$ with locally Lipschitz gradient, there exist
     `ξ ∈ openSegment ℝ a b` (and `segment ℝ a b`) and second-order subgradients
     `z', z ∈ ∂²g(ξ)(b - a)` satisfying
     $$\frac{1}{2}\langle z', b - a\rangle \le g(b) - g(a) - \langle \nabla g(a), b - a\rangle \le
       \frac{1}{2}\langle z, b - a\rangle$$
     (`exists_mem_openSegment_innerSecondOrderSubdiff_le_and_ge`,
     `exists_mem_segment_innerSecondOrderSubdiff_le_and_ge`).
3. **Non-vacuity and sharpness witnesses**: concrete non-$C^2$ $C^{1,1}$ spline `c11NegHalfAbsSq`
   (`x ↦ -(1 / 2) * x * |x|`) exhibiting two-element limiting second-order subdifferential
   `∂²g(0)(1) = {-1, 1}`, exact two-sided Feng–Li bounds on `[-1, 1]`, and a $C^1$ non-$C^{1,1}$
   sharpness counterexample `t ↦ (2 / 3) * t * Real.sqrt |t|`.

Supported under standard Lean axioms.

## Main declarations

- `VariationalAnalysis.innerSecondOrderSubdiff_coe_zero`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_smul_of_pos`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_smul_of_nonempty`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_smul_of_contDiff`,
  `VariationalAnalysis.innerSecondOrderSubdiff_coe_smul`,
  `VariationalAnalysis.nonempty_innerSecondOrderSubdiff_coe_of_contDiff`,
  `VariationalAnalysis.isCompact_innerSecondOrderSubdiff_coe_of_contDiff`,
  `VariationalAnalysis.nonempty_innerSecondOrderSubdiff_coe`,
  `VariationalAnalysis.isCompact_innerSecondOrderSubdiff_coe`,
  `VariationalAnalysis.locallyBounded_innerSecondOrderSubdiff_coe`,
  `VariationalAnalysis.mem_innerSecondOrderSubdiff_coe_of_tendsto`,
  `VariationalAnalysis.exists_mem_innerSecondOrderSubdiff_isMaxOn_of_contDiff`,
  `VariationalAnalysis.exists_mem_innerSecondOrderSubdiff_isMinOn_of_contDiff`,
  `VariationalAnalysis.exists_mem_innerSecondOrderSubdiff_isMaxOn`,
  `VariationalAnalysis.exists_mem_innerSecondOrderSubdiff_isMinOn`.
- `VariationalAnalysis.exists_mem_openSegment_innerSecondOrderSubdiff_le_and_ge_of_contDiff`,
  `VariationalAnalysis.exists_mem_segment_innerSecondOrderSubdiff_le_and_ge_of_contDiff`,
  `VariationalAnalysis.exists_mem_openSegment_innerSecondOrderSubdiff_le_and_ge`,
  `VariationalAnalysis.exists_mem_segment_innerSecondOrderSubdiff_le_and_ge`.
- `VariationalAnalysis.c11NegHalfAbsSq`,
  `VariationalAnalysis.innerSecondOrderSubdiff_c11NegHalfAbsSq_zero`,
  `VariationalAnalysis.c11NegHalfAbsSq_secondOrderTaylor_witness`,
  `VariationalAnalysis.exists_nontrivial_c1_not_locallyLipschitz_gradient`.

## References

* Nguyen Van Tuyen, *On second-order Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$
  vector optimization problems*, arXiv:2503.00927 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

section PrivateHelpers

private lemma continuousAt_gradient_of_c1 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H} (hg : ContDiffAt ℝ 1 g x) :
    ContinuousAt (gradient g) x :=
  (InnerProductSpace.toDual ℝ H).symm.continuous.continuousAt.comp
    (hg.continuousAt_fderiv one_ne_zero)

private lemma hasFDerivAt_gradient_of_c1 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H} (hg : ContDiffAt ℝ 1 g x) :
    HasFDerivAt g (innerSL ℝ (gradient g x)) x := by
  have hg' := (hg.differentiableAt one_ne_zero).hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ H (gradient g x) = innerSL ℝ (gradient g x) := rfl
  rwa [← hdual, gradient, LinearIsometryEquiv.apply_symm_apply]

private lemma line_hasDerivAt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a d : H) (s : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t • d) d s := by
  simpa only [zero_add, one_smul] using ((hasDerivAt_id' s).smul_const d).const_add a

private lemma line_hasStrictFDerivAt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a d : H) (s : ℝ) :
    HasStrictFDerivAt (fun t : ℝ ↦ a + t • d)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d) s :=
  ((hasStrictFDerivAt_id s).smul_const d).const_add a

private lemma clarkeSubdiff_congr_nhds_local {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f₁ f₂ : E → ℝ} {x : E} (h : f₁ =ᶠ[𝓝 x] f₂) :
    clarkeSubdiff f₁ x = clarkeSubdiff f₂ x := by
  have hdir (v : E) : clarkeDirDeriv f₁ x v = clarkeDirDeriv f₂ x v := by
    rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
    refine Filter.limsup_congr ?_
    obtain ⟨U, hU, hU_open, hxU⟩ := eventually_nhds_iff.1 h
    have hev1 : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), p.1 ∈ U :=
      tendsto_fst.eventually (hU_open.mem_nhds hxU)
    have hadd_lim : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hfst : Tendsto (Prod.fst : E × ℝ → E) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := tendsto_fst
      have hsnd : Tendsto (Prod.snd : E × ℝ → ℝ) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      simpa only [zero_smul, add_zero] using hfst.add (hsnd.smul_const v)
    have hev2 : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), p.1 + p.2 • v ∈ U :=
      hadd_lim.eventually (hU_open.mem_nhds hxU)
    filter_upwards [hev1, hev2] with p hp1 hp2
    rw [hU p.1 hp1, hU (p.1 + p.2 • v) hp2]
  ext ξ
  simp [clarkeSubdiff_def, hdir]

private lemma innerFrechetSubdiff_coe_congr_nhds {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (h : f₁ =ᶠ[𝓝 x] f₂) :
    innerFrechetSubdiff (fun z ↦ (f₁ z : EReal)) x =
      innerFrechetSubdiff (fun z ↦ (f₂ z : EReal)) x := by
  have h0 : f₁ x = f₂ x := h.self_of_nhds
  ext w
  simp only [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
  constructor
  · intro h1 ε hε
    filter_upwards [h, h1 ε hε] with y hy hy_ineq
    linarith
  · intro h2 ε hε
    filter_upwards [h, h2 ε hε] with y hy hy_ineq
    linarith

private lemma mem_segment_unit_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {a b : H} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a + t • (b - a) ∈ segment ℝ a b := by
  refine ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
  rw [sub_smul, one_smul, smul_sub]
  abel

private lemma mem_openSegment_unit_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {a b : H} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    a + t • (b - a) ∈ openSegment ℝ a b := by
  refine ⟨1 - t, t, sub_pos.2 ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
  rw [sub_smul, one_smul, smul_sub]
  abel

private lemma exists_clarkeSubdiff_second_order_remainder_on {f g : ℝ → ℝ} {t₀ t : ℝ}
    (hsub : t₀ < t) (hf : ∀ s ∈ Set.Icc t₀ t, HasDerivAt f (g s) s)
    (hg : ∀ z ∈ Set.Icc t₀ t, IsLocallyLipschitzAt g z) :
    ∃ c ∈ Set.Ioo t₀ t, ∃ ξ ∈ clarkeSubdiff g c,
      f t = f t₀ + g t₀ * (t - t₀) + (ξ 1 / 2) * (t - t₀) ^ 2 := by
  let fExt : ℝ → ℝ := fun s ↦
    if s < t₀ then f t₀ + g t₀ * (s - t₀)
    else if s ≤ t then f s
    else f t + g t * (s - t)
  let gExt : ℝ → ℝ := fun s ↦
    if s < t₀ then g t₀
    else if s ≤ t then g s
    else g t
  have hExt_eq_Icc : ∀ s ∈ Set.Icc t₀ t, fExt s = f s := fun s hs ↦ by
    simp only [fExt, not_lt.mpr hs.1, ↓reduceIte, hs.2]
  have hgExt_eq_Icc : ∀ s ∈ Set.Icc t₀ t, gExt s = g s := fun s hs ↦ by
    simp only [gExt, not_lt.mpr hs.1, ↓reduceIte, hs.2]
  have hExt_eq_Ici_t : ∀ s ∈ Set.Ici t, fExt s = f t + g t * (s - t) := fun s hs ↦ by
    have hs_ge : t₀ < s := hsub.trans_le (Set.mem_Ici.mp hs)
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hgt
    · simp [fExt, not_lt.mpr hsub.le]
    · simp [fExt, not_lt.mpr hs_ge.le, not_le.mpr hgt]
  have hExt_deriv : ∀ s, HasDerivAt fExt (gExt s) s := by
    intro s
    rcases lt_trichotomy s t₀ with hs_lt | hs_eq | hs_gt
    · have hev : fExt =ᶠ[𝓝 s] fun u ↦ f t₀ + g t₀ * (u - t₀) :=
        Filter.eventually_of_mem (Iio_mem_nhds hs_lt) fun u (hu : u < t₀) ↦ by
          simp only [fExt, hu, ↓reduceIte]
      have hlin : HasDerivAt (fun u ↦ f t₀ + g t₀ * (u - t₀)) (g t₀) s := by
        simpa using (((hasDerivAt_id' s).sub_const t₀).const_mul (g t₀)).const_add (f t₀)
      simpa [gExt, hs_lt] using hlin.congr_of_eventuallyEq hev
    · subst hs_eq
      have hleft : HasDerivWithinAt fExt (g s) (Set.Iic s) s := by
        have hlin : HasDerivWithinAt (fun u ↦ f s + g s * (u - s)) (g s) (Set.Iic s) s := by
          simpa using (((hasDerivWithinAt_id s _).sub_const s).const_mul (g s)).const_add (f s)
        refine hlin.congr (fun u hu ↦ ?_) (by simp [fExt, hsub.le])
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hu) with hu_lt | rfl
        · simp [fExt, hu_lt]
        · simp [fExt, hsub.le]
      have hright : HasDerivWithinAt fExt (g s) (Set.Ici s) s := by
        have hf0 : HasDerivWithinAt f (g s) (Set.Icc s t) s :=
          (hf s ⟨le_rfl, hsub.le⟩).hasDerivWithinAt
        have hev : fExt =ᶠ[𝓝[Set.Ici s] s] f :=
          eventually_of_mem (Icc_mem_nhdsGE hsub) fun u hu ↦ hExt_eq_Icc u hu
        exact (hf0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hsub)).congr_of_eventuallyEq hev
          (hExt_eq_Icc s ⟨le_rfl, hsub.le⟩)
      have hjoin := hleft.union hright
      rw [Set.Iic_union_Ici] at hjoin
      simpa [gExt, hsub.le] using (hasDerivWithinAt_univ.mp hjoin)
    · rcases lt_trichotomy s t with hst | hs_eq_t | hts
      · have hev : fExt =ᶠ[𝓝 s] f :=
          Filter.eventually_of_mem (Ioo_mem_nhds hs_gt hst) fun u hu ↦
            hExt_eq_Icc u ⟨hu.1.le, hu.2.le⟩
        have h1 := (hf s ⟨hs_gt.le, hst.le⟩).congr_of_eventuallyEq hev
        simpa [gExt, not_lt.mpr hs_gt.le, hst.le] using h1
      · subst hs_eq_t
        have hleft : HasDerivWithinAt fExt (g s) (Set.Iic s) s := by
          have hft : HasDerivWithinAt f (g s) (Set.Icc t₀ s) s :=
            (hf s ⟨hsub.le, le_rfl⟩).hasDerivWithinAt
          have hev : fExt =ᶠ[𝓝[Set.Iic s] s] f :=
            eventually_of_mem (Icc_mem_nhdsLE hsub) fun u hu ↦ hExt_eq_Icc u hu
          exact (hft.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hsub)).congr_of_eventuallyEq hev
            (hExt_eq_Icc s ⟨hsub.le, le_rfl⟩)
        have hright : HasDerivWithinAt fExt (g s) (Set.Ici s) s := by
          have hlin : HasDerivWithinAt (fun u ↦ f s + g s * (u - s)) (g s) (Set.Ici s) s := by
            simpa using (((hasDerivWithinAt_id s _).sub_const s).const_mul (g s)).const_add (f s)
          exact hlin.congr hExt_eq_Ici_t (hExt_eq_Ici_t s le_rfl)
        have hjoin := hleft.union hright
        rw [Set.Iic_union_Ici] at hjoin
        simpa [gExt, not_lt.mpr hsub.le] using (hasDerivWithinAt_univ.mp hjoin)
      · have hev : fExt =ᶠ[𝓝 s] fun u ↦ f t + g t * (u - t) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hts) fun u hu ↦ by
            have hu' : ¬ u < t₀ := not_lt.mpr (hsub.trans hu).le
            have hu'' : ¬ u ≤ t := not_le.mpr hu
            simp [fExt, hu', hu'']
        have hlin : HasDerivAt (fun u ↦ f t + g t * (u - t)) (g t) s := by
          simpa using (((hasDerivAt_id' s).sub_const t).const_mul (g t)).const_add (f t)
        simpa [gExt, not_lt.mpr (hsub.trans hts).le, not_le.mpr hts] using
          hlin.congr_of_eventuallyEq hev
  have hgExt_seg : ∀ z ∈ segment ℝ t₀ t, IsLocallyLipschitzAt gExt z := by
    intro z hz
    rw [segment_eq_Icc hsub.le] at hz
    rcases hg z hz with ⟨K, hK0, U, hU, hlip⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨K, hK0, Metric.ball z r, Metric.ball_mem_nhds z hr, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hg_clamp (u : ℝ) : gExt u = g (max t₀ (min u t)) := by
      rcases lt_or_ge u t₀ with hu_lt | hu_ge
      · have hmin : min u t ≤ t₀ := (min_le_left u t).trans hu_lt.le
        simp [gExt, hu_lt, max_eq_left hmin]
      · rcases le_or_gt u t with hu_le | hu_gt
        · simp [gExt, not_lt.mpr hu_ge, hu_le, max_eq_right hu_ge]
        · simp [gExt, not_lt.mpr hu_ge, not_le.mpr hu_gt, min_eq_right hu_gt.le,
            max_eq_right hsub.le]
    have hmem_ball (u : ℝ) (hu : u ∈ Metric.ball z r) : max t₀ (min u t) ∈ Metric.ball z r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu ⊢
      have hmin_lt : min u t < z + r := (min_le_left u t).trans_lt (by linarith [hu.2])
      have hmin_gt : z - r < min u t := lt_min (by linarith [hu.1]) (by linarith [hz.2, hr])
      have hmax_lt : max t₀ (min u t) < z + r := max_lt (by linarith [hz.1, hr]) hmin_lt
      have hmax_gt : z - r < max t₀ (min u t) := hmin_gt.trans_le (le_max_right t₀ (min u t))
      exact ⟨by linarith, by linarith⟩
    have hclamp_diff (u₁ u₂ : ℝ) :
        |max t₀ (min u₁ t) - max t₀ (min u₂ t)| ≤ |u₁ - u₂| := by
      have hmin_diff (a b : ℝ) : |min a t - min b t| ≤ |a - b| := by
        rw [abs_sub_le_iff]
        rcases le_total a t with ha | ha <;> rcases le_total b t with hb | hb
        · simp only [min_eq_left ha, min_eq_left hb]
          exact ⟨by linarith [le_abs_self (a - b)], by linarith [neg_le_abs (a - b)]⟩
        · simp only [min_eq_left ha, min_eq_right hb]
          exact ⟨by linarith [abs_nonneg (a - b)], by linarith [neg_le_abs (a - b)]⟩
        · simp only [min_eq_right ha, min_eq_left hb]
          exact ⟨by linarith [le_abs_self (a - b)], by linarith [abs_nonneg (a - b)]⟩
        · simp only [min_eq_right ha, min_eq_right hb, sub_self]
          exact ⟨abs_nonneg _, abs_nonneg _⟩
      have hmax_diff (a b : ℝ) : |max t₀ a - max t₀ b| ≤ |a - b| := by
        rw [abs_sub_le_iff]
        rcases le_total t₀ a with ha | ha <;> rcases le_total t₀ b with hb | hb
        · simp only [max_eq_right ha, max_eq_right hb]
          exact ⟨by linarith [le_abs_self (a - b)], by linarith [neg_le_abs (a - b)]⟩
        · simp only [max_eq_right ha, max_eq_left hb]
          exact ⟨by linarith [le_abs_self (a - b)], by linarith [abs_nonneg (a - b)]⟩
        · simp only [max_eq_left ha, max_eq_right hb]
          exact ⟨by linarith [abs_nonneg (a - b)], by linarith [neg_le_abs (a - b)]⟩
        · simp only [max_eq_left ha, max_eq_left hb, sub_self]
          exact ⟨abs_nonneg _, abs_nonneg _⟩
      exact (hmax_diff _ _).trans (hmin_diff u₁ u₂)
    rw [hg_clamp y₁, hg_clamp y₂]
    calc |g (max t₀ (min y₁ t)) - g (max t₀ (min y₂ t))|
        ≤ K * ‖max t₀ (min y₁ t) - max t₀ (min y₂ t)‖ :=
          hlip _ (hball (hmem_ball y₁ hy₁)) _ (hball (hmem_ball y₂ hy₂))
      _ ≤ K * ‖y₁ - y₂‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hclamp_diff y₁ y₂) hK0
  obtain ⟨c, hc_open, ξ, hξ, hrem⟩ :=
    exists_clarkeSubdiff_second_order_remainder hExt_deriv hgExt_seg hsub.ne'
  have hc_ioo : c ∈ Set.Ioo t₀ t := by rwa [openSegment_eq_Ioo hsub] at hc_open
  have hev_g : gExt =ᶠ[𝓝 c] g :=
    Filter.eventually_of_mem (Ioo_mem_nhds hc_ioo.1 hc_ioo.2) fun u hu ↦
      hgExt_eq_Icc u ⟨hu.1.le, hu.2.le⟩
  rw [clarkeSubdiff_congr_nhds_local hev_g] at hξ
  rw [hExt_eq_Icc t ⟨hsub.le, le_rfl⟩, hExt_eq_Icc t₀ ⟨le_rfl, hsub.le⟩,
    hgExt_eq_Icc t₀ ⟨le_rfl, hsub.le⟩] at hrem
  exact ⟨c, hc_ioo, ξ, hξ, hrem⟩

end PrivateHelpers

section PropertiesC11

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact zero-direction evaluation of `innerSecondOrderSubdiff`: for a `C¹` function `g` with
locally Lipschitz gradient at `x` in a complete real inner product space, `∂²g(x)(0) = {0}`. -/
theorem innerSecondOrderSubdiff_coe_zero [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x) :
    innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) 0 = {0} := by
  refine Subset.antisymm (fun v hv ↦ ?_) (Set.singleton_subset_iff.2 ?_)
  · obtain ⟨K, R, hR, hLipU⟩ := hLip.exists_ball_lipschitzOnWith
    have hbd := norm_le_of_mem_innerSecondOrderSubdiff hg (Metric.ball_mem_nhds x hR) hLipU hv
    rw [norm_zero, mul_zero, norm_le_zero_iff] at hbd
    exact hbd
  · rw [mem_innerSecondOrderSubdiff_iff]
    refine innerRegularCoderivative_subset_innerLimitingCoderivative _ _ _ _ ?_
    rw [mem_innerRegularCoderivative_iff, map_zero, zero_mem_regularCoderivative_zero_iff,
      innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt hg, Set.mem_singleton_iff]

/-- **Nonemptiness** of `∂²g(x)(d)` for a `C²` function `g` at `x` on any complete real inner
product space. -/
theorem nonempty_innerSecondOrderSubdiff_coe_of_contDiff [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 2 g x) (d : H) :
    (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d).Nonempty := by
  rw [innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt hg d]
  exact Set.singleton_nonempty _

/-- **Nonemptiness** of `∂²g(x)(d)` for a `C¹` function `g` with locally Lipschitz gradient at `x`
on a finite-dimensional real inner product space. -/
theorem nonempty_innerSecondOrderSubdiff_coe [FiniteDimensional ℝ H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x) (d : H) :
    (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d).Nonempty := by
  obtain ⟨_, R, hR, hLipU⟩ := hLip.exists_ball_lipschitzOnWith
  obtain ⟨A, hA⟩ := nonempty_bouligandJacobian (Metric.ball_mem_nhds x hR) hLipU
  refine ⟨ContinuousLinearMap.adjoint A d, ?_⟩
  rw [innerSecondOrderSubdiff_coe_eq_innerLimitingCoderivative_gradient hg d]
  exact adjoint_mem_innerLimitingCoderivative_of_mem_bouligandJacobian hLip hA d

/-- **Compactness** of `∂²g(x)(d)` for a `C²` function `g` at `x` on any complete real inner
product space. -/
theorem isCompact_innerSecondOrderSubdiff_coe_of_contDiff [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 2 g x) (d : H) :
    IsCompact (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d) := by
  rw [innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt hg d]
  exact isCompact_singleton

/-- **Compactness** of `∂²g(x)(d)` for a `C¹` function `g` with locally Lipschitz gradient at `x`
on a finite-dimensional real inner product space. -/
theorem isCompact_innerSecondOrderSubdiff_coe [FiniteDimensional ℝ H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x) (d : H) :
    IsCompact (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d) := by
  obtain ⟨K, R, hR, hLipU⟩ := hLip.exists_ball_lipschitzOnWith
  refine (isCompact_closedBall (0 : H) ((K : ℝ) * ‖d‖)).of_isClosed_subset
    (isClosed_innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d) fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_innerSecondOrderSubdiff hg (Metric.ball_mem_nhds x hR) hLipU hv

/-- **Exact strict positive homogeneity** of `innerSecondOrderSubdiff` in `d` for any `c > 0` on an
arbitrary real inner product space (without completeness or finite-dimensionality). -/
theorem innerSecondOrderSubdiff_coe_smul_of_pos {g : H → ℝ} {x xStar : H} {c : ℝ} (hc : 0 < c)
    (d : H) :
    innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x xStar (c • d) =
      c • innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x xStar d := by
  refine Subset.antisymm ?_ ?_
  · intro v hv
    refine ⟨c⁻¹ • v, ?_, smul_inv_smul₀ hc.ne' v⟩
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using
      smul_mem_innerSecondOrderSubdiff (inv_nonneg.2 hc.le) hv
  · rintro _ ⟨v, hv, rfl⟩
    exact smul_mem_innerSecondOrderSubdiff hc.le hv

/-- **Exact positive homogeneity** of `∂²g(x)(d)` in `d` for all `c ≥ 0` on a complete real inner
product space, whenever `∂²g(x)(d)` is nonempty. -/
theorem innerSecondOrderSubdiff_coe_smul_of_nonempty [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x)
    {c : ℝ} (hc : 0 ≤ c) {d : H}
    (hne : (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d).Nonempty) :
    innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) (c • d) =
      c • innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, innerSecondOrderSubdiff_coe_zero hg hLip]
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_smul_set, zero_smul]
    constructor
    · rintro rfl
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, hu, rfl⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  · exact innerSecondOrderSubdiff_coe_smul_of_pos hc_pos d

/-- **Exact positive homogeneity** of `∂²g(x)(d)` in `d` for all `c ≥ 0` and a `C²` function `g`
at `x` on any complete real inner product space. -/
theorem innerSecondOrderSubdiff_coe_smul_of_contDiff [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 2 g x) {c : ℝ} (hc : 0 ≤ c) (d : H) :
    innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) (c • d) =
      c • innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt hg 0,
      innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt hg d, map_zero,
      Set.smul_set_singleton, zero_smul]
  · exact innerSecondOrderSubdiff_coe_smul_of_pos hc_pos d

/-- **Exact positive homogeneity** of `∂²g(x)(d)` in `d` for all `c ≥ 0`:
`∂²g(x)(c • d) = c • ∂²g(x)(d)`. -/
theorem innerSecondOrderSubdiff_coe_smul [FiniteDimensional ℝ H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x)
    {c : ℝ} (hc : 0 ≤ c) (d : H) :
    innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) (c • d) =
      c • innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d :=
  innerSecondOrderSubdiff_coe_smul_of_nonempty hg hLip hc
    (nonempty_innerSecondOrderSubdiff_coe hg hLip d)

/-- **Local boundedness** of `z ↦ ∂²g(z)(d)` around `x` when `g` is `C¹` at `x` and `gradient g`
is locally Lipschitz at `x`: there exist `U ∈ 𝓝 x` and `R ≥ 0` such that `‖v‖ ≤ R` for all
`z ∈ U` and `v ∈ ∂²g(z)(d)`. -/
theorem locallyBounded_innerSecondOrderSubdiff_coe [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x) (d : H) :
    ∃ U ∈ 𝓝 x, ∃ R : ℝ, 0 ≤ R ∧
      ∀ z ∈ U, ∀ v ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) z (gradient g z) d,
        ‖v‖ ≤ R := by
  obtain ⟨K, r, hr, hLipU⟩ := hLip.exists_ball_lipschitzOnWith
  have hc1_nhds : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 g z := hg.eventually (by decide)
  refine ⟨Metric.ball x r ∩ {z | ContDiffAt ℝ 1 g z},
    Filter.inter_mem (Metric.ball_mem_nhds x hr) hc1_nhds, (K : ℝ) * ‖d‖, by positivity,
    fun z ⟨hz_ball, hz_c1⟩ v hv ↦ ?_⟩
  exact norm_le_of_mem_innerSecondOrderSubdiff hz_c1 (Metric.isOpen_ball.mem_nhds hz_ball) hLipU hv

/-- **Sequential graph closedness** of `z ↦ ∂²g(z)(d)` for a `C¹` function `g` at `x`. -/
theorem mem_innerSecondOrderSubdiff_coe_of_tendsto [CompleteSpace H] {g : H → ℝ} {x d v : H}
    {xn dn vn : ℕ → H} (hg : ContDiffAt ℝ 1 g x)
    (hmem : ∀ n, vn n ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) (xn n)
      (gradient g (xn n)) (dn n))
    (hx : Tendsto xn atTop (𝓝 x)) (hd : Tendsto dn atTop (𝓝 d))
    (hv : Tendsto vn atTop (𝓝 v)) :
    v ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) x (gradient g x) d :=
  mem_innerSecondOrderSubdiff_of_tendsto hmem hx
    ((continuousAt_gradient_of_c1 hg).tendsto.comp hx) hd hv

/-- Inner-product **maximum attainment** over `∂²g(x)(d)` for a `C²` function `g` at `x` on any
complete real inner product space. -/
theorem exists_mem_innerSecondOrderSubdiff_isMaxOn_of_contDiff [CompleteSpace H] {g : H → ℝ}
    {x : H} (hg : ContDiffAt ℝ 2 g x) (d u : H) :
    ∃ ξ ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d,
      ∀ η ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d,
        ⟪η, u⟫_ℝ ≤ ⟪ξ, u⟫_ℝ := by
  rw [innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt hg d]
  exact ⟨_, Set.mem_singleton _, fun _ hη ↦ le_of_eq (by rw [Set.mem_singleton_iff.1 hη])⟩

/-- Compact inner-product **maximum attainment** over `∂²g(x)(d)`. -/
theorem exists_mem_innerSecondOrderSubdiff_isMaxOn [FiniteDimensional ℝ H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x) (d u : H) :
    ∃ ξ ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d,
      ∀ η ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d,
        ⟪η, u⟫_ℝ ≤ ⟪ξ, u⟫_ℝ := by
  have hcomp := isCompact_innerSecondOrderSubdiff_coe hg hLip d
  have hne := nonempty_innerSecondOrderSubdiff_coe hg hLip d
  have hcont : ContinuousOn (fun ξ : H ↦ ⟪ξ, u⟫_ℝ)
      (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d) :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨ξ, hξ_mem, hξ_max⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨ξ, hξ_mem, fun η hη ↦ isMaxOn_iff.1 hξ_max η hη⟩

/-- Inner-product **minimum attainment** over `∂²g(x)(d)` for a `C²` function `g` at `x` on any
complete real inner product space. -/
theorem exists_mem_innerSecondOrderSubdiff_isMinOn_of_contDiff [CompleteSpace H] {g : H → ℝ}
    {x : H} (hg : ContDiffAt ℝ 2 g x) (d u : H) :
    ∃ ξ ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d,
      ∀ η ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d,
        ⟪ξ, u⟫_ℝ ≤ ⟪η, u⟫_ℝ := by
  rw [innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt hg d]
  exact ⟨_, Set.mem_singleton _, fun _ hη ↦ le_of_eq (by rw [Set.mem_singleton_iff.1 hη])⟩

/-- Compact inner-product **minimum attainment** over `∂²g(x)(d)`. -/
theorem exists_mem_innerSecondOrderSubdiff_isMinOn [FiniteDimensional ℝ H] {g : H → ℝ} {x : H}
    (hg : ContDiffAt ℝ 1 g x) (hLip : LocallyLipschitzAt (gradient g) x) (d u : H) :
    ∃ ξ ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d,
      ∀ η ∈ innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d,
        ⟪ξ, u⟫_ℝ ≤ ⟪η, u⟫_ℝ := by
  have hcomp := isCompact_innerSecondOrderSubdiff_coe hg hLip d
  have hne := nonempty_innerSecondOrderSubdiff_coe hg hLip d
  have hcont : ContinuousOn (fun ξ : H ↦ ⟪ξ, u⟫_ℝ)
      (innerSecondOrderSubdiff (fun z ↦ (g z : EReal)) x (gradient g x) d) :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨ξ, hξ_mem, hξ_min⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨ξ, hξ_mem, fun η hη ↦ isMinOn_iff.1 hξ_min η hη⟩

end PropertiesC11

section FengLiTaylor

/-- **Feng–Li (2020) Second-Order Taylor Inequality Formula** (open-segment form): if `H` is a
finite-dimensional real inner product space and `g : H → ℝ` is `C¹` with locally Lipschitz gradient
at every point of `segment ℝ a b`, then there exist `ξ ∈ openSegment ℝ a b` and
`z', z ∈ ∂²g(ξ)(b - a)` such that
`⟪z', b - a⟫_ℝ / 2 ≤ g b - g a - ⟪gradient g a, b - a⟫_ℝ ≤ ⟪z, b - a⟫_ℝ / 2`. -/
theorem exists_mem_openSegment_innerSecondOrderSubdiff_le_and_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → ℝ} {a b : H}
    (hc1 : ∀ x ∈ segment ℝ a b, ContDiffAt ℝ 1 g x)
    (hLip : ∀ x ∈ segment ℝ a b, LocallyLipschitzAt (gradient g) x) :
    ∃ ξ ∈ openSegment ℝ a b,
      ∃ z' ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) ξ (gradient g ξ) (b - a),
      ∃ z ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) ξ (gradient g ξ) (b - a),
        (1 / 2 : ℝ) * ⟪z', b - a⟫_ℝ ≤ g b - g a - ⟪gradient g a, b - a⟫_ℝ ∧
        g b - g a - ⟪gradient g a, b - a⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪z, b - a⟫_ℝ := by
  let d : H := b - a
  let φ : ℝ → ℝ := fun t ↦ g (a + t • d)
  let ψ : ℝ → ℝ := fun t ↦ ⟪gradient g (a + t • d), d⟫_ℝ
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦ by
    have hmem : a + t • d ∈ segment ℝ a b := mem_segment_unit_iff ht
    have hg_fderiv : HasFDerivAt g (innerSL ℝ (gradient g (a + t • d))) (a + t • d) :=
      hasFDerivAt_gradient_of_c1 (hc1 (a + t • d) hmem)
    have hc : HasDerivAt (fun s : ℝ ↦ g (a + s • d))
        ((innerSL ℝ (gradient g (a + t • d))) d) t :=
      HasFDerivAt.comp_hasDerivAt t hg_fderiv (line_hasDerivAt a d t)
    simpa only [φ, ψ, innerSL_apply_apply] using hc
  have hψ_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLocallyLipschitzAt ψ t := fun t ht ↦ by
    have hmem : a + t • d ∈ segment ℝ a b := mem_segment_unit_iff ht
    rw [← locallyLipschitzAt_iff_isLocallyLipschitzAt]
    have h1 : LocallyLipschitzAt (fun y : H ↦ ⟪y, d⟫_ℝ) (gradient g (a + t • d)) := by
      have hlin : LipschitzWith ‖innerSL ℝ d‖₊ (fun y : H ↦ ⟪d, y⟫_ℝ) := (innerSL ℝ d).lipschitzWith
      simpa only [real_inner_comm] using hlin.locallyLipschitzAt (gradient g (a + t • d))
    have hline_lip : LocallyLipschitzAt (fun s : ℝ ↦ a + s • d) t :=
      (line_hasStrictFDerivAt a d t).locallyLipschitzAt
    have hcomp1 : LocallyLipschitzAt (fun s : ℝ ↦ gradient g (a + s • d)) t :=
      LocallyLipschitzAt.comp (H := gradient g) (F' := fun s : ℝ ↦ a + s • d)
        (hLip (a + t • d) hmem) hline_lip
    exact LocallyLipschitzAt.comp (H := fun y : H ↦ ⟪y, d⟫_ℝ)
      (F' := fun s : ℝ ↦ gradient g (a + s • d)) h1 hcomp1
  obtain ⟨c, hc_ioo, ζ, hζ_cl, hrem⟩ :=
    exists_clarkeSubdiff_second_order_remainder_on zero_lt_one hφ_deriv hψ_lip
  have hξ_mem : a + c • d ∈ segment ℝ a b :=
    mem_segment_unit_iff ⟨hc_ioo.1.le, hc_ioo.2.le⟩
  have hξ_open : a + c • d ∈ openSegment ℝ a b := mem_openSegment_unit_iff hc_ioo
  have hc1_ξ : ContDiffAt ℝ 1 g (a + c • d) := hc1 (a + c • d) hξ_mem
  have hLip_ξ : LocallyLipschitzAt (gradient g) (a + c • d) := hLip (a + c • d) hξ_mem
  let F_inner : H → ℝ := fun y ↦ ⟪d, gradient g y⟫_ℝ
  have hψ_eq : ψ = fun t ↦ F_inner (a + t • d) := by
    ext t; simp only [ψ, F_inner, real_inner_comm]
  have hF_lip : IsLocallyLipschitzAt F_inner (a + c • d) := by
    rw [← locallyLipschitzAt_iff_isLocallyLipschitzAt]
    exact ((innerSL ℝ d).lipschitzWith.locallyLipschitzAt (gradient g (a + c • d))).comp hLip_ξ
  have hζ_hull : ζ ∈ convexHull ℝ (limitingSubdiff (fun t ↦ (ψ t : EReal)) c) := by
    rw [← clarkeSubdiff_eq_convexHull_limitingSubdiff (hψ_lip c ⟨hc_ioo.1.le, hc_ioo.2.le⟩)]
    exact hζ_cl
  have hlim_sub : limitingSubdiff (fun t ↦ (ψ t : EReal)) c ⊆
      (fun w : H ↦ (InnerProductSpace.toDual ℝ ℝ) ⟪w, d⟫_ℝ) ''
        innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) (a + c • d) (gradient g (a + c • d)) d := by
    intro η hη
    have hη_in : (InnerProductSpace.toDual ℝ ℝ).symm η ∈
        innerLimitingSubdiff (fun t ↦ (F_inner (a + t • d) : EReal)) c := by
      change innerSL ℝ ((InnerProductSpace.toDual ℝ ℝ).symm η) ∈
        limitingSubdiff (fun t ↦ (F_inner (a + t • d) : EReal)) c
      rw [show innerSL ℝ ((InnerProductSpace.toDual ℝ ℝ).symm η) =
          (InnerProductSpace.toDual ℝ ℝ) ((InnerProductSpace.toDual ℝ ℝ).symm η) from rfl,
        LinearIsometryEquiv.apply_symm_apply]
      simpa only [hψ_eq] using hη
    have hchain := innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt
      (G := fun t : ℝ ↦ a + t • d) hF_lip (line_hasStrictFDerivAt a d c) hη_in
    rcases hchain with ⟨w, hw_lim, hw_eq⟩
    refine ⟨w, ?_, ?_⟩
    · rwa [innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner hc1_ξ hLip_ξ d]
    · have hadj : ContinuousLinearMap.adjoint ((1 : ℝ →L[ℝ] ℝ).smulRight d) w = ⟪w, d⟫_ℝ := by
        have h := ContinuousLinearMap.adjoint_inner_right
          ((1 : ℝ →L[ℝ] ℝ).smulRight d) (1 : ℝ) w
        simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          one_smul, RCLike.inner_apply, conj_trivial, mul_one, real_inner_comm] using h
      calc ((InnerProductSpace.toDual ℝ ℝ) ⟪w, d⟫_ℝ)
          = (InnerProductSpace.toDual ℝ ℝ)
              (ContinuousLinearMap.adjoint ((1 : ℝ →L[ℝ] ℝ).smulRight d) w) := by rw [hadj]
        _ = (InnerProductSpace.toDual ℝ ℝ) ((InnerProductSpace.toDual ℝ ℝ).symm η) := by rw [hw_eq]
        _ = η := LinearIsometryEquiv.apply_symm_apply _ η
  let S_inner : Set ℝ :=
    (fun w : H ↦ ⟪w, d⟫_ℝ) ''
      innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) (a + c • d) (gradient g (a + c • d)) d
  have hζ1_hull : ζ 1 ∈ convexHull ℝ S_inner := by
    let ev1 : (ℝ →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun L ↦ L 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hmem_ev : ζ 1 ∈ ev1 '' convexHull ℝ (limitingSubdiff (fun t ↦ (ψ t : EReal)) c) :=
      ⟨ζ, hζ_hull, rfl⟩
    rw [ev1.image_convexHull] at hmem_ev
    refine convexHull_mono (fun y hy ↦ ?_) hmem_ev
    rcases hy with ⟨η, hη, rfl⟩
    rcases hlim_sub hη with ⟨w, hw_mem, rfl⟩
    refine ⟨w, hw_mem, ?_⟩
    simp [ev1, InnerProductSpace.toDual_apply_apply]
  obtain ⟨z', hz'_mem, hz'_min⟩ :=
    exists_mem_innerSecondOrderSubdiff_isMinOn hc1_ξ hLip_ξ d d
  obtain ⟨z, hz_mem, hz_max⟩ :=
    exists_mem_innerSecondOrderSubdiff_isMaxOn hc1_ξ hLip_ξ d d
  have h_le : ⟪z', d⟫_ℝ ≤ ζ 1 := by
    have hhull : convexHull ℝ S_inner ⊆ Set.Ici ⟪z', d⟫_ℝ :=
      convexHull_min (by rintro _ ⟨w, hw, rfl⟩; exact hz'_min w hw) (convex_Ici _)
    exact hhull hζ1_hull
  have h_ge : ζ 1 ≤ ⟪z, d⟫_ℝ := by
    have hhull : convexHull ℝ S_inner ⊆ Set.Iic ⟪z, d⟫_ℝ :=
      convexHull_min (by rintro _ ⟨w, hw, rfl⟩; exact hz_max w hw) (convex_Iic _)
    exact hhull hζ1_hull
  have hrem' : g b - g a - ⟪gradient g a, d⟫_ℝ = (1 / 2 : ℝ) * ζ 1 := by
    have h1 : φ 1 = φ 0 + ψ 0 * (1 - 0) + (ζ 1 / 2) * (1 - 0) ^ 2 := hrem
    simp only [φ, ψ, one_smul, zero_smul, add_zero, sub_zero, mul_one, one_pow] at h1
    rw [show a + d = b by dsimp [d]; abel] at h1
    linarith
  refine ⟨a + c • d, hξ_open, z', hz'_mem, z, hz_mem, ?_, ?_⟩
  · rw [hrem']; exact mul_le_mul_of_nonneg_left h_le (by norm_num)
  · rw [hrem']; exact mul_le_mul_of_nonneg_left h_ge (by norm_num)

/-- **Feng–Li (2020) Second-Order Taylor Inequality Formula** (closed-segment form, without
requiring `a ≠ b`). -/
theorem exists_mem_segment_innerSecondOrderSubdiff_le_and_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → ℝ} {a b : H}
    (hc1 : ∀ x ∈ segment ℝ a b, ContDiffAt ℝ 1 g x)
    (hLip : ∀ x ∈ segment ℝ a b, LocallyLipschitzAt (gradient g) x) :
    ∃ ξ ∈ segment ℝ a b,
      ∃ z' ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) ξ (gradient g ξ) (b - a),
      ∃ z ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) ξ (gradient g ξ) (b - a),
        (1 / 2 : ℝ) * ⟪z', b - a⟫_ℝ ≤ g b - g a - ⟪gradient g a, b - a⟫_ℝ ∧
        g b - g a - ⟪gradient g a, b - a⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪z, b - a⟫_ℝ := by
  by_cases hab : a = b
  · subst hab
    have ha_mem : a ∈ segment ℝ a a := left_mem_segment ℝ a a
    obtain ⟨z, hz⟩ := nonempty_innerSecondOrderSubdiff_coe (hc1 a ha_mem) (hLip a ha_mem) 0
    have hz' : z ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) a (gradient g a) (a - a) := by
      simpa only [sub_self] using hz
    refine ⟨a, ha_mem, z, hz', z, hz', ?_⟩
    simp
  · obtain ⟨ξ, hξ, z', hz', z, hz, h1, h2⟩ :=
      exists_mem_openSegment_innerSecondOrderSubdiff_le_and_ge hc1 hLip
    exact ⟨ξ, openSegment_subset_segment ℝ a b hξ, z', hz', z, hz, h1, h2⟩

/-- **Infinite-dimensional $C^2$ Second-Order Taylor Formula** (open-segment form): if `H` is any
complete real inner product space and `g : H → ℝ` is `C²` at every point of `segment ℝ a b`, then
there exist `ξ ∈ openSegment ℝ a b` and `z', z ∈ ∂²g(ξ)(b - a)` such that
`⟪z', b - a⟫_ℝ / 2 ≤ g b - g a - ⟪gradient g a, b - a⟫_ℝ ≤ ⟪z, b - a⟫_ℝ / 2`. -/
theorem exists_mem_openSegment_innerSecondOrderSubdiff_le_and_ge_of_contDiff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → ℝ} {a b : H}
    (hc2 : ∀ x ∈ segment ℝ a b, ContDiffAt ℝ 2 g x) :
    ∃ ξ ∈ openSegment ℝ a b,
      ∃ z' ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) ξ (gradient g ξ) (b - a),
      ∃ z ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) ξ (gradient g ξ) (b - a),
        (1 / 2 : ℝ) * ⟪z', b - a⟫_ℝ ≤ g b - g a - ⟪gradient g a, b - a⟫_ℝ ∧
        g b - g a - ⟪gradient g a, b - a⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪z, b - a⟫_ℝ := by
  let d : H := b - a
  let φ : ℝ → ℝ := fun t ↦ g (a + t • d)
  let ψ : ℝ → ℝ := fun t ↦ ⟪gradient g (a + t • d), d⟫_ℝ
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦ by
    have hmem : a + t • d ∈ segment ℝ a b := mem_segment_unit_iff ht
    have hg_fderiv : HasFDerivAt g (innerSL ℝ (gradient g (a + t • d))) (a + t • d) :=
      hasFDerivAt_gradient_of_c1 ((hc2 (a + t • d) hmem).of_le one_le_two)
    have hc : HasDerivAt (fun s : ℝ ↦ g (a + s • d))
        ((innerSL ℝ (gradient g (a + t • d))) d) t :=
      HasFDerivAt.comp_hasDerivAt t hg_fderiv (line_hasDerivAt a d t)
    simpa only [φ, ψ, innerSL_apply_apply] using hc
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ ⟪fderiv ℝ (gradient g) (a + t • d) d, d⟫_ℝ t := fun t ht ↦ by
    have hmem : a + t • d ∈ segment ℝ a b := mem_segment_unit_iff ht
    have hgrad_c1 : ContDiffAt ℝ 1 (gradient g) (a + t • d) :=
      (InnerProductSpace.toDual ℝ H).symm.contDiff.contDiffAt.comp (a + t • d)
        ((hc2 (a + t • d) hmem).fderiv_right (m := 1) (by norm_num))
    have hgrad_line : HasDerivAt (fun s : ℝ ↦ gradient g (a + s • d))
        (fderiv ℝ (gradient g) (a + t • d) d) t := by
      have hfd := (hgrad_c1.differentiableAt one_ne_zero).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt t hfd (line_hasDerivAt a d t)
    have hcomp : HasDerivAt (fun s : ℝ ↦ ⟪d, gradient g (a + s • d)⟫_ℝ)
        ((innerSL ℝ d) (fderiv ℝ (gradient g) (a + t • d) d)) t :=
      HasFDerivAt.comp_hasDerivAt t (innerSL ℝ d).hasFDerivAt hgrad_line
    simpa only [ψ, real_inner_comm, innerSL_apply_apply] using hcomp
  let R : ℝ := φ 1 - φ 0 - ψ 0
  let h : ℝ → ℝ := fun t ↦ φ 1 - φ t - ψ t * (1 - t) - R * (1 - t) ^ 2
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h ((1 - t) * (2 * R - ⟪fderiv ℝ (gradient g) (a + t • d) d, d⟫_ℝ)) t := by
    intro t ht
    have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hprod := (hψ_deriv t ht).mul h1t
    have hsq : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ (2 - 1) * (-1)) t :=
      h1t.pow 2
    have hh := (((hφ_deriv t ht).const_sub (φ 1)).sub hprod).sub (hsq.const_mul R)
    exact hh.congr_deriv (by ring)
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
  have hh0 : h 0 = 0 := by dsimp [h, R]; ring
  have hh1 : h 1 = 0 := by dsimp [h]; ring
  obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope h
    (fun t ↦ (1 - t) * (2 * R - ⟪fderiv ℝ (gradient g) (a + t • d) d, d⟫_ℝ))
    zero_lt_one hh_cont (fun t ht ↦ hh_deriv t ⟨ht.1.le, ht.2.le⟩)
  rw [hh1, hh0, sub_self, zero_div] at hc_eq
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc_ioo.2.ne'
  have h2R : 2 * R - ⟪fderiv ℝ (gradient g) (a + c • d) d, d⟫_ℝ = 0 :=
    (mul_eq_zero.mp hc_eq).resolve_left h1c
  have hR_val : R = g b - g a - ⟪gradient g a, d⟫_ℝ := by
    dsimp [R, φ, ψ]
    rw [one_smul, zero_smul, add_zero, show a + d = b by dsimp [d]; abel]
  have hR_eq : g b - g a - ⟪gradient g a, d⟫_ℝ =
      (1 / 2 : ℝ) * ⟪fderiv ℝ (gradient g) (a + c • d) d, d⟫_ℝ := by
    linarith [h2R, hR_val]
  have hξ_mem : a + c • d ∈ segment ℝ a b :=
    mem_segment_unit_iff ⟨hc_ioo.1.le, hc_ioo.2.le⟩
  have hξ_open : a + c • d ∈ openSegment ℝ a b := mem_openSegment_unit_iff hc_ioo
  have hz_mem : fderiv ℝ (gradient g) (a + c • d) d ∈
      innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) (a + c • d) (gradient g (a + c • d)) d := by
    rw [innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt (hc2 _ hξ_mem) d]
    exact Set.mem_singleton _
  exact ⟨a + c • d, hξ_open, _, hz_mem, _, hz_mem, le_of_eq hR_eq.symm, le_of_eq hR_eq⟩

/-- **Infinite-dimensional $C^2$ Second-Order Taylor Formula** (closed-segment form, without
requiring `a ≠ b`). -/
theorem exists_mem_segment_innerSecondOrderSubdiff_le_and_ge_of_contDiff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → ℝ} {a b : H}
    (hc2 : ∀ x ∈ segment ℝ a b, ContDiffAt ℝ 2 g x) :
    ∃ ξ ∈ segment ℝ a b,
      ∃ z' ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) ξ (gradient g ξ) (b - a),
      ∃ z ∈ innerSecondOrderSubdiff (fun y ↦ (g y : EReal)) ξ (gradient g ξ) (b - a),
        (1 / 2 : ℝ) * ⟪z', b - a⟫_ℝ ≤ g b - g a - ⟪gradient g a, b - a⟫_ℝ ∧
        g b - g a - ⟪gradient g a, b - a⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪z, b - a⟫_ℝ := by
  obtain ⟨ξ, hξ, z', hz', z, hz, h1, h2⟩ :=
    exists_mem_openSegment_innerSecondOrderSubdiff_le_and_ge_of_contDiff hc2
  exact ⟨ξ, openSegment_subset_segment ℝ a b hξ, z', hz', z, hz, h1, h2⟩

end FengLiTaylor

section Witnesses

/-- Canonical non-$C^2$ $C^{1,1}$ concave-gradient spline `t ↦ -(1 / 2) * t * |t|` on `ℝ`, whose
derivative `t ↦ -|t|` has Fréchet subdifferential `∅` at `0` and limiting second-order
subdifferential `∂²g(0)(1) = {-1, 1}` (non-convex, strictly smaller than the Clarke second-order
subdifferential `[-1, 1]`). -/
@[expose] noncomputable def c11NegHalfAbsSq (t : ℝ) : ℝ := -(1 / 2 : ℝ) * t * |t|

lemma c11NegHalfAbsSq_def (t : ℝ) : c11NegHalfAbsSq t = -(1 / 2 : ℝ) * t * |t| := rfl

@[simp, grind =]
lemma c11NegHalfAbsSq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    c11NegHalfAbsSq t = -(1 / 2 : ℝ) * t ^ 2 := by
  simp [c11NegHalfAbsSq, abs_of_nonneg ht, sq]; ring

@[simp, grind =]
lemma c11NegHalfAbsSq_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    c11NegHalfAbsSq t = (1 / 2 : ℝ) * t ^ 2 := by
  simp [c11NegHalfAbsSq, abs_of_nonpos ht, sq]; ring

private lemma hasDerivAt_c11NegHalfAbsSq (t : ℝ) : HasDerivAt c11NegHalfAbsSq (-|t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : c11NegHalfAbsSq =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * s ^ 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ c11NegHalfAbsSq_of_nonpos hs.le
    have h : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
    simpa [abs_of_neg ht] using h.congr_of_eventuallyEq hev
  · rw [abs_zero, neg_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun s : ℝ ↦ s⁻¹ • (c11NegHalfAbsSq (0 + s) - c11NegHalfAbsSq 0)) =
        fun s ↦ -(1 / 2 : ℝ) * |s| := by
      ext s
      rcases eq_or_ne s 0 with rfl | hs
      · simp [c11NegHalfAbsSq]
      · simp only [c11NegHalfAbsSq, zero_add, smul_eq_mul]
        field_simp [hs]
        ring
    rw [hev]
    have h : Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * |x|) (𝓝 (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ) * |0|)) :=
      (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul (-(1 / 2 : ℝ))
    simpa only [abs_zero, mul_zero] using h.mono_left nhdsWithin_le_nhds
  · have hev : c11NegHalfAbsSq =ᶠ[𝓝 t] fun s ↦ -(1 / 2 : ℝ) * s ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ c11NegHalfAbsSq_of_nonneg hs.le
    have h : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s ^ 2) (-t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)))
    simpa [abs_of_pos ht] using h.congr_of_eventuallyEq hev

private lemma hasGradientAt_of_hasDerivAt_real {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) :
    HasGradientAt f d t :=
  hasGradientAt_iff_hasFDerivAt.2 <| h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by
    simp [InnerProductSpace.toDual_apply_apply, mul_comm])

private lemma gradient_c11NegHalfAbsSq_eq (t : ℝ) : gradient c11NegHalfAbsSq t = -|t| :=
  (hasGradientAt_of_hasDerivAt_real (hasDerivAt_c11NegHalfAbsSq t)).gradient

private lemma innerLimitingSubdiff_neg_abs_zero :
    innerLimitingSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 = {-1, 1} := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    rw [mem_innerLimitingSubdiff_iff_exists_seq] at hv
    rcases hv with ⟨_, _, u, d, hfre, _, _, hd⟩
    have hcase (n : ℕ) : d n = -1 ∨ d n = 1 := by
      rcases lt_trichotomy (u n) 0 with hun | hu0 | hun
      · have hev : (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) =ᶠ[𝓝 (u n)] fun z ↦ ((z : ℝ) : EReal) :=
          Filter.eventually_of_mem (Iio_mem_nhds hun) fun z hz ↦ by simp [abs_of_neg hz]
        have hst : HasStrictFDerivAt (fun z : ℝ ↦ z) (innerSL ℝ (1 : ℝ)) (u n) := by
          have h1 : HasStrictFDerivAt (fun z : ℝ ↦ z) (ContinuousLinearMap.id ℝ ℝ) (u n) :=
            hasStrictFDerivAt_id (𝕜 := ℝ) (E := ℝ) (u n)
          have hid : ContinuousLinearMap.id ℝ ℝ = innerSL ℝ (1 : ℝ) := by
            ext; simp [innerSL_apply_apply]
          exact hid ▸ h1
        have hcol := innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst
        have hmem : d n ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) (u n) :=
          innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ (hfre n)
        rw [innerLimitingSubdiff_congr_nhds hev, hcol, Set.mem_singleton_iff] at hmem
        exact Or.inr hmem
      · have hfre0 : innerSL ℝ (d n) ∈ frechetSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 := by
          simpa [hu0, mem_innerFrechetSubdiff_iff] using hfre n
        exfalso
        rw [frechetSubdiff_neg_abs_zero] at hfre0
        exact hfre0
      · have hev : (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) =ᶠ[𝓝 (u n)] fun z ↦ ((-z : ℝ) : EReal) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hun) fun z hz ↦ by simp [abs_of_pos hz]
        have hst : HasStrictFDerivAt (fun z : ℝ ↦ -z) (innerSL ℝ (-1 : ℝ)) (u n) := by
          have h1 : HasStrictFDerivAt (fun z : ℝ ↦ -z) (-(ContinuousLinearMap.id ℝ ℝ)) (u n) :=
            (hasStrictFDerivAt_id (𝕜 := ℝ) (E := ℝ) (u n)).neg
          have hneg : -(ContinuousLinearMap.id ℝ ℝ) = innerSL ℝ (-1 : ℝ) := by
            ext; simp [innerSL_apply_apply]
          exact hneg ▸ h1
        have hcol := innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst
        have hmem : d n ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) (u n) :=
          innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ (hfre n)
        rw [innerLimitingSubdiff_congr_nhds hev, hcol, Set.mem_singleton_iff] at hmem
        exact Or.inl hmem
    by_cases hm1 : ∃ᶠ n in atTop, d n = -1
    · left
      obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hm1
      exact tendsto_nhds_unique (hd.comp hφ_mono.tendsto_atTop)
        (tendsto_const_nhds.congr fun n ↦ (hφ n).symm)
    · rw [not_frequently] at hm1
      have h1 : ∀ᶠ n in atTop, d n = 1 :=
        hm1.mono fun n hn ↦ (hcase n).resolve_left hn
      right
      exact tendsto_nhds_unique hd (tendsto_const_nhds.congr' (h1.mono fun _ h ↦ h.symm))
  · rintro (rfl | rfl)
    · rw [mem_innerLimitingSubdiff_iff_exists_seq]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ -1,
        fun n ↦ ?_, tendsto_one_div_add_atTop_nhds_zero_nat, ?_, tendsto_const_nhds⟩
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hev : (fun z : ℝ ↦ -|z|) =ᶠ[𝓝 (1 / ((n : ℝ) + 1))] fun z ↦ -z :=
          Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun z hz ↦ by simp [abs_of_pos hz]
        rw [innerFrechetSubdiff_coe_congr_nhds hev, mem_innerFrechetSubdiff_iff,
          mem_frechetSubdiff_coe_iff]
        intro ε hε
        filter_upwards with y
        simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
        nlinarith [norm_nonneg (y - 1 / ((n : ℝ) + 1)), hε]
      · have hlim : Tendsto (fun n : ℕ ↦ -|1 / ((n : ℝ) + 1)|) atTop (𝓝 (-|0|)) :=
          ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).neg
        simpa only [EReal.toReal_coe] using hlim
    · rw [mem_innerLimitingSubdiff_iff_exists_seq]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n ↦ -(1 / ((n : ℝ) + 1)), fun _ ↦ 1,
        fun n ↦ ?_, ?_, ?_, tendsto_const_nhds⟩
      · have hneg : -(1 / ((n : ℝ) + 1)) < (0 : ℝ) :=
          neg_lt_zero.mpr (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
        have hev : (fun z : ℝ ↦ -|z|) =ᶠ[𝓝 (-(1 / ((n : ℝ) + 1)))] fun z ↦ z :=
          Filter.eventually_of_mem (Iio_mem_nhds hneg) fun z hz ↦ by simp [abs_of_neg hz]
        rw [innerFrechetSubdiff_coe_congr_nhds hev, mem_innerFrechetSubdiff_iff,
          mem_frechetSubdiff_coe_iff]
        intro ε hε
        filter_upwards with y
        simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
        nlinarith [norm_nonneg (y - -(1 / ((n : ℝ) + 1))), hε]
      · simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      · have hlim : Tendsto (fun n : ℕ ↦ -|-(1 / ((n : ℝ) + 1))|) atTop (𝓝 (-|0|)) := by
          have h0 : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
            simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
          exact ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.comp h0).neg
        simpa only [EReal.toReal_coe] using hlim

/-- For `c11NegHalfAbsSq` at `x = 0`, `g` is `C¹` with globally `1`-Lipschitz gradient `t ↦ -|t|`,
and `∂²g(0)(1) = {-1, 1}` (non-convex, strictly smaller than the Clarke hull `[-1, 1]`). -/
theorem innerSecondOrderSubdiff_c11NegHalfAbsSq_zero :
    ContDiff ℝ 1 c11NegHalfAbsSq ∧
    LipschitzWith 1 (gradient c11NegHalfAbsSq) ∧
    innerSecondOrderSubdiff (fun z : ℝ ↦ (c11NegHalfAbsSq z : EReal)) 0
      (gradient c11NegHalfAbsSq 0) 1 = {-1, 1} := by
  have hc1 : ContDiff ℝ 1 c11NegHalfAbsSq := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun t ↦ (hasDerivAt_c11NegHalfAbsSq t).differentiableAt, ?_⟩
    have hfd : fderiv ℝ c11NegHalfAbsSq = fun t ↦ innerSL ℝ (-|t|) :=
      funext fun t ↦ (hasDerivAt_c11NegHalfAbsSq t).hasFDerivAt.fderiv
    rw [hfd]
    exact (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous.comp continuous_abs.neg
  have hlip : LipschitzWith 1 (gradient c11NegHalfAbsSq) := by
    rw [show gradient c11NegHalfAbsSq = fun t ↦ -|t| from funext gradient_c11NegHalfAbsSq_eq]
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Real.dist_eq, neg_sub_neg, NNReal.coe_one, one_mul, abs_sub_comm |x| |y|] using
        abs_abs_sub_abs_le_abs_sub x y
  refine ⟨hc1, hlip, ?_⟩
  rw [innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner hc1.contDiffAt
    (hlip.locallyLipschitz.locallyLipschitzAt 0) 1]
  have hfun : (fun z : ℝ ↦ (⟪(1 : ℝ), gradient c11NegHalfAbsSq z⟫_ℝ : EReal)) =
      fun z : ℝ ↦ ((-|z| : ℝ) : EReal) := by
    ext z
    simp [gradient_c11NegHalfAbsSq_eq, RCLike.inner_apply]
  rw [hfun]
  exact innerLimitingSubdiff_neg_abs_zero

/-- Concrete non-$C^2$ Feng–Li Taylor witness on `c11NegHalfAbsSq` over `[-1, 1]`. -/
theorem c11NegHalfAbsSq_secondOrderTaylor_witness :
    (∃ ξ ∈ openSegment ℝ (-1 : ℝ) 1,
      ∃ z' ∈ innerSecondOrderSubdiff (fun y ↦ (c11NegHalfAbsSq y : EReal)) ξ
        (gradient c11NegHalfAbsSq ξ) (1 - (-1)),
      ∃ z ∈ innerSecondOrderSubdiff (fun y ↦ (c11NegHalfAbsSq y : EReal)) ξ
        (gradient c11NegHalfAbsSq ξ) (1 - (-1)),
        (1 / 2 : ℝ) * ⟪z', 1 - (-1 : ℝ)⟫_ℝ ≤
          c11NegHalfAbsSq 1 - c11NegHalfAbsSq (-1) - ⟪gradient c11NegHalfAbsSq (-1), 1 - (-1)⟫_ℝ ∧
        c11NegHalfAbsSq 1 - c11NegHalfAbsSq (-1) - ⟪gradient c11NegHalfAbsSq (-1), 1 - (-1)⟫_ℝ ≤
          (1 / 2 : ℝ) * ⟪z, 1 - (-1 : ℝ)⟫_ℝ) ∧
    (c11NegHalfAbsSq 1 - c11NegHalfAbsSq (-1) -
      ⟪gradient c11NegHalfAbsSq (-1), 1 - (-1)⟫_ℝ = 1) := by
  have ⟨hc1, hlip, _⟩ := innerSecondOrderSubdiff_c11NegHalfAbsSq_zero
  refine ⟨exists_mem_openSegment_innerSecondOrderSubdiff_le_and_ge
    (fun _ _ ↦ hc1.contDiffAt) (fun x _ ↦ hlip.locallyLipschitz.locallyLipschitzAt x), ?_⟩
  simp [c11NegHalfAbsSq, gradient_c11NegHalfAbsSq_eq, RCLike.inner_apply]
  norm_num

/-- Sharpness witness showing that $C^1$ regularity alone (without locally Lipschitz gradient)
does not guarantee `LocallyLipschitzAt (gradient g) x`: `g(t) = (2/3) * t * Real.sqrt |t|` is
globally `C¹` with derivative `t ↦ Real.sqrt |t|`, yet `gradient g` is not locally Lipschitz at
`0`. -/
theorem exists_nontrivial_c1_not_locallyLipschitz_gradient :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ ¬ LocallyLipschitzAt (gradient g) 0 := by
  let g : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * t * Real.sqrt |t|
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.sqrt |t|) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hpos : 0 < -t := neg_pos.2 ht
      have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (-s)) (-(1 / (2 * Real.sqrt (-t)))) t := by
        have h1 := ((hasDerivAt_id' t).neg).sqrt hpos.ne'
        simpa [one_div, neg_div] using h1
      have hmul := ((hasDerivAt_id' t).const_mul (2 / 3 : ℝ)).mul hsq
      have hev : g =ᶠ[𝓝 t] fun s ↦ ((2 / 3 : ℝ) * s) * Real.sqrt (-s) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by simp [g, abs_of_neg hs]
      have hval : (2 / 3 : ℝ) * Real.sqrt (-t) +
          (2 / 3 : ℝ) * t * -(1 / (2 * Real.sqrt (-t))) = Real.sqrt |t| := by
        rw [abs_of_neg ht]
        have hs0 : Real.sqrt (-t) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
        field_simp [hs0]
        rw [Real.sq_sqrt hpos.le]
        ring
      exact (hmul.congr_of_eventuallyEq hev).congr_deriv (by simpa using hval)
    · rw [abs_zero, Real.sqrt_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hev : (fun s : ℝ ↦ s⁻¹ • (g (0 + s) - g 0)) =
          fun s ↦ (2 / 3 : ℝ) * Real.sqrt |s| := by
        ext s
        rcases eq_or_ne s 0 with rfl | hs
        · simp [g]
        · simp only [g, zero_add, mul_zero, zero_mul, sub_zero, smul_eq_mul]
          field_simp [hs]
      rw [hev]
      have h : Tendsto (fun x : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |x|) (𝓝 (0 : ℝ))
          (𝓝 ((2 / 3 : ℝ) * Real.sqrt |0|)) :=
        (continuous_abs.sqrt.continuousAt (x := (0 : ℝ))).tendsto.const_mul (2 / 3 : ℝ)
      simpa only [abs_zero, Real.sqrt_zero, mul_zero] using h.mono_left nhdsWithin_le_nhds
    · have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt s) (1 / (2 * Real.sqrt t)) t := by
        simpa [one_div] using (hasDerivAt_id' t).sqrt ht.ne'
      have hmul := ((hasDerivAt_id' t).const_mul (2 / 3 : ℝ)).mul hsq
      have hev : g =ᶠ[𝓝 t] fun s ↦ ((2 / 3 : ℝ) * s) * Real.sqrt s :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by simp [g, abs_of_pos hs]
      have hval : (2 / 3 : ℝ) * Real.sqrt t +
          (2 / 3 : ℝ) * t * (1 / (2 * Real.sqrt t)) = Real.sqrt |t| := by
        rw [abs_of_pos ht]
        have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
        field_simp [hs0]
        rw [Real.sq_sqrt ht.le]
        ring
      exact (hmul.congr_of_eventuallyEq hev).congr_deriv (by simpa using hval)
  refine ⟨g, ?_, ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun t ↦ (hg_deriv t).differentiableAt, ?_⟩
    have hfd : fderiv ℝ g = fun t ↦ innerSL ℝ (Real.sqrt |t|) :=
      funext fun t ↦ (hg_deriv t).hasFDerivAt.fderiv
    rw [hfd]
    exact (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous.comp continuous_abs.sqrt
  · have hgrad : gradient g = fun t ↦ Real.sqrt |t| :=
      funext fun t ↦ (hasGradientAt_of_hasDerivAt_real (hg_deriv t)).gradient
    rw [hgrad]
    intro hloc
    rw [locallyLipschitzAt_iff_isLocallyLipschitzAt] at hloc
    rcases hloc with ⟨K, hK0, U, hU, hlip⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    let t : ℝ := min (r / 2) (1 / (4 * (K + 1) ^ 2))
    have ht_pos : 0 < t := lt_min (half_pos hr) (by positivity)
    have ht_U : t ∈ U := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr))
    have h0_U : (0 : ℝ) ∈ U := hball (Metric.mem_ball_self hr)
    have hbd := hlip t ht_U 0 h0_U
    simp only [abs_zero, Real.sqrt_zero, sub_zero, Real.norm_eq_abs, abs_of_pos ht_pos] at hbd
    have hsqrt_bd : Real.sqrt t ≤ K * t := by
      rwa [abs_of_nonneg (Real.sqrt_nonneg t)] at hbd
    have hinv : t ≤ 1 / (4 * (K + 1) ^ 2) := min_le_right _ _
    have hsq : Real.sqrt t * (K + 1) ≤ 1 / 2 := by
      have h1 : t * (K + 1) ^ 2 ≤ 1 / 4 := by
        calc t * (K + 1) ^ 2 ≤ (1 / (4 * (K + 1) ^ 2)) * (K + 1) ^ 2 :=
              mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
          _ = 1 / 4 := by field_simp [show K + 1 ≠ 0 by positivity]
      have h2 : (Real.sqrt t * (K + 1)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht_pos.le]
        linarith
      nlinarith [Real.sqrt_nonneg t]
    have hkt : K * t < Real.sqrt t := by
      calc K * t < (K + 1) * Real.sqrt t * Real.sqrt t := by
            rw [mul_assoc, Real.mul_self_sqrt ht_pos.le]
            nlinarith [ht_pos]
        _ ≤ (1 / 2 : ℝ) * Real.sqrt t := by nlinarith [Real.sqrt_nonneg t]
        _ < Real.sqrt t := by linarith [Real.sqrt_pos.2 ht_pos]
    linarith

end Witnesses

end VariationalAnalysis

