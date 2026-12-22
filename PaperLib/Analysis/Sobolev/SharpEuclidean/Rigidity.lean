/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Transport
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Alexandrov Trace Integration by Parts and Homothetic Hessian Rigidity

This module lifts one-dimensional monotone integration by parts
(`TauCeti.monotoneOn_ibp_open_convex`) along orthogonal line coordinates to establish:

1. **Directional and trace integration by parts against convex gradients**
   (`TauCeti.alexandrov_directional_ibp`, `TauCeti.alexandrov_trace_ibp`): for an extended-real
   convex potential `φ` on `EuclideanSpace ℝ (Fin n)` with interior effective domain `D` and
   Alexandrov Hessian `H`, any nonnegative Sobolev-type weight `v ∈ L^q(ℝ^n)` (`q ≥ 1`) vanishing
   outside `D` with `Dv ∈ L¹(ℝ^n)` satisfies `∫_D v · tr(H) ≤ -∫_D ⟪Dv, ∇F⟫`, with equality forcing
   the directional weak derivatives `∂_e ⟪∇F, e⟫ = ⟪H e, e⟫` on `D` whenever the continuous line
   slices of `v` are strictly positive on `D`.
2. **Full-space convex domain lemma** (`TauCeti.eq_univ_of_convex_isOpen_volume_compl_eq_zero`):
   a nonempty open convex subset of a finite-dimensional normed space whose complement has zero
   Lebesgue measure must be `univ`.
3. **Homothetic Alexandrov Hessian rigidity**
   (`TauCeti.exists_affine_ae_eq_gradient_of_hessian_eq_smul_id`): in dimension `n ≥ 2`, if
   `∂_e ⟪∇F, e⟫ = lam` weakly on a nonempty open convex domain `D` for every unit vector `e`, then
   `lam` is almost everywhere constant on `D` and `∇F(x) = λ₀ • x + b` almost everywhere on `D`.

## Main declarations

* `TauCeti.hasDerivAt_rightDeriv_of_isLittleO_quad`: second-order Taylor expansion of a 1D convex
  function implies differentiability of its right derivative.
* `TauCeti.exists_ae_line_continuous_weakDeriv`: continuous 1D representatives on almost every
  parallel line for `L^q` weights with `L¹` weak gradients.
* `TauCeti.alexandrov_directional_ibp`: directional integration by parts against `⟪∇F, e⟫` and
  characterization of equality via `HasWeakLineDerivOn`.
* `TauCeti.alexandrov_trace_ibp`: `ℝ^n` trace integration by parts
  `∫_D v · tr(H) ≤ -∫_D ⟪Dv, ∇F⟫` with orthonormal-basis equality characterization.
* `TauCeti.eq_univ_of_convex_isOpen_volume_compl_eq_zero`: open convex set of full measure is
  `univ`.
* `TauCeti.exists_affine_ae_eq_gradient_of_hessian_eq_smul_id`: rigidity of convex potentials
  whose weak directional second derivatives are isotropic.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace LineDeriv MeasureTheory Metric Module Set
  TopologicalSpace Topology
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. Second-order convex Taylor expansion and derivative of the right derivative -/

section ConvexRightDeriv

/-- If `f : ℝ → ℝ` is convex on an open set `I`, `t ∈ I`, and `f` admits the second-order Taylor
expansion `f s = f t + a * (s - t) + b * (s - t) ^ 2 / 2 + o((s - t) ^ 2)` as `s → t`, then the
right derivative `r ↦ derivWithin f (Ioi r) r` has classical derivative `b` at `t`. -/
theorem hasDerivAt_rightDeriv_of_isLittleO_quad {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {t a b : ℝ} (ht : t ∈ I)
    (hexp : (fun s ↦ f s - f t - a * (s - t) - b * (s - t) ^ 2 / 2) =o[𝓝 t]
      fun s ↦ (s - t) ^ 2) :
    HasDerivAt (fun r ↦ derivWithin f (Ioi r) r) b t := by
  set h : ℝ → ℝ := fun r ↦ derivWithin f (Ioi r) r
  have hhd : HasDerivAt f a t := by
    have h1 : (fun s ↦ (s - t) ^ 2) =o[𝓝 t] fun s ↦ s - t :=
      IsLittleO.of_bound fun ε hε ↦ Filter.mem_of_superset (Metric.ball_mem_nhds t hε) fun s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        simp only [Real.norm_eq_abs, sq, abs_mul]
        exact mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
    have h2 : (fun s ↦ b * (s - t) ^ 2 / 2) =o[𝓝 t] fun s ↦ s - t :=
      (IsBigO.of_bound (|b| / 2) (.of_forall fun s ↦ by
        simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_two, abs_pow]; linarith)).trans_isLittleO
        h1
    rw [hasDerivAt_iff_isLittleO]
    exact ((hexp.trans h1).add h2).congr_left fun s ↦ by ring
  have hht : h t = a := hhd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)
  rw [hasDerivAt_iff_isLittleO]
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  set δ : ℝ := min (1 / 2) (ε / (2 * (|b| + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_b : |b| * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * (|b| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hle; nlinarith [abs_nonneg b]
  set η : ℝ := ε * δ / 8
  have hη_pos : 0 < η := by positivity
  obtain ⟨r₀, hr₀_pos, hballI⟩ := Metric.isOpen_iff.mp hI t ht
  obtain ⟨r₁, hr₁_pos, hballO⟩ := Metric.eventually_nhds_iff.mp (hexp.bound hη_pos)
  set r : ℝ := min (r₀ / 2) (r₁ / 2)
  have hr_pos : 0 < r := by positivity
  filter_upwards [Metric.ball_mem_nhds t hr_pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  simp only [Real.norm_eq_abs]
  rcases eq_or_ne s t with rfl | hst
  · simp
  set u := s - t
  have hu_pos : 0 < |u| := abs_pos.mpr (sub_ne_zero.mpr hst)
  set v := δ * |u|
  have hv_pos : 0 < v := mul_pos hδ_pos hu_pos
  have hmemI : ∀ w : ℝ, |w| ≤ 2 * |u| → t + w ∈ I := fun w hw ↦ hballI (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    linarith [hs.trans_le (min_le_left _ _)])
  set R : ℝ → ℝ := fun w ↦ f (t + w) - f t - a * w - b * w ^ 2 / 2
  have hrem : ∀ w : ℝ, |w| ≤ 2 * |u| → |R w| ≤ η * w ^ 2 := fun w hw ↦ by
    have hdist : dist (t + w) t < r₁ := by
      rw [Real.dist_eq, add_sub_cancel_left]; linarith [hs.trans_le (min_le_right _ _)]
    simpa only [R, Real.norm_eq_abs, add_sub_cancel_left, abs_pow, sq_abs] using hballO hdist
  have hv_le : v ≤ |u| / 2 := by
    have := mul_le_mul_of_nonneg_right hδ_half hu_pos.le; linarith
  have hplus_abs : |u + v| ≤ 3 / 2 * |u| := by linarith [abs_add_le u v, abs_of_pos hv_pos]
  have hminus_abs : |u - v| ≤ 3 / 2 * |u| := by linarith [abs_sub u v, abs_of_pos hv_pos]
  have hsq_bound : ∀ w : ℝ, |w| ≤ 3 / 2 * |u| → w ^ 2 ≤ 3 * u ^ 2 := fun w hw ↦ by
    have h1 : w ^ 2 ≤ (3 / 2 * |u|) ^ 2 := by
      rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) hw 2
    have h2 : (3 / 2 * |u|) ^ 2 = 9 / 4 * u ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith [sq_nonneg u]
  have hRu : |R u| ≤ η * u ^ 2 := hrem u (by linarith)
  have hRplus : |R (u + v)| ≤ 3 * η * u ^ 2 := by
    linarith [hrem (u + v) (by linarith),
      mul_le_mul_of_nonneg_left (hsq_bound _ hplus_abs) hη_pos.le]
  have hRminus : |R (u - v)| ≤ 3 * η * u ^ 2 := by
    linarith [hrem (u - v) (by linarith),
      mul_le_mul_of_nonneg_left (hsq_bound _ hminus_abs) hη_pos.le]
  have hs_eq : t + u = s := add_sub_cancel t s
  have hs_int : s ∈ interior I := by rw [hI.interior_eq, ← hs_eq]; exact hmemI u (by linarith)
  have hplus_I : s + v ∈ I := by rw [← hs_eq, add_assoc]; exact hmemI (u + v) (by linarith)
  have hminus_I : s - v ∈ I := by rw [← hs_eq, add_sub_assoc]; exact hmemI (u - v) (by linarith)
  have h_up : h s ≤ (f (s + v) - f s) / v := by
    have hsl := hf.rightDeriv_le_slope_of_mem_interior hs_int hplus_I (by linarith)
    rw [slope_def_field, add_sub_cancel_left] at hsl; exact hsl
  have h_low : (f s - f (s - v)) / v ≤ h s := by
    have hsl := hf.slope_le_leftDeriv_of_mem_interior hminus_I hs_int (by linarith)
    rw [slope_def_field, sub_sub_cancel] at hsl
    exact hsl.trans (hf.leftDeriv_le_rightDeriv_of_mem_interior hs_int)
  have h4η : 4 * η * u ^ 2 = (ε / 2 * |u|) * v := by
    have hsq : u ^ 2 = |u| * |u| := by rw [← sq, sq_abs]
    simp only [η, v, hsq]; ring
  have hbv : |b * v / 2| ≤ ε / 2 * |u| := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos hv_pos]
    have h1 : |b| * v ≤ ε / 2 * |u| := by
      simpa only [v, mul_assoc] using mul_le_mul_of_nonneg_right hδ_b hu_pos.le
    linarith [mul_nonneg hε.le hu_pos.le]
  have hbv_mul : v * (b * v / 2) ≤ v * (ε / 2 * |u|) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbv) hv_pos.le
  have hup_bd : (f (s + v) - f s) / v ≤ a + b * u + ε * |u| := by
    rw [div_le_iff₀ hv_pos]
    have hid : f (s + v) - f s = R (u + v) - R u + v * (a + b * u + b * v / 2) := by
      simp only [R, ← add_assoc, hs_eq]; ring
    linarith [(abs_le.mp hRplus).2, (abs_le.mp hRu).1, h4η, hbv_mul]
  have hlow_bd : a + b * u - ε * |u| ≤ (f s - f (s - v)) / v := by
    rw [le_div_iff₀ hv_pos]
    have hid : f s - f (s - v) = R u - R (u - v) + v * (a + b * u - b * v / 2) := by
      simp only [R, ← add_sub_assoc, hs_eq]; ring
    linarith [(abs_le.mp hRu).1, (abs_le.mp hRminus).2, h4η, hbv_mul]
  rw [hht, smul_eq_mul, abs_le]; constructor <;> linarith

/-- A continuous function on `ℝ` with `|w|^q` integrable (`q > 0`) and integrable weak derivative
vanishes at `±∞`. -/
theorem tendsto_zero_atTop_and_atBot_of_hasWeakLineDerivOn {w w' : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hw_cont : Continuous w) (hw_int : Integrable (fun t ↦ |w t| ^ q)) (hw'_int : Integrable w')
    (hw_weak : HasWeakLineDerivOn volume ⊤ w w' 1) :
    Tendsto w atTop (𝓝 0) ∧ Tendsto w atBot (𝓝 0) := by
  obtain ⟨c, hc_ae⟩ := hw_weak.exists_ae_eq_add_intervalIntegral_top 0
  have hprim_cont : Continuous (fun t ↦ c + ∫ s in (0 : ℝ)..t, w' s) :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hw'_int.intervalIntegrable) 0)
  have hw_eq : ∀ t, w t = c + ∫ s in (0 : ℝ)..t, w' s :=
    congr_fun (Measure.eq_of_ae_eq hc_ae hw_cont hprim_cont)
  have hlim_top : Tendsto w atTop (𝓝 (c + ∫ s in Ioi (0 : ℝ), w' s)) :=
    (tendsto_const_nhds.add
      (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hw'_int.integrableOn tendsto_id)).congr
      fun t ↦ (hw_eq t).symm
  have hlim_bot : Tendsto w atBot (𝓝 (c - ∫ s in Iic (0 : ℝ), w' s)) :=
    (tendsto_const_nhds.sub
      (intervalIntegral_tendsto_integral_Iic (0 : ℝ) hw'_int.integrableOn tendsto_id)).congr
      fun t ↦ by simp only [id_eq]; rw [intervalIntegral.integral_symm, sub_neg_eq_add, ← hw_eq t]
  have hzero_tail {l : Filter ℝ} {S : ℝ → Set ℝ}
      (hl : ∀ {P : ℝ → Prop}, (∀ᶠ t in l, P t) → ∃ T, ∀ t ∈ S T, P t)
      (hSm : ∀ T, MeasurableSet (S T)) (hSvol : ∀ T, volume (S T) = ∞)
      {L : ℝ} (hL : Tendsto w l (𝓝 L)) : L = 0 := by
    by_contra hne
    have hLpos : 0 < |L| := abs_pos.mpr hne
    have hnorm : Tendsto (fun t ↦ |w t|) l (𝓝 |L|) := by simpa only [Real.norm_eq_abs] using hL.norm
    obtain ⟨T, hT⟩ := hl (hnorm.eventually (le_mem_nhds (half_lt_self hLpos)))
    have hcpos : 0 < (|L| / 2) ^ q := Real.rpow_pos_of_pos (half_pos hLpos) q
    have hlt : ∫⁻ _t in S T, ENNReal.ofReal ((|L| / 2) ^ q) ≤ ∫⁻ t in S T, ‖|w t| ^ q‖ₑ := by
      refine setLIntegral_mono' (hSm T) fun t ht ↦ ?_
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (hT t ht) hq.le)
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      hSvol T, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne'] at hlt
    exact absurd (hlt.trans_lt (hw_int.integrableOn (s := S T)).2) (by simp)
  have ht0 := hzero_tail (S := Ici) (fun h ↦ eventually_atTop.mp h) (fun _ ↦ measurableSet_Ici)
    (fun _ ↦ Real.volume_Ici) hlim_top
  have hb0 := hzero_tail (S := Iic) (fun h ↦ eventually_atBot.mp h) (fun _ ↦ measurableSet_Iic)
    (fun _ ↦ Real.volume_Iic) hlim_bot
  exact ⟨by rwa [ht0] at hlim_top, by rwa [hb0] at hlim_bot⟩

end ConvexRightDeriv

/-! ### 2. Slicing weak derivatives and Alexandrov trace integration by parts -/

section AlexandrovSliceIBP

variable {n : ℕ}

private theorem hasLineDerivAt_one_of_hasDerivAt {w : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt w d t) :
    HasLineDerivAt ℝ w d t 1 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ t + s • (1 : ℝ)) 1 0 := by
    simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' (0 : ℝ)).const_add t
  have h0 : HasDerivAt w d (t + (0 : ℝ) • (1 : ℝ)) := by simpa only [zero_smul, add_zero] using h
  simpa only [HasLineDerivAt, Function.comp_def, mul_one] using h0.comp (0 : ℝ) h1

private theorem isOpen_lineSection {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (e : EuclideanSpace ℝ (Fin n)) (y : (ℝ ∙ e)ᗮ) :
    IsOpen {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D} :=
  hD.preimage (continuous_const.add (continuous_id.smul continuous_const))

private theorem convex_lineSection {D : Set (EuclideanSpace ℝ (Fin n))} (hD : Convex ℝ D)
    (e : EuclideanSpace ℝ (Fin n)) (y : (ℝ ∙ e)ᗮ) :
    Convex ℝ {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  change (y : EuclideanSpace ℝ (Fin n)) + (a * t₁ + b * t₂) • e ∈ D
  have heq : (y : EuclideanSpace ℝ (Fin n)) + (a * t₁ + b * t₂) • e =
      a • ((y : EuclideanSpace ℝ (Fin n)) + t₁ • e) +
        b • ((y : EuclideanSpace ℝ (Fin n)) + t₂ • e) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hab,
      one_smul, add_smul]
  rw [heq]; exact hD ht₁ ht₂ ha hb hab

private theorem hasCompactSupport_lineSection {F : Type*} [Zero F]
    {ψ : EuclideanSpace ℝ (Fin n) → F} (hψ : HasCompactSupport ψ)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) :
    HasCompactSupport (fun t : ℝ ↦ ψ ((y : EuclideanSpace ℝ (Fin n)) + t • e)) := by
  obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (R + ‖(y : EuclideanSpace ℝ (Fin n))‖)) fun t ht ↦ ?_
  have hnorm := mem_closedBall_zero_iff.mp (hR (subset_tsupport ψ (Function.mem_support.mp ht)))
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  have htri : |t| ≤ ‖(y : EuclideanSpace ℝ (Fin n)) + t • e‖ +
      ‖(y : EuclideanSpace ℝ (Fin n))‖ := by
    calc |t| = ‖((y : EuclideanSpace ℝ (Fin n)) + t • e) - (y : EuclideanSpace ℝ (Fin n))‖ := by
          rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
      _ ≤ _ := norm_sub_le _ _
  linarith

private theorem hasWeakLineDerivOn_lineSection_of_contDiff
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ (1 : WithTop ℕ∞) g)
    (e : EuclideanSpace ℝ (Fin n)) (y : (ℝ ∙ e)ᗮ) :
    HasWeakLineDerivOn volume (⊤ : Opens ℝ)
      (fun t : ℝ ↦ g ((y : EuclideanSpace ℝ (Fin n)) + t • e))
      (fun t : ℝ ↦ ⟪gradient g ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ) (1 : ℝ) := by
  have hcd : ContDiff ℝ (1 : WithTop ℕ∞)
      (fun t : ℝ ↦ g ((y : EuclideanSpace ℝ (Fin n)) + t • e)) :=
    hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  refine hcd.locallyLipschitz.locallyLipschitzOn.hasWeakLineDerivOn (.of_forall fun t _ ↦ ?_)
  have hd1 := (hg.differentiable one_ne_zero
    ((y : EuclideanSpace ℝ (Fin n)) + t • e)).hasGradientAt.hasFDerivAt
  have hd2 : HasDerivAt (fun s : ℝ ↦ (y : EuclideanSpace ℝ (Fin n)) + s • e) e t := by
    simpa using (hasDerivAt_id t).smul_const e |>.const_add (y : EuclideanSpace ℝ (Fin n))
  exact hasLineDerivAt_one_of_hasDerivAt (by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hd1.comp_hasDerivAt t hd2)

private theorem ae_integrableOn_lineSection {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f D)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ, IntegrableOn (fun t : ℝ ↦ f ((y : EuclideanSpace ℝ (Fin n)) + t • e))
      {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D} := by
  have hL := measurePreserving_orthogonalLineEquiv e he
  filter_upwards [(hL.integrable_comp_of_integrable
    ((integrable_indicator_iff hD.measurableSet).mpr hf)).prod_right_ae] with y hy
  rw [← integrable_indicator_iff (isOpen_lineSection hD e y).measurableSet]
  exact hy.congr (.of_forall fun t ↦ by
    by_cases ht : (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D <;>
      simp [Function.comp_apply, orthogonalLineEquiv_apply, ht])

private theorem ae_aestronglyMeasurable_lineSection {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict D))
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ, AEStronglyMeasurable (fun t : ℝ ↦ f ((y : EuclideanSpace ℝ (Fin n)) + t • e))
      (volume.restrict {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}) := by
  have hL := measurePreserving_orthogonalLineEquiv e he
  filter_upwards [(((aestronglyMeasurable_indicator_iff hD.measurableSet).mpr
    hf).comp_measurePreserving hL).prodMk_left] with y hy
  rw [← aestronglyMeasurable_indicator_iff (isOpen_lineSection hD e y).measurableSet]
  exact hy.congr (.of_forall fun t ↦ by
    by_cases ht : (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D <;>
      simp [Function.comp_apply, orthogonalLineEquiv_apply, ht])

private theorem setIntegral_eq_integral_lineSection {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f D)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    (∫ x in D, f x = ∫ y : (ℝ ∙ e)ᗮ,
      ∫ t in {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D},
        f ((y : EuclideanSpace ℝ (Fin n)) + t • e)) ∧
    Integrable (fun y : (ℝ ∙ e)ᗮ ↦
      ∫ t in {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D},
        f ((y : EuclideanSpace ℝ (Fin n)) + t • e)) := by
  have hL := measurePreserving_orthogonalLineEquiv e he
  have hprod : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      D.indicator f (orthogonalLineEquiv e he p)) (volume.prod volume) :=
    hL.integrable_comp_of_integrable ((integrable_indicator_iff hD.measurableSet).mpr hf)
  have hcongr : ∀ y : (ℝ ∙ e)ᗮ,
      (∫ t : ℝ, D.indicator f ((y : EuclideanSpace ℝ (Fin n)) + t • e)) =
      ∫ t in {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D},
        f ((y : EuclideanSpace ℝ (Fin n)) + t • e) := fun y ↦ by
    rw [← integral_indicator (isOpen_lineSection hD e y).measurableSet]
    exact integral_congr_ae (.of_forall fun t ↦ by
      by_cases ht : (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D <;> simp [ht])
  refine ⟨?_, hprod.integral_prod_left.congr (.of_forall fun y ↦ by
      simpa only [orthogonalLineEquiv_apply] using hcongr y)⟩
  calc ∫ x in D, f x
      = ∫ x, D.indicator f x := (integral_indicator hD.measurableSet).symm
    _ = ∫ p : (ℝ ∙ e)ᗮ × ℝ, (D.indicator f) (orthogonalLineEquiv e he p)
          ∂(volume.prod volume) :=
        (hL.integral_comp (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding
          (D.indicator f)).symm
    _ = ∫ y : (ℝ ∙ e)ᗮ, ∫ t : ℝ, D.indicator f ((y : EuclideanSpace ℝ (Fin n)) + t • e) := by
        rw [integral_prod _ hprod]; simp only [orthogonalLineEquiv_apply]
    _ = _ := integral_congr_ae (.of_forall hcongr)

private theorem lintegral_indicator_ofReal_lineSection {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (e : EuclideanSpace ℝ (Fin n)) (y : (ℝ ∙ e)ᗮ)
    (hg_int : IntegrableOn (fun t : ℝ ↦ g ((y : EuclideanSpace ℝ (Fin n)) + t • e))
      {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D})
    (hg_nn : 0 ≤ᵐ[volume.restrict {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}]
      fun t : ℝ ↦ g ((y : EuclideanSpace ℝ (Fin n)) + t • e)) :
    ∫⁻ t : ℝ, D.indicator (fun x ↦ ENNReal.ofReal (g x))
        ((y : EuclideanSpace ℝ (Fin n)) + t • e) =
      ENNReal.ofReal (∫ t in {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D},
        g ((y : EuclideanSpace ℝ (Fin n)) + t • e)) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ← lintegral_indicator (isOpen_lineSection hD e y).measurableSet]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D <;> simp [ht]

private theorem integrableOn_inner_mul_inner_gradient {D : Set (EuclideanSpace ℝ (Fin n))}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hDv_meas : AEStronglyMeasurable Dv (volume.restrict D))
    (hfderiv_meas : AEStronglyMeasurable (fderiv ℝ F) (volume.restrict D))
    (hDvF_int : IntegrableOn (fun x ↦ ‖Dv x‖ * ‖gradient F x‖) D)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    IntegrableOn (fun x ↦ ⟪Dv x, e⟫_ℝ * ⟪gradient F x, e⟫_ℝ) D := by
  have hm1 : AEStronglyMeasurable (fun x ↦ ⟪Dv x, e⟫_ℝ) (volume.restrict D) :=
    ((innerSL ℝ e).continuous.comp_aestronglyMeasurable hDv_meas).congr
      (.of_forall fun x ↦ by change ⟪e, Dv x⟫_ℝ = _; exact (real_inner_comm e (Dv x)).symm)
  have hm2 : AEStronglyMeasurable (fun x ↦ ⟪gradient F x, e⟫_ℝ) (volume.restrict D) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_aestronglyMeasurable hfderiv_meas).congr
      (.of_forall fun _ ↦ by simp [gradient, InnerProductSpace.toDual_symm_apply])
  refine Integrable.mono' hDvF_int (hm1.mul hm2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (by simpa [he] using abs_real_inner_le_norm (Dv x) e)
    (by simpa [he] using abs_real_inner_le_norm (gradient F x) e) (abs_nonneg _) (norm_nonneg _)

/-- Shared Alexandrov slice package: at almost every `x ∈ D`, the directional right derivative
`gR x` agrees with `⟪∇F x, e⟫` and differentiates along `e` to `⟪H x e, e⟫ ≥ 0`. -/
private theorem ae_alexandrov_slice_properties
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ x, φ x ≠ ⊥)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : ∀ᵐ x : EuclideanSpace ℝ (Fin n), φ x ≠ ⊤ →
      (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
        ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x',
          ‖y' - gradient (fun z ↦ (φ z).toReal) x - H x (x' - x)‖ ≤ ε * ‖x' - x‖)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    let D := interior {x : EuclideanSpace ℝ (Fin n) | φ x ≠ ⊤}
    let F := fun z : EuclideanSpace ℝ (Fin n) ↦ (φ z).toReal
    let gR := fun x : EuclideanSpace ℝ (Fin n) ↦
      derivWithin (fun s : ℝ ↦ F (x + (s - ⟪e, x⟫_ℝ) • e)) (Ioi ⟪e, x⟫_ℝ) ⟪e, x⟫_ℝ
    (∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ),
      gR ((y : EuclideanSpace ℝ (Fin n)) + t • e) =
        derivWithin (fun s : ℝ ↦ F ((y : EuclideanSpace ℝ (Fin n)) + s • e)) (Ioi t) t) ∧
    (∀ y : (ℝ ∙ e)ᗮ, MonotoneOn (fun s ↦ gR ((y : EuclideanSpace ℝ (Fin n)) + s • e))
      {s : ℝ | (y : EuclideanSpace ℝ (Fin n)) + s • e ∈ D}) ∧
    (∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∈ D →
      gR x = ⟪gradient F x, e⟫_ℝ ∧
      HasDerivAt (fun s : ℝ ↦ gR ((x - ⟪e, x⟫_ℝ • e) + s • e)) ⟪H x e, e⟫_ℝ ⟪e, x⟫_ℝ ∧
      0 ≤ ⟪H x e, e⟫_ℝ) ∧
    (∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ᵐ t : ℝ, (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D →
      gR ((y : EuclideanSpace ℝ (Fin n)) + t • e) =
        ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ ∧
      HasDerivAt (fun s : ℝ ↦ gR ((y : EuclideanSpace ℝ (Fin n)) + s • e))
        ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ t ∧
      0 ≤ ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ) := by
  intro D F gR
  have hD_conv : Convex ℝ D := (convex_setOf_ne_top hconv).interior
  have hF_conv : ConvexOn ℝ D F := (convexOn_toReal hconv hbot).subset interior_subset hD_conv
  have hgR_slice : ∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ),
      gR ((y : EuclideanSpace ℝ (Fin n)) + t • e) =
        derivWithin (fun s : ℝ ↦ F ((y : EuclideanSpace ℝ (Fin n)) + s • e)) (Ioi t) t := by
    intro y t; simp only [gR, inner_add_smul e he y t]
    congr 1 with s; rw [add_assoc, ← add_smul, add_sub_cancel]
  have hfy_conv : ∀ y : (ℝ ∙ e)ᗮ,
      ConvexOn ℝ {s : ℝ | (y : EuclideanSpace ℝ (Fin n)) + s • e ∈ D}
        (fun r : ℝ ↦ F ((y : EuclideanSpace ℝ (Fin n)) + r • e)) := fun y ↦ by
    refine ⟨convex_lineSection hD_conv e y, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
    have heq : (y : EuclideanSpace ℝ (Fin n)) + (a * s₁ + b * s₂) • e =
        a • ((y : EuclideanSpace ℝ (Fin n)) + s₁ • e) +
          b • ((y : EuclideanSpace ℝ (Fin n)) + s₂ • e) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hab,
        one_smul, add_smul]
    simpa only [heq, smul_eq_mul] using hF_conv.2 hs₁ hs₂ ha hb hab
  have hmono : ∀ y : (ℝ ∙ e)ᗮ,
      MonotoneOn (fun s ↦ gR ((y : EuclideanSpace ℝ (Fin n)) + s • e))
        {s : ℝ | (y : EuclideanSpace ℝ (Fin n)) + s • e ∈ D} := fun y ↦ by
    have hm := (hfy_conv y).monotoneOn_rightDeriv
    rw [(isOpen_lineSection isOpen_interior e y).interior_eq] at hm
    exact hm.congr fun s _ ↦ (hgR_slice y s).symm
  have hae_x : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∈ D →
      gR x = ⟪gradient F x, e⟫_ℝ ∧
      HasDerivAt (fun s : ℝ ↦ gR ((x - ⟪e, x⟫_ℝ • e) + s • e)) ⟪H x e, e⟫_ℝ ⟪e, x⟫_ℝ ∧
      0 ≤ ⟪H x e, e⟫_ℝ := by
    filter_upwards [hH] with x hx hxD
    obtain ⟨hpos, hexp⟩ := hx (interior_subset hxD)
    have hne_sub : ∀ᶠ x' in 𝓝 x,
        (subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x').Nonempty :=
      eventually_nonempty_subdifferential hconv hbot (mem_interior_iff_mem_nhds.mp hxD)
    have hexp' :
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          p.2 - gradient F x - H x (p.1 - x))
        =o[subdifferentialNhds (innerₗ (EuclideanSpace ℝ (Fin n))) φ x]
        fun p ↦ p.1 - x :=
      isLittleO_subdifferentialNhds_iff.mpr hexp
    have hgrad := hasGradientAt_toReal_of_isLittleO_subdifferentialNhds hne_sub hexp'
    have htaylor := isLittleO_of_isLittleO_subdifferentialNhds hne_sub hexp'
    have hy0_mem : x - ⟪e, x⟫_ℝ • e ∈ (ℝ ∙ e)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
        real_inner_comm x e, sub_self]
    set y : (ℝ ∙ e)ᗮ := ⟨x - ⟪e, x⟫_ℝ • e, hy0_mem⟩
    set t0 : ℝ := ⟪e, x⟫_ℝ
    have hxy : (y : EuclideanSpace ℝ (Fin n)) + t0 • e = x := sub_add_cancel x _
    have hgR_eq : gR x = ⟪gradient F x, e⟫_ℝ := by
      rw [← hxy, hgR_slice y t0, hxy]
      have hd_line : HasDerivAt (fun s : ℝ ↦ (y : EuclideanSpace ℝ (Fin n)) + s • e) e t0 := by
        simpa using (hasDerivAt_id t0).smul_const e |>.const_add (y : EuclideanSpace ℝ (Fin n))
      have hfderiv : HasFDerivAt F (toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient F x))
          ((y : EuclideanSpace ℝ (Fin n)) + t0 • e) := hxy.symm ▸ hgrad.hasFDerivAt
      exact (show HasDerivAt (fun s : ℝ ↦ F ((y : EuclideanSpace ℝ (Fin n)) + s • e))
          ⟪gradient F x, e⟫_ℝ t0 by
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hfderiv.comp_hasDerivAt t0 hd_line).hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ioi t0)
    refine ⟨hgR_eq, ?_, ((H x).isPositive_iff.mp hpos).2 e⟩
    rw [show (fun s : ℝ ↦ gR ((x - ⟪e, x⟫_ℝ • e) + s • e)) =
      fun s : ℝ ↦ derivWithin (fun r : ℝ ↦ F ((y : EuclideanSpace ℝ (Fin n)) + r • e))
        (Ioi s) s from funext fun s ↦ hgR_slice y s]
    have ht0_mem : t0 ∈ {s : ℝ | (y : EuclideanSpace ℝ (Fin n)) + s • e ∈ D} := by
      change (y : EuclideanSpace ℝ (Fin n)) + t0 • e ∈ D; rwa [hxy]
    refine hasDerivAt_rightDeriv_of_isLittleO_quad (a := ⟪gradient F x, e⟫_ℝ)
      (isOpen_lineSection isOpen_interior e y) (hfy_conv y) ht0_mem ?_
    have hcont_line : Tendsto (fun s : ℝ ↦ (y : EuclideanSpace ℝ (Fin n)) + s • e)
        (𝓝 t0) (𝓝 x) := hxy ▸
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto
    have hdiff : ∀ s : ℝ, (y : EuclideanSpace ℝ (Fin n)) + s • e - x = (s - t0) • e := fun s ↦ by
      rw [← hxy, add_sub_add_left_eq_sub, sub_smul]
    refine (htaylor.comp_tendsto hcont_line).congr' (.of_forall fun s ↦ ?_) (.of_forall fun s ↦ ?_)
    · dsimp only [Function.comp_apply, F]
      rw [hdiff s, hxy, real_inner_smul_right, map_smul, real_inner_smul_left,
        real_inner_smul_right]; ring
    · dsimp only [Function.comp_apply]
      rw [hdiff s, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hae_line : ∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ᵐ t : ℝ, (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D →
      gR ((y : EuclideanSpace ℝ (Fin n)) + t • e) =
        ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ ∧
      HasDerivAt (fun s : ℝ ↦ gR ((y : EuclideanSpace ℝ (Fin n)) + s • e))
        ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ t ∧
      0 ≤ ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ := by
    have hL := measurePreserving_orthogonalLineEquiv e he
    filter_upwards [Measure.ae_ae_of_ae_prod (hL.quasiMeasurePreserving.ae hae_x)] with y hy
    filter_upwards [hy] with t ht htD
    simp only [orthogonalLineEquiv_apply] at ht
    obtain ⟨h1, h2, h3⟩ := ht htD
    rw [inner_add_smul e he y t, add_sub_cancel_right] at h2
    exact ⟨h1, h2, h3⟩
  exact ⟨hgR_slice, hmono, hae_x, hae_line⟩

/-- Pointwise bound `‖u‖ₑ ≤ 1 + ‖u‖ₑ ^ q` for `1 ≤ q`, allowing passage from `L^q` integrability to
local integrability on bounded sets. -/
private theorem enorm_le_one_add_rpow {u : ℝ} {q : ℝ} (hq : 1 ≤ q) :
    ‖u‖ₑ ≤ 1 + ‖u‖ₑ ^ q := by
  by_cases h1 : ‖u‖ₑ ≤ 1
  · exact h1.trans (self_le_add_right 1 _)
  · push Not at h1
    exact (ENNReal.rpow_one ‖u‖ₑ ▸ ENNReal.rpow_le_rpow_of_exponent_le h1.le hq).trans
      (self_le_add_left _ 1)

/-- Slicing a family of smooth compactly supported approximants converging in `L^q` (`q ≥ 1`) with
gradients converging in `L¹` yields a continuous 1D representative on almost every line. -/
theorem exists_ae_line_continuous_weakDeriv
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)}
    {q : ℝ} (hq : 1 ≤ q)
    (hv_meas : AEStronglyMeasurable v volume)
    (hv_int : Integrable (fun x ↦ |v x| ^ q)) (hDv_int : Integrable Dv)
    (hw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖wseq k x - v x‖ₑ ^ q)
      atTop (𝓝 0))
    (hDw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) x - Dv x‖ₑ) atTop (𝓝 0))
    (hv_nonneg : 0 ≤ᵐ[volume] v)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_conv : Convex ℝ D)
    (hv_zero_compl : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ∉ D → v x = 0)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ,
      ∃ wy : ℝ → ℝ,
        Continuous wy ∧
        (∀ t, 0 ≤ wy t) ∧
        (∀ t, (y : EuclideanSpace ℝ (Fin n)) + t • e ∉ D → wy t = 0) ∧
        Tendsto wy atTop (𝓝 0) ∧
        Tendsto wy atBot (𝓝 0) ∧
        Integrable (fun t : ℝ ↦ |wy t| ^ q) volume ∧
        Integrable (fun t : ℝ ↦ ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ) volume ∧
        (fun t ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e)) =ᵐ[volume] wy ∧
        HasWeakLineDerivOn volume ⊤ wy
          (fun t ↦ ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ) 1 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hL := measurePreserving_orthogonalLineEquiv e he
  have h1_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have hg1_meas : ∀ k, AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖wseq k x - v x‖ₑ ^ q)
      volume := fun k ↦
    (((wseq k).continuous.aestronglyMeasurable.sub hv_meas).eNorm.pow_const q)
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ := exists_strictMono_ae_tendsto_lintegral_line e he hg1_meas hw_lim
  have hg2_meas : ∀ k, AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖gradient (wseq (φ₁ k) : EuclideanSpace ℝ (Fin n) → ℝ) x - Dv x‖ₑ) volume := fun k ↦
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (((wseq (φ₁ k)).contDiff.of_le h1_le_top).continuous_fderiv
        one_ne_zero)).aestronglyMeasurable.sub hDv_int.aestronglyMeasurable).eNorm
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ := exists_strictMono_ae_tendsto_lintegral_line e he hg2_meas
    (hDw_lim.comp hφ₁_mono.tendsto_atTop)
  filter_upwards [hφ₁_ae, hφ₂_ae,
    (hv_meas.comp_measurePreserving hL).prodMk_left,
    (hL.integrable_comp_of_integrable hv_int).prod_right_ae,
    (hL.integrable_comp_of_integrable hDv_int).prod_right_ae,
    Measure.ae_ae_of_ae_prod (hL.quasiMeasurePreserving.ae hv_nonneg),
    Measure.ae_ae_of_ae_prod (hL.quasiMeasurePreserving.ae hv_zero_compl)]
    with y hy1 hy2 hvy_meas hvy_int hDvy_int hvy_nn hvy_compl
  simp only [Function.comp_def, Pi.zero_apply, orthogonalLineEquiv_apply]
    at hvy_meas hvy_int hDvy_int hvy_nn hvy_compl
  set ψ : ℕ → ℝ → ℝ := fun j t ↦ wseq (φ₁ (φ₂ j)) ((y : EuclideanSpace ℝ (Fin n)) + t • e)
  set ψ' : ℕ → ℝ → ℝ := fun j t ↦
    ⟪gradient (wseq (φ₁ (φ₂ j)) : EuclideanSpace ℝ (Fin n) → ℝ)
      ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ
  have hvy'_int : Integrable
      (fun t : ℝ ↦ ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ) volume :=
    ((innerSL ℝ e).integrable_comp hDvy_int).congr
      (.of_forall fun t ↦ by change ⟪e, _⟫_ℝ = _; exact (real_inner_comm e _).symm)
  have hvy_loc : LocallyIntegrable (fun t : ℝ ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e))
      volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦
      ⟨hvy_meas.restrict, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have hle : ∫⁻ t in K, ‖v ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ₑ ≤
        ∫⁻ t in K, (1 + ‖|v ((y : EuclideanSpace ℝ (Fin n)) + t • e)| ^ q‖ₑ) := by
      refine setLIntegral_mono' hK.measurableSet fun t _ ↦ ?_
      rw [← show ‖v ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ₑ ^ q =
          ‖|v ((y : EuclideanSpace ℝ (Fin n)) + t • e)| ^ q‖ₑ by
        rw [← ofReal_norm, Real.norm_eq_abs, ← ofReal_norm, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]]
      exact enorm_le_one_add_rpow hq
    refine hle.trans_lt ?_
    rw [lintegral_add_left' aemeasurable_const, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, (hvy_int.integrableOn (s := K)).2⟩
  have hψ_q_lim := hy1.comp hφ₂_mono.tendsto_atTop
  have hψ'_lim : Tendsto (fun j ↦ ∫⁻ t : ℝ,
      ‖ψ' j t - ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy2
      (fun _ ↦ zero_le) fun j ↦ lintegral_mono fun t ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, ← inner_sub_left]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [he] using abs_real_inner_le_norm
        (gradient (wseq (φ₁ (φ₂ j)) : EuclideanSpace ℝ (Fin n) → ℝ) (_ + t • e) -
          Dv (_ + t • e)) e)
  have hψ_weak : ∀ j, HasWeakLineDerivOn volume (⊤ : Opens ℝ) (ψ j) (ψ' j) (1 : ℝ) := fun j ↦
    hasWeakLineDerivOn_lineSection_of_contDiff ((wseq (φ₁ (φ₂ j))).contDiff.of_le h1_le_top) e y
  set V : ℕ → Opens ℝ := fun N ↦ ⟨Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1), isOpen_Ioo⟩
  have hV_sup : (⨆ N, V N) = (⊤ : Opens ℝ) := by
    ext t
    simp only [Opens.coe_iSup, mem_iUnion, Opens.coe_top, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    exact ⟨N, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hv_weak : HasWeakLineDerivOn volume (⊤ : Opens ℝ)
      (fun t : ℝ ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e))
      (fun t : ℝ ↦ ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ) (1 : ℝ) := by
    rw [← hV_sup, hasWeakLineDerivOn_iSup_iff]
    intro N
    refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
      (hvy_loc.locallyIntegrableOn _) (hvy'_int.locallyIntegrable.locallyIntegrableOn _)
      (fun j ↦ (hψ_weak j).mono le_top) ?_ ?_
    · set qE : ℝ≥0∞ := ENNReal.ofReal q
      have hqE_ge : 1 ≤ qE := ENNReal.one_le_ofReal.mpr hq
      set C : ℝ≥0∞ := volume (V N : Set ℝ) ^ (1 - 1 / q)
      have hC_top : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
        (sub_nonneg.mpr (div_le_one_of_le₀ hq hq_pos.le)) measure_Ioo_lt_top.ne
      have hbound : ∀ j, (∫⁻ t in (V N : Set ℝ),
          ‖ψ j t - v ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ₑ) ≤
          (∫⁻ t : ℝ, ‖ψ j t - v ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ₑ ^ q) ^ (1 / q) *
            C := fun j ↦ by
        have hcd : Continuous (ψ j) := (wseq (φ₁ (φ₂ j))).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))
        have hdiff_meas : AEStronglyMeasurable
            (ψ j - fun t : ℝ ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e))
            (volume.restrict (V N : Set ℝ)) :=
          (hcd.aestronglyMeasurable.sub hvy_meas).restrict
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqE_ge hdiff_meas
        rw [eLpNorm_one_eq_lintegral_eNorm hdiff_meas,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hqE_ge).ne'
            ENNReal.ofReal_ne_top hdiff_meas,
          Measure.restrict_apply MeasurableSet.univ, univ_inter,
          ENNReal.toReal_one, ENNReal.toReal_ofReal hq_pos.le, div_one] at hcomp
        exact hcomp.trans (mul_le_mul_of_nonneg_right
          (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)) zero_le)
      have hrpow_lim : Tendsto (fun j ↦
          (∫⁻ t : ℝ, ‖ψ j t - v ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ₑ ^ q) ^ (1 / q) * C)
          atTop (𝓝 0) := by
        rw [← show (0 : ℝ≥0∞) ^ (1 / q) * C = 0 by
          rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos), zero_mul]]
        exact ENNReal.Tendsto.mul_const ((ENNReal.continuous_rpow_const.tendsto 0).comp hψ_q_lim)
          (Or.inr hC_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow_lim
        (fun _ ↦ zero_le) hbound
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hψ'_lim
        (fun _ ↦ zero_le) fun j ↦ setLIntegral_le_lintegral _ _
  obtain ⟨c, hc_ae⟩ := hv_weak.exists_ae_eq_add_intervalIntegral_top 0
  set wy : ℝ → ℝ := fun t ↦
    c + ∫ s in (0 : ℝ)..t, ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + s • e), e⟫_ℝ
  have hwy_cont : Continuous wy := continuous_const.add
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hvy'_int.intervalIntegrable) 0)
  have hwy_int : Integrable (fun t : ℝ ↦ |wy t| ^ q) volume :=
    hvy_int.congr (hc_ae.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  have hwy_weak : HasWeakLineDerivOn volume (⊤ : Opens ℝ) wy
      (fun t : ℝ ↦ ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ) (1 : ℝ) :=
    hv_weak.congr_ae (by simpa only [Opens.coe_top, Measure.restrict_univ] using hc_ae)
  have hwy_lim := tendsto_zero_atTop_and_atBot_of_hasWeakLineDerivOn hq_pos hwy_cont hwy_int
    hvy'_int hwy_weak
  have hwy_nn : ∀ t, 0 ≤ wy t := fun t ↦ by
    by_contra hlt; push Not at hlt
    refine ((isOpen_lt hwy_cont continuous_const).measure_pos volume ⟨t, hlt⟩).ne' ?_
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hc_ae, hvy_nn] with s hs hnn hneg; exact not_lt_of_ge (hs ▸ hnn) hneg
  set Iy : Set ℝ := {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}
  have hIy_conv : Convex ℝ Iy := convex_lineSection hD_conv e y
  have hwy_compl_ae : ∀ᵐ t : ℝ, t ∉ Iy → wy t = 0 := by
    filter_upwards [hc_ae, hvy_compl] with t ht h0 hnot; rw [← ht, h0 hnot]
  have hwy_compl : ∀ t, t ∉ Iy → wy t = 0 := by
    by_cases hIy_ne : Iy.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hIy_ne
      have hzero_side : ∀ {U : Set ℝ}, IsOpen U → U ⊆ Iyᶜ → ∀ t ∈ closure U, wy t = 0 := by
        intro U hU hUsub t htcl
        have hae : EqOn wy 0 U := by
          refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) ?_ hU
            hwy_cont.continuousOn continuousOn_const
          change ∀ᵐ s ∂volume.restrict U, wy s = 0
          rw [ae_restrict_iff' hU.measurableSet]
          exact hwy_compl_ae.mono fun s hs hsU ↦ hs (hUsub hsU)
        exact ((isClosed_eq hwy_cont continuous_const).closure_subset_iff.mpr fun s hs ↦ hae hs)
          htcl
      intro t ht
      rcases lt_trichotomy t t₀ with htt₀ | rfl | ht₀t
      · exact hzero_side isOpen_Iio
          (fun s (hs : s < t) hsIy ↦ ht (hIy_conv.ordConnected.out hsIy ht₀ ⟨hs.le, htt₀.le⟩))
          t (by rw [closure_Iio]; exact le_rfl)
      · exact absurd ht₀ ht
      · exact hzero_side isOpen_Ioi
          (fun s (hs : t < s) hsIy ↦ ht (hIy_conv.ordConnected.out ht₀ hsIy ⟨ht₀t.le, hs.le⟩))
          t (by rw [closure_Ioi]; exact le_rfl)
    · have hae_all : wy =ᵐ[volume] 0 := by
        filter_upwards [hwy_compl_ae] with t ht
        exact ht (by simp [not_nonempty_iff_eq_empty.mp hIy_ne])
      intro t _; exact congr_fun (Measure.eq_of_ae_eq hae_all hwy_cont continuous_const) t
  exact ⟨wy, hwy_cont, hwy_nn, hwy_compl, hwy_lim.1, hwy_lim.2, hwy_int, hvy'_int, hc_ae, hwy_weak⟩

/-- Local integrability of the Alexandrov Hessian quadratic form `x ↦ ⟪H x e, e⟫` on the interior
of the effective domain of a convex potential. -/
theorem locallyIntegrableOn_alexandrov_quadratic
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ x, φ x ≠ ⊥)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : ∀ᵐ x : EuclideanSpace ℝ (Fin n), φ x ≠ ⊤ →
      (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
        ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x',
          ‖y' - gradient (fun z ↦ (φ z).toReal) x - H x (x' - x)‖ ≤ ε * ‖x' - x‖)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    LocallyIntegrableOn (fun x ↦ ⟪H x e, e⟫_ℝ) (interior {x | φ x ≠ ⊤}) volume := by
  set D : Set (EuclideanSpace ℝ (Fin n)) := interior {x | φ x ≠ ⊤}
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (φ z).toReal
  have hF_lip : LocallyLipschitzOn D F :=
    ((convexOn_toReal hconv hbot).subset interior_subset
      (convex_setOf_ne_top hconv).interior).locallyLipschitzOn isOpen_interior
  have hF_weak : HasWeakFDerivOn volume ⟨D, isOpen_interior⟩ F (fderiv ℝ F) :=
    hF_lip.hasWeakFDerivOn_fderiv
  obtain ⟨_, hmono, hae_alex, hae_line_alex⟩ := ae_alexandrov_slice_properties hconv hbot hH e he
  set gR : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    derivWithin (fun s : ℝ ↦ F (x + (s - ⟪e, x⟫_ℝ) • e)) (Ioi ⟪e, x⟫_ℝ) ⟪e, x⟫_ℝ
  have hgrad_vec_meas : AEStronglyMeasurable (gradient F) (volume.restrict D) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      hF_weak.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hgrad_meas : AEStronglyMeasurable (fun x ↦ ⟪gradient F x, e⟫_ℝ) (volume.restrict D) :=
    ((innerSL ℝ e).continuous.comp_aestronglyMeasurable hgrad_vec_meas).congr
      (.of_forall fun _ ↦ by change ⟪e, _⟫_ℝ = _; exact (real_inner_comm e _).symm)
  have hgR_meas : AEStronglyMeasurable gR (volume.restrict D) :=
    hgrad_meas.congr (by
      filter_upwards [ae_restrict_of_ae hae_alex, ae_restrict_mem isOpen_interior.measurableSet]
        with x hx hxD; exact (hx hxD).1.symm)
  have hgR_ind_meas : AEStronglyMeasurable (D.indicator gR) volume :=
    (aestronglyMeasurable_indicator_iff isOpen_interior.measurableSet).mpr hgR_meas
  have hH_meas : AEStronglyMeasurable (fun x ↦ ⟪H x e, e⟫_ℝ) (volume.restrict D) := by
    set dq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
      ((k : ℝ) + 1) * (D.indicator gR (x + ((k : ℝ) + 1)⁻¹ • e) - D.indicator gR x)
    have hdq_meas : ∀ k, AEStronglyMeasurable (dq k) (volume.restrict D) := fun k ↦
      (((hgR_ind_meas.comp_measurePreserving
        (measurePreserving_add_right volume (((k : ℝ) + 1)⁻¹ • e))).sub
        hgR_ind_meas).const_mul ((k : ℝ) + 1)).restrict
    refine aestronglyMeasurable_of_tendsto_ae atTop hdq_meas ?_
    filter_upwards [ae_restrict_of_ae hae_alex, ae_restrict_mem isOpen_interior.measurableSet]
      with x hx hxD
    obtain ⟨_, hderiv, _⟩ := hx hxD
    obtain ⟨r, hr, hballD⟩ := Metric.isOpen_iff.mp isOpen_interior x hxD
    have hseq : Tendsto (fun k : ℕ ↦ ⟪e, x⟫_ℝ + ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] ⟪e, x⟫_ℝ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k ↦ ?_⟩
      · simpa only [one_div, add_zero] using
          (tendsto_const_nhds (x := ⟪e, x⟫_ℝ)).add tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [mem_compl_singleton_iff]
        linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp hseq).congr' ?_
    obtain ⟨K, hK⟩ := exists_nat_gt r⁻¹
    filter_upwards [eventually_ge_atTop K] with k hk
    dsimp only [Function.comp_apply, dq]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx'_mem : x + ((k : ℝ) + 1)⁻¹ • e ∈ D := by
      refine hballD ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
      exact (inv_lt_comm₀ hr hk_pos).mp (lt_of_lt_of_le hK (by exact_mod_cast Nat.le_succ_of_le hk))
    have hid1 : (x - ⟪e, x⟫_ℝ • e) + (⟪e, x⟫_ℝ + ((k : ℝ) + 1)⁻¹) • e =
        x + ((k : ℝ) + 1)⁻¹ • e := by rw [add_smul, ← add_assoc, sub_add_cancel]
    have hid2 : (x - ⟪e, x⟫_ℝ • e) + ⟪e, x⟫_ℝ • e = x := sub_add_cancel x _
    rw [slope_def_field, hid1, hid2, indicator_of_mem hx'_mem, indicator_of_mem hxD,
      add_sub_cancel_left, div_inv_eq_mul, mul_comm]
  rw [locallyIntegrableOn_iff isOpen_interior.isLocallyClosed]
  intro K hKD hK_comp
  refine ⟨hH_meas.mono_set hKD, ?_⟩
  obtain ⟨η, hη_cd, hη_range, hK_η, hη_supp, hη_subD⟩ :=
    hK_comp.exists_contDiff_cutoff isOpen_interior hKD
  have hη_c1 : ContDiff ℝ (1 : WithTop ℕ∞) η :=
    hη_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hη_mem : ∀ x, η x ∈ Icc (0 : ℝ) 1 := fun x ↦ hη_range (mem_range_self x)
  have hη_one : ∀ x ∈ K, η x = 1 := fun x hxK ↦ interior_subset (hK_η hxK)
  have hη_grad_int : IntegrableOn (fun x ↦ ‖gradient η x‖ * ‖gradient F x‖) D := by
    obtain ⟨δ, hδ, hδD⟩ := hη_supp.isCompact.exists_cthickening_subset_open isOpen_interior hη_subD
    obtain ⟨L, hL_lip⟩ := (hF_lip.mono hδD).exists_lipschitzOnWith_of_compact
      hη_supp.isCompact.cthickening
    obtain ⟨Cη, hCη⟩ := (hη_c1.continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
      (hη_supp.fderiv ℝ).norm
    have hgradη_meas : AEStronglyMeasurable (fun x ↦ ‖gradient η x‖) (volume.restrict D) :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hη_c1.continuous_fderiv one_ne_zero)).norm.aestronglyMeasurable
    refine Integrable.mono' (g := (tsupport η).indicator fun _ ↦ Cη * (L : ℝ))
      ((integrable_indicator_iff (isClosed_tsupport η).measurableSet).mpr
        (integrableOn_const hη_supp.isCompact.measure_lt_top.ne)).integrableOn
      (hgradη_meas.mul hgrad_vec_meas.norm) ?_
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hxS : x ∈ tsupport η
    · rw [indicator_of_mem hxS]
      have h1 : ‖gradient η x‖ ≤ Cη := by simpa [gradient] using hCη x
      have h2 : ‖gradient F x‖ ≤ (L : ℝ) := by
        by_cases hdiff : DifferentiableAt ℝ F x
        · have hnhds : Metric.cthickening δ (tsupport η) ∈ 𝓝 x :=
            Filter.mem_of_superset (Metric.isOpen_thickening.mem_nhds
              (Metric.self_subset_thickening hδ _ hxS)) (Metric.thickening_subset_cthickening _ _)
          simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ hnhds hL_lip
        · simp [gradient_eq_zero_of_not_differentiableAt hdiff]
      exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    · rw [indicator_of_notMem hxS]
      have hd : fderiv ℝ η x = 0 := by
        by_contra hne
        exact hxS (tsupport_fderiv_subset ℝ (subset_tsupport _ (Function.mem_support.mpr hne)))
      simp [gradient, hd]
  have hK_le : ∫⁻ x in K, ‖⟪H x e, e⟫_ℝ‖ₑ ≤
      ∫⁻ x, D.indicator (fun x ↦ ENNReal.ofReal (η x * ⟪H x e, e⟫_ℝ)) x := by
    rw [lintegral_indicator isOpen_interior.measurableSet]
    refine (setLIntegral_mono_ae
      (((hη_cd.continuous.aestronglyMeasurable.restrict.mul hH_meas).mono_set
        hKD).aemeasurable.ennreal_ofReal) ?_).trans (lintegral_mono_set hKD)
    filter_upwards [hae_alex] with x hx hxK
    dsimp only [Pi.mul_apply]
    rw [hη_one x hxK, one_mul, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (hx (hKD hxK)).2.2]
  have hmeas_ind : AEMeasurable
      (D.indicator fun x ↦ ENNReal.ofReal (η x * ⟪H x e, e⟫_ℝ)) volume :=
    (aemeasurable_indicator_iff isOpen_interior.measurableSet).mpr
      (hη_cd.continuous.aestronglyMeasurable.restrict.mul hH_meas).aemeasurable.ennreal_ofReal
  have hline_le : ∀ᵐ y : (ℝ ∙ e)ᗮ,
      ∫⁻ t : ℝ, D.indicator (fun x ↦ ENNReal.ofReal (η x * ⟪H x e, e⟫_ℝ))
        ((y : EuclideanSpace ℝ (Fin n)) + t • e) ≤
      ∫⁻ t : ℝ, D.indicator (fun x ↦ ENNReal.ofReal (‖gradient η x‖ * ‖gradient F x‖))
        ((y : EuclideanSpace ℝ (Fin n)) + t • e) := by
    filter_upwards [hae_line_alex, ae_integrableOn_lineSection isOpen_interior hη_grad_int e he,
      ae_aestronglyMeasurable_lineSection isOpen_interior hgR_meas e he]
      with y hy_alex hy_int hy_meas
    set Iy : Set ℝ := {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}
    have hIy_open : IsOpen Iy := isOpen_lineSection isOpen_interior e y
    set hy_fn : ℝ → ℝ := fun s ↦ gR ((y : EuclideanSpace ℝ (Fin n)) + s • e)
    set wy : ℝ → ℝ := fun t ↦ η ((y : EuclideanSpace ℝ (Fin n)) + t • e)
    set wy' : ℝ → ℝ := fun t ↦ ⟪gradient η ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ
    have hwy_cont : Continuous wy :=
      hη_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hwy_weak := hasWeakLineDerivOn_lineSection_of_contDiff hη_c1 e y
    have hwy'_int : Integrable wy' volume := by
      have hwy'_cont : Continuous wy' :=
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (hη_c1.continuous_fderiv one_ne_zero)).comp
          (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
      refine hwy'_cont.integrable_of_hasCompactSupport
        ((hasCompactSupport_lineSection (hη_supp.fderiv ℝ) e he y).mono fun t ht h0 ↦ ht ?_)
      simp [wy', gradient, h0]
    have hwy_int1 : Integrable (fun t : ℝ ↦ |wy t| ^ (1 : ℝ)) volume := by
      simpa only [Real.rpow_one, Real.norm_eq_abs] using
        (hwy_cont.integrable_of_hasCompactSupport
          (hasCompactSupport_lineSection hη_supp e he y)).norm
    have hwy_lim := tendsto_zero_atTop_and_atBot_of_hasWeakLineDerivOn one_pos hwy_cont
      hwy_int1 hwy'_int hwy_weak
    have hwy_compl : ∀ t, t ∉ Iy → wy t = 0 := fun t ht ↦ by
      by_contra hne; exact ht (hη_subD (subset_tsupport η (Function.mem_support.mpr hne)))
    have hcs_bound : ∀ t : ℝ, |wy' t| ≤ ‖gradient η ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ ∧
        |⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ| ≤
          ‖gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ := fun t ↦
      ⟨by simpa [wy', he] using abs_real_inner_le_norm (gradient η (_ + t • e)) e,
       by simpa [he] using abs_real_inner_le_norm (gradient F (_ + t • e)) e⟩
    have hwy'hy_int : IntegrableOn (fun t ↦ wy' t * hy_fn t) Iy := by
      refine Integrable.mono' hy_int (hwy'_int.aestronglyMeasurable.restrict.mul hy_meas) ?_
      filter_upwards [ae_restrict_of_ae hy_alex, ae_restrict_mem hIy_open.measurableSet]
        with t ht htIy
      rw [Real.norm_eq_abs, abs_mul]; dsimp only [hy_fn]; rw [(ht htIy).1]
      exact mul_le_mul (hcs_bound t).1 (hcs_bound t).2 (abs_nonneg _) (norm_nonneg _)
    have hibp := monotoneOn_ibp_open_convex hIy_open
      (convex_lineSection (convex_setOf_ne_top hconv).interior e y) (hmono y) hwy_weak hwy'_int
      hwy_cont (fun _ ↦ (hη_mem _).1) hwy_compl hwy_lim.1 hwy_lim.2 hwy'hy_int
    have hae_eq_deriv : (fun t : ℝ ↦ wy t * deriv hy_fn t) =ᵐ[volume.restrict Iy]
        fun t : ℝ ↦ wy t * ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ := by
      filter_upwards [ae_restrict_of_ae hy_alex, ae_restrict_mem hIy_open.measurableSet]
        with t ht htIy; rw [(ht htIy).2.1.deriv]
    have hreal_le : ∫ t in Iy, wy t * ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ ≤
        ∫ t in Iy, ‖gradient η ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ *
          ‖gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e)‖ := by
      calc ∫ t in Iy, wy t * ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ
          = ∫ t in Iy, wy t * deriv hy_fn t := integral_congr_ae hae_eq_deriv.symm
        _ ≤ -∫ t in Iy, wy' t * hy_fn t := hibp.2.1
        _ = ∫ t in Iy, -(wy' t * hy_fn t) := (integral_neg _).symm
        _ ≤ _ := by
          refine integral_mono_ae hwy'hy_int.neg hy_int ?_
          filter_upwards [ae_restrict_of_ae hy_alex, ae_restrict_mem hIy_open.measurableSet]
            with t ht htIy
          dsimp only [hy_fn]; rw [(ht htIy).1]
          exact (abs_mul (wy' t) _ ▸ neg_le_abs _).trans
            (mul_le_mul (hcs_bound t).1 (hcs_bound t).2 (abs_nonneg _) (norm_nonneg _))
    have hnn1 : 0 ≤ᵐ[volume.restrict Iy] fun t : ℝ ↦
        wy t * ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ := by
      filter_upwards [ae_restrict_of_ae hy_alex, ae_restrict_mem hIy_open.measurableSet]
        with t ht htIy; exact mul_nonneg (hη_mem _).1 (ht htIy).2.2
    rw [lintegral_indicator_ofReal_lineSection isOpen_interior e y
        (hibp.1.congr_fun_ae hae_eq_deriv) hnn1,
      lintegral_indicator_ofReal_lineSection isOpen_interior e y hy_int
        (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hmeas_rhs : AEMeasurable
      (D.indicator fun x ↦ ENNReal.ofReal (‖gradient η x‖ * ‖gradient F x‖)) volume :=
    (aemeasurable_indicator_iff isOpen_interior.measurableSet).mpr
      hη_grad_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ x in K, ‖⟪H x e, e⟫_ℝ‖ₑ
      ≤ ∫⁻ x, D.indicator (fun x ↦ ENNReal.ofReal (η x * ⟪H x e, e⟫_ℝ)) x := hK_le
    _ = ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ t : ℝ,
          D.indicator (fun x ↦ ENNReal.ofReal (η x * ⟪H x e, e⟫_ℝ))
            ((y : EuclideanSpace ℝ (Fin n)) + t • e) :=
          lintegral_eq_lintegral_lintegral_line e he hmeas_ind
    _ ≤ ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ t : ℝ,
          D.indicator (fun x ↦ ENNReal.ofReal (‖gradient η x‖ * ‖gradient F x‖))
            ((y : EuclideanSpace ℝ (Fin n)) + t • e) := lintegral_mono_ae hline_le
    _ = ∫⁻ x, D.indicator (fun x ↦ ENNReal.ofReal (‖gradient η x‖ * ‖gradient F x‖)) x :=
          (lintegral_eq_lintegral_lintegral_line e he hmeas_rhs).symm
    _ = ∫⁻ x in D, ENNReal.ofReal (‖gradient η x‖ * ‖gradient F x‖) :=
          lintegral_indicator isOpen_interior.measurableSet _
    _ = ∫⁻ x in D, ‖‖gradient η x‖ * ‖gradient F x‖‖ₑ := lintegral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    _ < ∞ := hasFiniteIntegral_iff_eNorm.mp hη_grad_int.2

private theorem locallyIntegrableOn_inner_gradient {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : HasWeakFDerivOn volume ⟨D, hD⟩ F (fderiv ℝ F))
    (e : EuclideanSpace ℝ (Fin n)) :
    LocallyIntegrableOn (fun x ↦ ⟪gradient F x, e⟫_ℝ) D volume :=
  ((ContinuousLinearMap.apply ℝ ℝ e).locallyIntegrableOn_comp
    hF.locallyIntegrableOn_deriv).congr (.of_forall fun _ ↦ by
    simp [gradient, InnerProductSpace.toDual_symm_apply])

/-- Directional integration by parts on `ℝ^n` against the directional derivative `⟪∇F, e⟫` of an
extended-real convex potential `φ`, with characterization of the equality case via
`HasWeakLineDerivOn`. -/
theorem alexandrov_directional_ibp
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ x, φ x ≠ ⊥)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : ∀ᵐ x : EuclideanSpace ℝ (Fin n), φ x ≠ ⊤ →
      (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
        ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x',
          ‖y' - gradient (fun z ↦ (φ z).toReal) x - H x (x' - x)‖ ≤ ε * ‖x' - x‖)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)}
    {q : ℝ} (hq : 1 ≤ q)
    (hv_meas : AEStronglyMeasurable v volume)
    (hv_int : Integrable (fun x ↦ |v x| ^ q)) (hDv_int : Integrable Dv)
    (hw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖wseq k x - v x‖ₑ ^ q)
      atTop (𝓝 0))
    (hDw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) x - Dv x‖ₑ) atTop (𝓝 0))
    (hv_nonneg : 0 ≤ᵐ[volume] v)
    (hv_zero_compl : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      x ∉ interior {z | φ z ≠ ⊤} → v x = 0)
    (hDvF_int : IntegrableOn (fun x ↦ ‖Dv x‖ * ‖gradient (fun z ↦ (φ z).toReal) x‖)
      (interior {z | φ z ≠ ⊤}))
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    let D := interior {z : EuclideanSpace ℝ (Fin n) | φ z ≠ ⊤}
    let F := fun z : EuclideanSpace ℝ (Fin n) ↦ (φ z).toReal
    IntegrableOn (fun x ↦ v x * ⟪H x e, e⟫_ℝ) D ∧
    (∫ x in D, v x * ⟪H x e, e⟫_ℝ ≤ -∫ x in D, ⟪Dv x, e⟫_ℝ * ⟪gradient F x, e⟫_ℝ) ∧
    ((∫ x in D, v x * ⟪H x e, e⟫_ℝ = -∫ x in D, ⟪Dv x, e⟫_ℝ * ⟪gradient F x, e⟫_ℝ) →
      (∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ wy : ℝ → ℝ, Continuous wy →
        ((fun t ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e)) =ᵐ[volume] wy) →
        ∀ t, (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D → 0 < wy t) →
      HasWeakLineDerivOn volume ⟨D, isOpen_interior⟩
        (fun x ↦ ⟪gradient F x, e⟫_ℝ) (fun x ↦ ⟪H x e, e⟫_ℝ) e) := by
  intro D F
  have hD_open : IsOpen D := isOpen_interior
  have hD_conv : Convex ℝ D := (convex_setOf_ne_top hconv).interior
  have hF_lip : LocallyLipschitzOn D F :=
    ((convexOn_toReal hconv hbot).subset interior_subset hD_conv).locallyLipschitzOn hD_open
  have hL := measurePreserving_orthogonalLineEquiv e he
  have hH_loc := locallyIntegrableOn_alexandrov_quadratic hconv hbot hH e he
  have hF_weak : HasWeakFDerivOn volume ⟨D, hD_open⟩ F (fderiv ℝ F) := hF_lip.hasWeakFDerivOn_fderiv
  have hgrad_loc := locallyIntegrableOn_inner_gradient hD_open hF_weak e
  obtain ⟨_, hmono, hae_alex, hae_line_alex⟩ := ae_alexandrov_slice_properties hconv hbot hH e he
  set gR : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    derivWithin (fun s : ℝ ↦ F (x + (s - ⟪e, x⟫_ℝ) • e)) (Ioi ⟪e, x⟫_ℝ) ⟪e, x⟫_ℝ
  have hgR_meas : AEStronglyMeasurable gR (volume.restrict D) :=
    hgrad_loc.aestronglyMeasurable.congr (by
      filter_upwards [ae_restrict_of_ae hae_alex, ae_restrict_mem hD_open.measurableSet]
        with x hx hxD; exact (hx hxD).1.symm)
  have hDvF_dir_int := integrableOn_inner_mul_inner_gradient hDv_int.aestronglyMeasurable.restrict
    hF_weak.locallyIntegrableOn_deriv.aestronglyMeasurable hDvF_int e he
  have hslice_ae := exists_ae_line_continuous_weakDeriv hq hv_meas hv_int hDv_int hw_lim hDw_lim
    hv_nonneg hD_conv hv_zero_compl e he
  have hcombined : ∀ᵐ y : (ℝ ∙ e)ᗮ,
      let Iy := {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}
      IntegrableOn (fun t : ℝ ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e) *
        ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ) Iy ∧
      (∫ t in Iy, v ((y : EuclideanSpace ℝ (Fin n)) + t • e) *
          ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ ≤
        -∫ t in Iy, ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ *
          ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ) ∧
      ((∫ t in Iy, v ((y : EuclideanSpace ℝ (Fin n)) + t • e) *
            ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ =
          -∫ t in Iy, ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ *
            ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ) →
        (∀ wy : ℝ → ℝ, Continuous wy →
          ((fun t ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e)) =ᵐ[volume] wy) →
          ∀ t ∈ Iy, 0 < wy t) →
        HasWeakLineDerivOn volume ⟨Iy, isOpen_lineSection hD_open e y⟩
          (fun t ↦ ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ)
          (fun t ↦ ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ) 1) := by
    filter_upwards [hae_line_alex, ae_integrableOn_lineSection hD_open hDvF_int e he, hslice_ae,
      ae_aestronglyMeasurable_lineSection hD_open hgR_meas e he]
      with y hy_alex hy_int hwy_ex hy_meas
    intro Iy
    obtain ⟨wy, hwy_cont, hwy_nn, hwy_compl, hwy_top, hwy_bot, _, hwy'_int, hwy_ae,
      hwy_weak⟩ := hwy_ex
    have hIy_open : IsOpen Iy := isOpen_lineSection hD_open e y
    set hy_fn : ℝ → ℝ := fun s ↦ gR ((y : EuclideanSpace ℝ (Fin n)) + s • e)
    have hwy'hy_int : IntegrableOn
        (fun t ↦ ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ * hy_fn t) Iy := by
      refine Integrable.mono' hy_int (hwy'_int.aestronglyMeasurable.restrict.mul hy_meas) ?_
      filter_upwards [ae_restrict_of_ae hy_alex, ae_restrict_mem hIy_open.measurableSet]
        with t ht htIy
      rw [Real.norm_eq_abs, abs_mul]; dsimp only [hy_fn]; rw [(ht htIy).1]
      exact mul_le_mul (by simpa [he] using abs_real_inner_le_norm (Dv (_ + t • e)) e)
        (by simpa [he] using abs_real_inner_le_norm (gradient F (_ + t • e)) e)
        (abs_nonneg _) (norm_nonneg _)
    have hibp := monotoneOn_ibp_open_convex hIy_open (convex_lineSection hD_conv e y) (hmono y)
      hwy_weak hwy'_int hwy_cont hwy_nn hwy_compl hwy_top hwy_bot hwy'hy_int
    have hae_lhs : (fun t ↦ wy t * deriv hy_fn t) =ᵐ[volume.restrict Iy]
        fun t ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • e) *
          ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ := by
      filter_upwards [ae_restrict_of_ae hwy_ae, ae_restrict_of_ae hy_alex,
        ae_restrict_mem hIy_open.measurableSet] with t hvt ht htIy
      rw [← hvt, (ht htIy).2.1.deriv]
    have hae_rhs : (fun t ↦ ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ * hy_fn t)
        =ᵐ[volume.restrict Iy]
        fun t ↦ ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ *
          ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ := by
      filter_upwards [ae_restrict_of_ae hy_alex, ae_restrict_mem hIy_open.measurableSet]
        with t ht htIy
      dsimp only [hy_fn]; rw [(ht htIy).1]
    refine ⟨hibp.1.congr_fun_ae hae_lhs, ?_, fun heq_line hpos_wy ↦ ?_⟩
    · rw [← integral_congr_ae hae_lhs, ← integral_congr_ae hae_rhs]; exact hibp.2.1
    · have heq_ibp : ∫ t in Iy, wy t * deriv hy_fn t =
          -∫ t in Iy, ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ * hy_fn t := by
        rw [integral_congr_ae hae_lhs, integral_congr_ae hae_rhs]; exact heq_line
      refine ((hibp.2.2 heq_ibp (hpos_wy wy hwy_cont hwy_ae)).congr_ae ?_).congr_ae_deriv ?_ <;>
        (filter_upwards [ae_restrict_of_ae hy_alex, ae_restrict_mem hIy_open.measurableSet]
          with t ht htIy; first | exact (ht htIy).1 | exact (ht htIy).2.1.deriv)
  have hvH_meas : AEStronglyMeasurable (fun x ↦ v x * ⟪H x e, e⟫_ℝ) (volume.restrict D) :=
    hv_meas.restrict.mul hH_loc.aestronglyMeasurable
  have hvH_nn_ae : 0 ≤ᵐ[volume.restrict D] fun x ↦ v x * ⟪H x e, e⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae hv_nonneg, ae_restrict_of_ae hae_alex,
      ae_restrict_mem hD_open.measurableSet] with x hvx hx hxD
    exact mul_nonneg hvx (hx hxD).2.2
  obtain ⟨hRHS_fubini_pos, hRHS_y_int⟩ :=
    setIntegral_eq_integral_lineSection hD_open hDvF_dir_int e he
  have hRHS_fubini : -∫ x in D, ⟪Dv x, e⟫_ℝ * ⟪gradient F x, e⟫_ℝ =
      ∫ y : (ℝ ∙ e)ᗮ, -∫ t in {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D},
        ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ *
          ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ := by
    rw [hRHS_fubini_pos, ← integral_neg]
  have hRHS_y_int' := hRHS_y_int.neg
  have hvH_int : IntegrableOn (fun x ↦ v x * ⟪H x e, e⟫_ℝ) D := by
    refine ⟨hvH_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have heq_lint : ∫⁻ x in D, ‖v x * ⟪H x e, e⟫_ℝ‖ₑ =
        ∫⁻ x, D.indicator (fun x ↦ ENNReal.ofReal (v x * ⟪H x e, e⟫_ℝ)) x := by
      rw [lintegral_indicator hD_open.measurableSet]
      refine lintegral_congr_ae (hvH_nn_ae.mono fun x hx ↦ ?_)
      dsimp only; rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hx]
    have hmeas_ind : AEMeasurable
        (D.indicator fun x ↦ ENNReal.ofReal (v x * ⟪H x e, e⟫_ℝ)) volume :=
      (aemeasurable_indicator_iff hD_open.measurableSet).mpr hvH_meas.aemeasurable.ennreal_ofReal
    rw [heq_lint, lintegral_eq_lintegral_lintegral_line e he hmeas_ind]
    have hbound_y : ∀ᵐ y : (ℝ ∙ e)ᗮ,
        ∫⁻ t : ℝ, D.indicator (fun x ↦ ENNReal.ofReal (v x * ⟪H x e, e⟫_ℝ))
          ((y : EuclideanSpace ℝ (Fin n)) + t • e) ≤
        ENNReal.ofReal (‖-∫ t in {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D},
          ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ *
            ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ‖) := by
      filter_upwards [hcombined, Measure.ae_ae_of_ae_prod (hL.quasiMeasurePreserving.ae hv_nonneg),
        hae_line_alex] with y hy hv_y hH_y
      set Iy := {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}
      have hnn_line : 0 ≤ᵐ[volume.restrict Iy] fun t : ℝ ↦
          v ((y : EuclideanSpace ℝ (Fin n)) + t • e) *
            ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ := by
        filter_upwards [ae_restrict_of_ae hv_y, ae_restrict_of_ae hH_y,
          ae_restrict_mem (isOpen_lineSection hD_open e y).measurableSet] with t hvt hHt htIy
        simp only [Pi.zero_apply, orthogonalLineEquiv_apply] at hvt
        exact mul_nonneg hvt (hHt htIy).2.2
      rw [lintegral_indicator_ofReal_lineSection hD_open e y hy.1 hnn_line]
      exact ENNReal.ofReal_le_ofReal
        (hy.2.1.trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm))
    refine (lintegral_mono_ae hbound_y).trans_lt ?_
    simpa only [Pi.neg_apply, ofReal_norm] using hasFiniteIntegral_iff_eNorm.mp hRHS_y_int'.2
  obtain ⟨hLHS_fubini, hLHS_y_int⟩ := setIntegral_eq_integral_lineSection hD_open hvH_int e he
  have hmain_le : ∫ x in D, v x * ⟪H x e, e⟫_ℝ ≤
      -∫ x in D, ⟪Dv x, e⟫_ℝ * ⟪gradient F x, e⟫_ℝ := by
    rw [hLHS_fubini, hRHS_fubini]
    exact integral_mono_ae hLHS_y_int hRHS_y_int' (hcombined.mono fun _ hy ↦ hy.2.1)
  refine ⟨hvH_int, hmain_le, fun heq_main hpos_all ↦ ?_⟩
  have hae_eq_y : (fun y : (ℝ ∙ e)ᗮ ↦
      ∫ t in {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D},
        v ((y : EuclideanSpace ℝ (Fin n)) + t • e) *
          ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ) =ᵐ[volume]
      fun y : (ℝ ∙ e)ᗮ ↦ -∫ t in {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D},
        ⟪Dv ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ *
          ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ := by
    rw [hLHS_fubini, hRHS_fubini] at heq_main
    exact (integral_eq_iff_of_ae_le hLHS_y_int hRHS_y_int'
      (hcombined.mono fun _ hy ↦ hy.2.1)).mp heq_main
  have hae_weak_y : ∀ᵐ y : (ℝ ∙ e)ᗮ,
      HasWeakLineDerivOn volume
        ⟨{t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}, isOpen_lineSection hD_open e y⟩
        (fun t ↦ ⟪gradient F ((y : EuclideanSpace ℝ (Fin n)) + t • e), e⟫_ℝ)
        (fun t ↦ ⟪H ((y : EuclideanSpace ℝ (Fin n)) + t • e) e, e⟫_ℝ) 1 := by
    filter_upwards [hcombined, hae_eq_y, hpos_all] with y hy heq_y hpos_y
    exact hy.2.2 heq_y hpos_y
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hgrad_loc, hH_loc, fun ψ ↦ ?_⟩
  have hemb := (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding
  have hint1 : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalLineEquiv e he p) e •
        ⟪gradient F (orthogonalLineEquiv e he p), e⟫_ℝ) (volume.prod volume) := by
    simpa only [Function.comp_def] using hL.integrable_comp_of_integrable
      (integrable_lineDeriv_smul_of_locallyIntegrableOn hgrad_loc ψ e)
  have hint2 : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalLineEquiv e he p) •
        ⟪H (orthogonalLineEquiv e he p) e, e⟫_ℝ) (volume.prod volume) := by
    simpa only [Function.comp_def] using
      hL.integrable_comp_of_integrable (ψ.integrable_smul hH_loc)
  rw [← hL.integral_comp hemb (fun x ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e •
      ⟪gradient F x, e⟫_ℝ),
    ← hL.integral_comp hemb (fun x ↦ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x • ⟪H x e, e⟫_ℝ),
    integral_prod _ hint1, integral_prod _ hint2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hae_weak_y] with y hy_weak
  simp only [orthogonalLineEquiv_apply]
  set Iy : Set ℝ := {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈ D}
  have hline_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ (y : EuclideanSpace ℝ (Fin n)) + t • e) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  let ψy : 𝓓(⟨Iy, isOpen_lineSection hD_open e y⟩, ℝ) :=
    ⟨fun t ↦ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ((y : EuclideanSpace ℝ (Fin n)) + t • e),
      ψ.contDiff.comp hline_smooth,
      hasCompactSupport_lineSection ψ.hasCompactSupport e he y,
      (tsupport_comp_subset_preimage (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
        hline_smooth.continuous).trans fun _ ht ↦ ψ.tsupport_subset ht⟩
  have hψy_coe : (ψy : ℝ → ℝ) = fun t ↦
      (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ((y : EuclideanSpace ℝ (Fin n)) + t • e) := rfl
  have hderiv_ψy : ∀ t : ℝ, lineDeriv ℝ (ψy : ℝ → ℝ) t 1 =
      lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
        ((y : EuclideanSpace ℝ (Fin n)) + t • e) e := fun t ↦ by
    have hd1 := (ψ.contDiff.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable
      one_ne_zero ((y : EuclideanSpace ℝ (Fin n)) + t • e)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (y : EuclideanSpace ℝ (Fin n)) + s • e) e t := by
      simpa using (hasDerivAt_id t).smul_const e |>.const_add (y : EuclideanSpace ℝ (Fin n))
    have hd_comp : HasDerivAt (ψy : ℝ → ℝ)
        (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
          ((y : EuclideanSpace ℝ (Fin n)) + t • e) e) t := by
      rw [hψy_coe]; exact hd1.hasFDerivAt.comp_hasDerivAt t hd2
    rw [hd1.lineDeriv_eq_fderiv]
    exact (hasLineDerivAt_one_of_hasDerivAt hd_comp).lineDeriv
  have h := hy_weak.integral_lineDeriv_smul_eq_neg_integral_smul ψy
  simp_rw [hderiv_ψy, hψy_coe] at h; exact h

/-- **Alexandrov trace integration by parts on `ℝ^n`** with characterization of the equality case
in an arbitrary orthonormal basis `b`. -/
theorem alexandrov_trace_ibp
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ x, φ x ≠ ⊥)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : ∀ᵐ x : EuclideanSpace ℝ (Fin n), φ x ≠ ⊤ →
      (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
        ∀ y' ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ x',
          ‖y' - gradient (fun z ↦ (φ z).toReal) x - H x (x' - x)‖ ≤ ε * ‖x' - x‖)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)}
    {q : ℝ} (hq : 1 ≤ q)
    (hv_meas : AEStronglyMeasurable v volume)
    (hv_int : Integrable (fun x ↦ |v x| ^ q)) (hDv_int : Integrable Dv)
    (hw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖wseq k x - v x‖ₑ ^ q)
      atTop (𝓝 0))
    (hDw_lim : Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) x - Dv x‖ₑ) atTop (𝓝 0))
    (hv_nonneg : 0 ≤ᵐ[volume] v)
    (hv_zero_compl : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      x ∉ interior {z | φ z ≠ ⊤} → v x = 0)
    (hDvF_int : IntegrableOn (fun x ↦ ‖Dv x‖ * ‖gradient (fun z ↦ (φ z).toReal) x‖)
      (interior {z | φ z ≠ ⊤}))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    let D := interior {z : EuclideanSpace ℝ (Fin n) | φ z ≠ ⊤}
    let F := fun z : EuclideanSpace ℝ (Fin n) ↦ (φ z).toReal
    IntegrableOn (fun x ↦ v x *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap) D ∧
    (∫ x in D, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap ≤
      -∫ x in D, ⟪Dv x, gradient F x⟫_ℝ) ∧
    ((∫ x in D, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap =
        -∫ x in D, ⟪Dv x, gradient F x⟫_ℝ) →
      (∀ i : Fin n, ∀ᵐ y : (ℝ ∙ b i)ᗮ, ∀ wy : ℝ → ℝ, Continuous wy →
        ((fun t ↦ v ((y : EuclideanSpace ℝ (Fin n)) + t • b i)) =ᵐ[volume] wy) →
        ∀ t, (y : EuclideanSpace ℝ (Fin n)) + t • b i ∈ D → 0 < wy t) →
      ∀ i : Fin n, HasWeakLineDerivOn volume ⟨D, isOpen_interior⟩
        (fun x ↦ ⟪gradient F x, b i⟫_ℝ) (fun x ↦ ⟪H x (b i), b i⟫_ℝ) (b i)) := by
  intro D F
  have hdir := fun i : Fin n ↦
    alexandrov_directional_ibp hconv hbot hH hq hv_meas hv_int hDv_int hw_lim hDw_lim hv_nonneg
      hv_zero_compl hDvF_int (b i) (b.orthonormal.1 i)
  have htr_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap =
        ∑ i : Fin n, ⟪H x (b i), b i⟫_ℝ := fun x ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis (H x).toLinearMap, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.repr_apply_apply, real_inner_comm]
  have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin n), ⟪Dv x, gradient F x⟫_ℝ =
      ∑ i : Fin n, ⟪Dv x, b i⟫_ℝ * ⟪gradient F x, b i⟫_ℝ := fun x ↦
    (b.sum_inner_mul_inner (Dv x) (gradient F x)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) (gradient F x)])
  have hvtr_eq : (fun x ↦ v x *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap) =
      fun x ↦ ∑ i : Fin n, v x * ⟪H x (b i), b i⟫_ℝ := funext fun x ↦ by
    rw [htr_eq x, Finset.mul_sum]
  have hF_weak : HasWeakFDerivOn volume ⟨D, isOpen_interior⟩ F (fderiv ℝ F) :=
    (((convexOn_toReal hconv hbot).subset interior_subset
      (convex_setOf_ne_top hconv).interior).locallyLipschitzOn
      isOpen_interior).hasWeakFDerivOn_fderiv
  have hsum_lhs : ∫ x in D, v x *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (H x).toLinearMap =
      ∑ i : Fin n, ∫ x in D, v x * ⟪H x (b i), b i⟫_ℝ := by
    rw [hvtr_eq, integral_finsetSum _ fun i _ ↦ (hdir i).1]
  have hsum_rhs : -∫ x in D, ⟪Dv x, gradient F x⟫_ℝ =
      ∑ i : Fin n, -∫ x in D, ⟪Dv x, b i⟫_ℝ * ⟪gradient F x, b i⟫_ℝ := by
    rw [funext hinner_eq, integral_finsetSum _ fun i _ ↦
      integrableOn_inner_mul_inner_gradient (D := D) hDv_int.aestronglyMeasurable.restrict
        hF_weak.locallyIntegrableOn_deriv.aestronglyMeasurable hDvF_int (b i) (b.orthonormal.1 i),
      Finset.sum_neg_distrib]
  refine ⟨hvtr_eq ▸ integrable_finsetSum _ fun i _ ↦ (hdir i).1,
    hsum_lhs ▸ hsum_rhs ▸ Finset.sum_le_sum fun i _ ↦ (hdir i).2.1, fun heq_tr hpos_all i ↦ ?_⟩
  rw [hsum_lhs, hsum_rhs] at heq_tr
  exact (hdir i).2.2
    ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ (hdir j).2.1).mp heq_tr i (Finset.mem_univ i))
    (hpos_all i)

end AlexandrovSliceIBP

/-! ### 3. Full-measure open convex domains and homothetic Hessian rigidity -/

section HomotheticRigidity

/-- A nonempty open convex subset of a real normed space whose complement has zero additive Haar
measure must be `univ`. -/
theorem eq_univ_of_convex_isOpen_volume_compl_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {D : Set E} (hD_conv : Convex ℝ D) (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hD_compl : volume Dᶜ = 0) :
    D = univ := by
  by_contra hne_univ
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, x₀ ∉ D := not_forall.mp fun hall ↦ hne_univ (eq_univ_of_forall hall)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hD_conv hD_open hx₀
  obtain ⟨a₀, ha₀⟩ := hD_ne
  have hf_ne : f ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) (hf a₀ ha₀)
  obtain ⟨w, hw⟩ : ∃ w : E, f w ≠ 0 := by
    by_contra hall; push Not at hall; exact hf_ne (ContinuousLinearMap.ext hall)
  set v : E := if 0 < f w then w else -w
  have hfv : 0 < f v := by
    dsimp only [v]; split_ifs with hpos
    · exact hpos
    · rw [map_neg, neg_pos]; exact lt_of_le_of_ne (not_lt.mp hpos) hw
  have hU_open : IsOpen {x : E | f x₀ < f x} := isOpen_lt continuous_const f.continuous
  have hU_ne : {x : E | f x₀ < f x}.Nonempty :=
    ⟨x₀ + v, by change f x₀ < f (x₀ + v); rw [map_add]; linarith⟩
  have hU_sub : {x : E | f x₀ < f x} ⊆ Dᶜ := fun x (hx : f x₀ < f x) hxD ↦ lt_asymm hx (hf x hxD)
  exact ((hU_open.measure_pos volume hU_ne).trans_le (measure_mono hU_sub)).ne' hD_compl

/-- **Rigidity of homothetic Alexandrov Hessians (`n ≥ 2`)**: if `φ` is an extended-real convex
potential on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) with nonempty interior effective domain `D`, and
there is a locally integrable scalar function `lam` on `D` such that for every unit vector `e`,
`⟪∇F, e⟫` has weak directional derivative `lam` along `e` on `D`, then `lam` is almost everywhere
equal to a constant `λ₀` on `D` and `∇F(x) = λ₀ • x + b` almost everywhere on `D`. -/
theorem exists_affine_ae_eq_gradient_of_hessian_eq_smul_id
    {n : ℕ} (hn : 2 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hbot : ∀ x, φ x ≠ ⊥)
    (hD_ne : (interior {x : EuclideanSpace ℝ (Fin n) | φ x ≠ ⊤}).Nonempty)
    {lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam_weak : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      HasWeakLineDerivOn volume ⟨interior {x | φ x ≠ ⊤}, isOpen_interior⟩
        (fun x ↦ ⟪gradient (fun z ↦ (φ z).toReal) x, e⟫_ℝ) lam e) :
    ∃ (lam₀ : ℝ) (b : EuclideanSpace ℝ (Fin n)),
      lam =ᵐ[volume.restrict (interior {x | φ x ≠ ⊤})] (fun _ ↦ lam₀) ∧
      gradient (fun z ↦ (φ z).toReal) =ᵐ[volume.restrict (interior {x | φ x ≠ ⊤})]
        fun x ↦ lam₀ • x + b := by
  set D : Set (EuclideanSpace ℝ (Fin n)) := interior {x | φ x ≠ ⊤}
  set Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨D, isOpen_interior⟩
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (φ z).toReal
  have hD_conv : Convex ℝ D := (convex_setOf_ne_top hconv).interior
  have hF_weak : HasWeakFDerivOn volume Ω F (fderiv ℝ F) :=
    (((convexOn_toReal hconv hbot).subset interior_subset hD_conv).locallyLipschitzOn
      isOpen_interior).hasWeakFDerivOn_fderiv
  have hF_line : ∀ v : EuclideanSpace ℝ (Fin n),
      HasWeakLineDerivOn volume Ω F (fun x ↦ ⟪gradient F x, v⟫_ℝ) v := fun v ↦
    (hF_weak.hasWeakLineDerivOn v).congr_ae_deriv
      (.of_forall fun _ ↦ by simp [gradient, InnerProductSpace.toDual_symm_apply])
  set e := EuclideanSpace.basisFun (Fin n) ℝ
  have hmixed_zero : ∀ i j : Fin n, i ≠ j →
      HasWeakLineDerivOn volume Ω (fun x ↦ ⟪gradient F x, e i⟫_ℝ) 0 (e j) := fun i j hij ↦ by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    set c : ℝ := (Real.sqrt 2)⁻¹
    set ePlus : EuclideanSpace ℝ (Fin n) := c • (e i + e j)
    set eMinus : EuclideanSpace ℝ (Fin n) := c • (e i - e j)
    have hnorm_unit : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ^ 2 = 2 → ‖c • u‖ = 1 := fun u hu ↦ by
      rw [norm_smul, ← Real.sqrt_sq (norm_nonneg u), hu, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqrt_pos), inv_mul_cancel₀ hsqrt_pos.ne']
    have hnorm_plus : ‖ePlus‖ = 1 := hnorm_unit _ (by
      rw [norm_add_sq_real, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hij]; norm_num)
    have hnorm_minus : ‖eMinus‖ = 1 := hnorm_unit _ (by
      rw [norm_sub_sq_real, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hij]; norm_num)
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, (hF_line (e i)).locallyIntegrableOn_deriv,
        locallyIntegrableOn_const 0, fun ψ ↦ ?_⟩
    simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero]
    have hp1 := (hlam_weak ePlus hnorm_plus).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hm1 := (hlam_weak eMinus hnorm_minus).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hF_p := (hF_line ePlus).integral_lineDeriv_smul_eq_neg_integral_smul
      (∂_{ePlus} ψ : 𝓓(Ω, ℝ))
    have hF_m := (hF_line eMinus).integral_lineDeriv_smul_eq_neg_integral_smul
      (∂_{eMinus} ψ : 𝓓(Ω, ℝ))
    simp only [TestFunction.lineDerivOp_apply] at hF_p hF_m
    have h2nd_id : ∀ x : EuclideanSpace ℝ (Fin n),
        lineDeriv ℝ ((∂_{ePlus} ψ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x ePlus -
          lineDeriv ℝ ((∂_{eMinus} ψ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x eMinus =
          lineDeriv ℝ ((∂_{e i} ψ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x (e j) +
            lineDeriv ℝ ((∂_{e j} ψ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x (e i) :=
      fun x ↦ by
      have hd : DifferentiableAt ℝ (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)) x :=
        (ψ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
      simp_rw [show ∀ v : EuclideanSpace ℝ (Fin n),
          ((∂_{v} ψ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) =
            fun y ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y v from
        fun v ↦ funext fun y ↦ TestFunction.lineDerivOp_apply ψ v y]
      rw [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv ψ le_top ePlus ePlus x,
        TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv ψ le_top eMinus eMinus x,
        TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv ψ le_top (e i) (e j) x,
        TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv ψ le_top (e j) (e i) x]
      simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
        ContinuousLinearMap.comp_zero, add_apply, zero_apply, ContinuousLinearMap.flip_apply]
      set B := fderiv ℝ (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)) x
      have hc2 : c * c = 2⁻¹ := by dsimp only [c]; rw [← mul_inv, Real.mul_self_sqrt two_pos.le]
      simp only [ePlus, eMinus, map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply,
        smul_eq_mul]
      linear_combination 2 * (B (e i) (e j) + B (e j) (e i)) * hc2
    have hsub_zero : ∫ x,
        (lineDeriv ℝ ((∂_{ePlus} ψ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x ePlus -
          lineDeriv ℝ ((∂_{eMinus} ψ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x eMinus) •
          F x = 0 := by
      simp_rw [sub_smul]
      rw [integral_sub
        (integrable_lineDeriv_smul_of_locallyIntegrableOn (hF_line ePlus).locallyIntegrableOn _ _)
        (integrable_lineDeriv_smul_of_locallyIntegrableOn (hF_line eMinus).locallyIntegrableOn _ _)]
      linarith
    have htwo_ji : ∫ x, (2 : ℝ) *
        (lineDeriv ℝ ((∂_{e j} ψ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x (e i) • F x) =
        0 := by
      rw [← hsub_zero]; congr 1 with x
      rw [h2nd_id x, TestFunction.lineDeriv_lineDerivOp_comm ψ (e i) (e j) x]
      simp only [smul_eq_mul]; ring
    rw [integral_const_mul, mul_eq_zero] at htwo_ji
    have hF_ji := (hF_line (e i)).integral_lineDeriv_smul_eq_neg_integral_smul
      (∂_{e j} ψ : 𝓓(Ω, ℝ))
    rw [htwo_ji.resolve_left two_ne_zero] at hF_ji
    simp only [TestFunction.lineDerivOp_apply] at hF_ji
    linarith
  have hlam_zero_dir : ∀ j : Fin n, HasWeakLineDerivOn volume Ω lam 0 (e j) := fun j ↦ by
    obtain ⟨i, hij⟩ : ∃ i : Fin n, i ≠ j := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by subst hj0; intro h; have := congrArg Fin.val h; simp at this⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hj0 h.symm⟩
    exact (hmixed_zero i j hij).comm hasWeakLineDerivOn_zero (hlam_weak (e i) (e.orthonormal.1 i))
  have hlam_fderiv : HasWeakFDerivOn (μ := volume) Ω lam 0 := by
    refine e.toBasis.hasWeakFDerivOn_of_forall (μ := volume)
      (hlam_zero_dir ⟨0, by omega⟩).locallyIntegrableOn fun j ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, Pi.zero_apply, zero_apply]
    exact hlam_zero_dir j
  obtain ⟨glam, _, hlam_ae, hglam_deriv⟩ :=
    hlam_fderiv.exists_contDiffOn_one_ae_eq continuousOn_const
  obtain ⟨x₀, hx₀D⟩ := hD_ne
  have hconst_of_fderiv_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {g : EuclideanSpace ℝ (Fin n) → W} (hg : ∀ y ∈ D, HasFDerivAt g (0 : _ →L[ℝ] W) y) :
      ∀ x ∈ D, g x = g x₀ := fun x hxD ↦ by
    refine hD_conv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy ↦ (hg y hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ ?_) hxD hx₀D
    rw [fderivWithin_eq_fderiv (𝕜 := ℝ)
      (isOpen_interior.uniqueDiffWithinAt hy) (hg y hy).differentiableAt, (hg y hy).fderiv]
  set lam₀ : ℝ := glam x₀
  have hlam_const_ae : lam =ᵐ[volume.restrict D] fun _ ↦ lam₀ := by
    filter_upwards [hlam_ae, ae_restrict_mem isOpen_interior.measurableSet] with x hx hxD
    rw [hx, hconst_of_fderiv_zero (g := glam)
      (fun y hy ↦ by simpa only [Pi.zero_apply] using hglam_deriv y hy) x hxD]
  have hgrad_coord_weak : ∀ i j : Fin n,
      HasWeakLineDerivOn volume Ω (fun x ↦ e.toBasis.coord i (gradient F x))
        (fun _ ↦ e.toBasis.coord i
          ((lam₀ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (e j))) (e j) := by
    intro i j
    have h1 : (fun x ↦ e.toBasis.coord i (gradient F x)) = fun x ↦ ⟪gradient F x, e i⟫_ℝ := by
      ext x; rw [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, real_inner_comm]
    rw [h1]
    by_cases hij : i = j
    · subst hij
      convert (hlam_weak (e i) (e.orthonormal.1 i)).congr_ae_deriv hlam_const_ae using 1
      ext _; simp [Module.Basis.coord_apply]
    · convert hmixed_zero i j hij using 1
      ext _; simp [Module.Basis.coord_apply, hij]
  have hgrad_fderiv : HasWeakFDerivOn (μ := volume) Ω (gradient F)
      (fun _ ↦ lam₀ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
    refine e.toBasis.hasWeakFDerivOn_of_forall (μ := volume)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        |>.toContinuousLinearEquiv.toContinuousLinearMap.locallyIntegrableOn_comp
        hF_weak.locallyIntegrableOn_deriv) fun j ↦ ?_
    rw [hasWeakLineDerivOn_iff_coordinates e.toBasis]
    intro i; simpa only [OrthonormalBasis.coe_toBasis] using hgrad_coord_weak i j
  obtain ⟨G, _, hG_ae, hG_deriv⟩ := hgrad_fderiv.exists_contDiffOn_one_ae_eq continuousOn_const
  set b : EuclideanSpace ℝ (Fin n) := G x₀ - lam₀ • x₀
  have hG_affine : ∀ x ∈ D, G x - lam₀ • x = b :=
    hconst_of_fderiv_zero (g := fun x ↦ G x - lam₀ • x) fun y hy ↦
      ((hG_deriv y hy).sub
        ((hasFDerivAt_id y : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x) _ y).const_smul
          lam₀)).congr_fderiv
        (sub_self (lam₀ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))
  refine ⟨lam₀, b, hlam_const_ae, ?_⟩
  filter_upwards [hG_ae, ae_restrict_mem isOpen_interior.measurableSet] with x hx hxD
  rw [hx, ← sub_eq_iff_eq_add', hG_affine x hxD]

end HomotheticRigidity

end TauCeti
