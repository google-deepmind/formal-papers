module

public import PaperLib.Analysis.Nevanlinna.MeromorphicSMT
public import PaperLib.Analysis.Nevanlinna.WeightedDeficiency

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Hyperbolic Logarithmic Derivatives and Nevanlinna Rigidity Helpers

This module provides the auxiliary meromorphic functions, codiscrete integration rigidity lemmas,
and local pole/zero order estimates underlying Nevanlinna uniqueness theory on `ℂ`:

1. **Integration and logarithmic-derivative rigidity helpers**:
   `ValueDistribution.eventuallyEq_const_of_deriv_eventuallyEq_zero`,
   `ValueDistribution.eventuallyEq_mul_const_of_deriv_div_eq`, and
   `ValueDistribution.mobius_relation_of_hyperbolicDiff_eq_zero`.
2. **Auxiliary uniqueness functions and local order/pole/zero API**:
   `ValueDistribution.logDerivDiff` and `ValueDistribution.hyperbolicLogDerivDiff`, with
   meromorphy, `IsSmallError` proximity bounds, same-multiplicity cancellation, simple-`1` zero
   detection, simple-pole regularity, `poleMultiplicity ≤ 1` bounds, and the counting-function bound
   under CM sharing of `1`.

## Main declarations

* `ValueDistribution.eventuallyEq_const_of_deriv_eventuallyEq_zero`,
  `ValueDistribution.eventuallyEq_mul_const_of_deriv_div_eq`,
  `ValueDistribution.mobius_relation_of_hyperbolicDiff_eq_zero`
* `ValueDistribution.logDerivDiff`, `ValueDistribution.logDerivDiff_def`
* `ValueDistribution.hyperbolicLogDerivDiff`, `ValueDistribution.hyperbolicLogDerivDiff_def`
* `ValueDistribution.proximity_logDerivDiff_le_isSmallError`,
  `ValueDistribution.proximity_hyperbolicLogDerivDiff_le_isSmallError`
* `ValueDistribution.meromorphicOrderAt_logDerivDiff_nonneg_of_share_cm`
* `ValueDistribution.meromorphicOrderAt_hyperbolicLogDerivDiff_pos_of_simple_one`,
  `ValueDistribution.poleMultiplicity_hyperbolicLogDerivDiff_le_one`,
  `ValueDistribution.logCounting_hyperbolicLogDerivDiff_top_le`

## References

* Molla Basir Ahamed, *On uniqueness of two meromorphic functions sharing three sets with finite
  weights*, arXiv:2005.05780 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Function MeromorphicOn Metric Real Set Topology

namespace ValueDistribution

private lemma deriv_congr_codiscrete_u {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) :
    deriv f =ᶠ[codiscrete ℂ] deriv g := by
  rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at hfg ⊢
  intro z; have hz : f =ᶠ[𝓝[≠] z] g := hfg z; exact hz.nhdsNE_deriv

/-- A non-codiscretely-constant function `f` satisfies
`¬ ((fun z ↦ f z - c) =ᶠ[codiscrete ℂ] 0)`. -/
theorem not_eventuallyEq_codiscrete_zero_of_not_const {f : ℂ → ℂ}
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) :
    ¬ ((fun z ↦ f z - c) =ᶠ[codiscrete ℂ] 0) :=
  fun h0 ↦ hnf ⟨c, h0.mono fun _ hz ↦ sub_eq_zero.mp hz⟩

/-- A meromorphic function not codiscretely zero is codiscretely nonzero. -/
theorem ne_zero_codiscrete_of_not_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hn0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ htop ↦
    hn0 (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)

/-- A non-codiscretely-constant meromorphic function avoids any `c : ℂ` codiscretely. -/
theorem ne_const_codiscrete_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) : ∀ᶠ z in codiscrete ℂ, f z ≠ c :=
  (ne_zero_codiscrete_of_not_zero (hf.fun_sub (Meromorphic.const c))
    (not_eventuallyEq_codiscrete_zero_of_not_const hnf c)).mono fun _ h ↦ sub_ne_zero.mp h

private lemma meromorphic_const_mul {α : ℂ} {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (fun z ↦ α * f z) := (Meromorphic.const α).fun_mul hf

private lemma meromorphic_of_valueMultiplicity_coe_pos {f : ℂ → ℂ} {a z : ℂ}
    (ha : 0 < valueMultiplicity f (a : WithTop ℂ) z) : Meromorphic f := by
  by_contra hnf
  have hno : ¬ MeromorphicOn (fun w ↦ f w - a) univ := fun hm ↦ hnf <| by
    rw [show f = fun w ↦ (f w - a) + a from funext fun w ↦ by ring]
    exact Meromorphic.add (fun w ↦ hm w (mem_univ w)) (Meromorphic.const a)
  rw [valueMultiplicity_coe, divisor_eq_zero_of_not_meromorphicOn hno] at ha
  simp at ha

private lemma meromorphic_of_poleMultiplicity_pos {f : ℂ → ℂ} {z : ℂ}
    (hp : 0 < poleMultiplicity f z) : Meromorphic f := by
  by_contra hnf
  rw [poleMultiplicity_def, divisor_eq_zero_of_not_meromorphicOn
    (fun hm ↦ hnf fun w ↦ hm w (mem_univ w))] at hp
  simp at hp

/-- First Main Theorem constant `C ≥ 0` bounding `logCounting f a r ≤ characteristic f ⊤ r + C`
for `1 ≤ r`. -/
theorem exists_logCounting_le_characteristic_add_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (a : WithTop ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → logCounting f a r ≤ characteristic f ⊤ r + C := by
  cases a with
  | top =>
    refine ⟨0, le_rfl, fun r _ ↦ ?_⟩
    have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
    change logCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r + 0; linarith
  | coe a₀ =>
    let g : ℂ → ℂ := fun z ↦ f z - a₀
    have hg : Meromorphic g := hf.fun_sub (Meromorphic.const a₀)
    let C₁ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
    let C₂ := Real.posLog ‖a₀‖ + Real.log 2
    refine ⟨C₁ + C₂, add_nonneg ((abs_nonneg _).trans (le_max_left _ _))
      (add_nonneg Real.posLog_nonneg (Real.log_nonneg (by norm_num))), fun r _ ↦ ?_⟩
    have hinv : characteristic g⁻¹ ⊤ r ≤ characteristic g ⊤ r + C₁ := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hg (R := r))).1]
    have hsh : characteristic g ⊤ r ≤ characteristic f ⊤ r + C₂ := by
      have h1 := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a₀)
        (r := r) hf)).1
      linarith
    have hm : 0 ≤ proximity g⁻¹ ⊤ r := proximity_nonneg (f := g⁻¹) (a := ⊤) r
    have hN : logCounting f (a₀ : ℂ) r ≤ characteristic g⁻¹ ⊤ r := by
      rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]
      change logCounting g⁻¹ ⊤ r ≤ proximity g⁻¹ ⊤ r + logCounting g⁻¹ ⊤ r; linarith
    linarith

private lemma nf_at_ne_of_valueMultiplicity_zero {u : ℂ → ℂ} (hu : Meromorphic u) {z a : ℂ}
    (hu_nn : 0 ≤ meromorphicOrderAt u z) (ha0 : valueMultiplicity u (a : WithTop ℂ) z = 0)
    (hntop : meromorphicOrderAt (fun w ↦ u w - a) z ≠ ⊤) : toMeromorphicNFAt u z z ≠ a := by
  intro heq
  let u₀ := toMeromorphicNFAt u z
  have hu₀_an := (hu z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hu_nn
  have hsub_an : AnalyticAt ℂ (fun w ↦ u₀ w - a) z := hu₀_an.sub analyticAt_const
  have hceq : (fun w ↦ u w - a) =ᶠ[𝓝[≠] z] fun w ↦ u₀ w - a :=
    (hu z).eq_nhdsNE_toMeromorphicNFAt.mono fun w hw ↦ by dsimp [u₀]; simp [hw]
  have hpos := hsub_an.analyticOrderAt_ne_zero.mpr (sub_eq_zero.mpr heq)
  cases ho : analyticOrderAt (fun w ↦ u₀ w - a) z with
  | top =>
    exact hntop (by rw [meromorphicOrderAt_congr hceq, hsub_an.meromorphicOrderAt_eq, ho]; simp)
  | coe n =>
    rw [ho] at hpos; have hn : n ≠ 0 := by simpa using hpos
    rw [valueMultiplicity_coe,
      divisor_apply (hu.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z),
      meromorphicOrderAt_congr hceq, hsub_an.meromorphicOrderAt_eq, ho] at ha0
    simp only [ENat.map_natCast, WithTop.untop₀_coe] at ha0; omega

private lemma meromorphicOrderAt_nonneg_of_poleMultiplicity_zero {u : ℂ → ℂ} (hu : Meromorphic u)
    {z : ℂ} (hp : poleMultiplicity u z = 0) : 0 ≤ meromorphicOrderAt u z := by
  rw [poleMultiplicity_def, divisor_apply hu.meromorphicOn (mem_univ z)] at hp
  cases ho : meromorphicOrderAt u z with
  | top => exact le_top
  | coe n => rw [ho, WithTop.untop₀_coe] at hp; exact WithTop.coe_le_coe.mpr (by omega)

/-! ### Section 1: Integration and Logarithmic-Derivative Rigidity Helpers -/

section IntegrationHelpers

/-- If `f : ℂ → ℂ` is meromorphic and `deriv f =ᶠ[codiscrete ℂ] 0`, then `f` is codiscretely
constant. -/
theorem eventuallyEq_const_of_deriv_eventuallyEq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hd : deriv f =ᶠ[codiscrete ℂ] 0) : ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  let f₀ := toMeromorphicNFOn f univ
  have hf₀_eq : f =ᶠ[codiscrete ℂ] f₀ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
  have hd₀_0 : deriv f₀ =ᶠ[codiscrete ℂ] 0 := (deriv_congr_codiscrete_u hf₀_eq.symm).trans hd
  have hf₀_nn : ∀ w : ℂ, 0 ≤ meromorphicOrderAt f₀ w := fun w ↦ by
    by_contra! hneg; lift meromorphicOrderAt f₀ w to ℤ using hneg.ne_top with n hn
    have hn_neg : n < 0 := by simpa [← hn] using hneg
    have hd_ord := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hn.symm
    have hd_top : meromorphicOrderAt (deriv f₀) w = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hd₀_0 w)
    rw [hd_ord] at hd_top; exact WithTop.coe_ne_top hd_top
  have hf₀_an : AnalyticOnNhd ℂ f₀ univ := fun w _ ↦
    (meromorphicNFOn_toMeromorphicNFOn f univ
      (mem_univ w)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (hf₀_nn w)
  have hd₀_cont : Continuous (deriv f₀) :=
    continuous_iff_continuousAt.mpr fun w ↦ (hf₀_an w (mem_univ w)).deriv.continuousAt
  have hall0 : ∀ w : ℂ, deriv f₀ w = 0 := fun w ↦ by
    have hw : deriv f₀ =ᶠ[𝓝[≠] w] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hd₀_0 w
    exact tendsto_nhds_unique (hd₀_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hw.symm)
  exact ⟨f₀ 0, hf₀_eq.mono fun w hw ↦ hw.trans
    (is_const_of_deriv_eq_zero (fun u ↦ (hf₀_an u (mem_univ u)).differentiableAt) hall0 w 0)⟩

/-- If `f, g : ℂ → ℂ` are meromorphic, neither codiscretely zero, and have codiscretely equal
logarithmic derivatives `deriv f / f =ᶠ deriv g / g`, then `f =ᶠ c * g` for some `c ≠ 0`. -/
theorem eventuallyEq_mul_const_of_deriv_div_eq {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0))
    (hlog : (fun z ↦ deriv f z / f z) =ᶠ[codiscrete ℂ] fun z ↦ deriv g z / g z) :
    ∃ c : ℂ, c ≠ 0 ∧ f =ᶠ[codiscrete ℂ] fun z ↦ c * g z := by
  have hfz := ne_zero_codiscrete_of_not_zero hf hf0
  have hgz := ne_zero_codiscrete_of_not_zero hg hg0
  have hd0 : deriv (f / g) =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hf.meromorphicOn.analyticAt_mem_codiscreteWithin,
      hg.meromorphicOn.analyticAt_mem_codiscreteWithin, hfz, hgz, hlog] with z haf hag hfn hgn hlg
    change deriv (fun w ↦ f w / g w) z = 0
    rw [deriv_fun_div haf.differentiableAt hag.differentiableAt hgn]
    have hmul : deriv f z * g z = f z * deriv g z := by
      have h1 := congrArg (· * (f z * g z)) hlg
      field_simp [hfn, hgn] at h1; exact h1
    rw [hmul, sub_self, zero_div]
  obtain ⟨c, hc⟩ := eventuallyEq_const_of_deriv_eventuallyEq_zero (hf.div hg) hd0
  have hc_ne : c ≠ 0 := by
    rintro rfl; apply hf0
    filter_upwards [hc, hgz] with z hcz hgn; exact (div_eq_zero_iff.mp hcz).resolve_right hgn
  exact ⟨c, hc_ne, (hc.and hgz).mono fun z ⟨hcz, hgn⟩ ↦ (div_eq_iff hgn).mp hcz⟩

private lemma hyperbolicLogDeriv_eq_logDeriv_deriv_inv_sub_one {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hf1 : f z - 1 ≠ 0) (hdf : deriv f z ≠ 0) :
    iteratedDeriv 2 f z / deriv f z - 2 * deriv f z / (f z - 1) =
      deriv (deriv (fun w ↦ (f w - 1)⁻¹)) z / deriv (fun w ↦ (f w - 1)⁻¹) z := by
  let u : ℂ → ℂ := fun w ↦ (f w - 1)⁻¹
  have hdu_ev : deriv u =ᶠ[𝓝 z] fun w ↦ -deriv f w / (f w - 1) ^ 2 := by
    filter_upwards [hf.eventually_analyticAt.and
      ((hf.sub analyticAt_const).continuousAt.eventually_ne hf1)] with w ⟨hwf, hw1⟩
    have hsub : HasDerivAt (fun y ↦ f y - 1) (deriv f w) w := by
      simpa using hwf.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ))
    exact (hsub.fun_inv hw1).deriv
  have hd2u : deriv (deriv u) z =
      (-iteratedDeriv 2 f z * (f z - 1) ^ 2 + 2 * deriv f z ^ 2 * (f z - 1)) / (f z - 1) ^ 4 := by
    rw [hdu_ev.deriv_eq]
    have hd_f : HasDerivAt (fun w ↦ -deriv f w) (-iteratedDeriv 2 f z) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hf.deriv.differentiableAt.hasDerivAt.neg
    have hd_den : HasDerivAt (fun w ↦ (f w - 1) ^ 2) (2 * (f z - 1) * deriv f z) z := by
      convert (hf.differentiableAt.hasDerivAt.sub_const (1 : ℂ)).pow 2 using 1; ring
    rw [(hd_f.fun_div hd_den (pow_ne_zero 2 hf1)).deriv]; field_simp [hf1]; ring
  rw [hd2u, hdu_ev.eq_of_nhds]; field_simp [hf1, hdf]; ring

/-- Codiscrete vanishing of `hyperbolicLogDerivDiff` integrates to a fractional-linear relation
`(f z - 1)⁻¹ = A * (g z - 1)⁻¹ + B` with `A ≠ 0`. -/
theorem mobius_relation_of_hyperbolicDiff_eq_zero {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hdiff : (fun z ↦ (iteratedDeriv 2 f z / deriv f z - 2 * deriv f z / (f z - 1)) -
      (iteratedDeriv 2 g z / deriv g z - 2 * deriv g z / (g z - 1))) =ᶠ[codiscrete ℂ] 0) :
    ∃ A B : ℂ, A ≠ 0 ∧ ∀ᶠ z in codiscrete ℂ, (f z - 1)⁻¹ = A * (g z - 1)⁻¹ + B := by
  let u : ℂ → ℂ := fun w ↦ (f w - 1)⁻¹
  let v : ℂ → ℂ := fun w ↦ (g w - 1)⁻¹
  have hu : Meromorphic u := (hf.fun_sub (Meromorphic.const 1)).inv
  have hv : Meromorphic v := (hg.fun_sub (Meromorphic.const 1)).inv
  have hderiv_inv_ne0 : ∀ {wfn invfn : ℂ → ℂ}, invfn = (fun w ↦ (wfn w - 1)⁻¹) →
      Meromorphic invfn → (¬ ∃ w : ℂ, wfn =ᶠ[codiscrete ℂ] fun _ ↦ w) →
      ¬ (deriv invfn =ᶠ[codiscrete ℂ] 0) := by
    rintro wfn invfn rfl hinv hnw h0
    obtain ⟨c, hc⟩ := eventuallyEq_const_of_deriv_eventuallyEq_zero hinv h0
    by_cases hc0 : c = 0
    · exact hnw ⟨1, hc.mono fun z hz ↦ eq_of_sub_eq_zero (inv_eq_zero.mp (by simpa [hc0] using hz))⟩
    · exact hnw ⟨1 + c⁻¹, hc.mono fun z hz ↦ by
        have h1 : (wfn z - 1)⁻¹ = c := hz
        have hsub : wfn z - 1 = c⁻¹ := by rw [← h1, inv_inv]
        linear_combination hsub⟩
  have hdf_ne := ne_zero_codiscrete_of_not_zero hf.deriv fun hd0 ↦
    hnf (eventuallyEq_const_of_deriv_eventuallyEq_zero hf hd0)
  have hdg_ne := ne_zero_codiscrete_of_not_zero hg.deriv fun hd0 ↦
    hng (eventuallyEq_const_of_deriv_eventuallyEq_zero hg hd0)
  have hlog : (fun z ↦ deriv (deriv u) z / deriv u z) =ᶠ[codiscrete ℂ]
      fun z ↦ deriv (deriv v) z / deriv v z := by
    filter_upwards [hf.meromorphicOn.analyticAt_mem_codiscreteWithin,
      hg.meromorphicOn.analyticAt_mem_codiscreteWithin,
      ne_const_codiscrete_of_not_const hf hnf 1, ne_const_codiscrete_of_not_const hg hng 1,
      hdf_ne, hdg_ne, hdiff] with z haf hag hf1 hg1 hdf hdg hdz
    rw [← hyperbolicLogDeriv_eq_logDeriv_deriv_inv_sub_one haf (sub_ne_zero.mpr hf1) hdf,
      ← hyperbolicLogDeriv_eq_logDeriv_deriv_inv_sub_one hag (sub_ne_zero.mpr hg1) hdg,
      sub_eq_zero.mp hdz]
  obtain ⟨A, hA0, hdu_eq⟩ := eventuallyEq_mul_const_of_deriv_div_eq hu.deriv hv.deriv
    (hderiv_inv_ne0 (rfl : u = _) hu hnf) (hderiv_inv_ne0 (rfl : v = _) hv hng) hlog
  have hsub_d0 : deriv (fun z ↦ u z - A * v z) =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hu.meromorphicOn.analyticAt_mem_codiscreteWithin,
      hv.meromorphicOn.analyticAt_mem_codiscreteWithin, hdu_eq] with z hau hav hdz
    change deriv (fun w ↦ u w - A * v w) z = 0
    rw [deriv_fun_sub hau.differentiableAt (hav.differentiableAt.const_mul A),
      deriv_const_mul_field, hdz, sub_self]
  obtain ⟨B, hB⟩ := eventuallyEq_const_of_deriv_eventuallyEq_zero
    (hu.fun_sub (meromorphic_const_mul hv)) hsub_d0
  exact ⟨A, B, hA0, hB.mono fun z hz ↦ by change u z - A * v z = B at hz; linear_combination hz⟩

end IntegrationHelpers

/-! ### Section 2: Auxiliary Uniqueness Functions and Local Order/Pole/Zero API -/

section AuxiliaryFunctions

/-- Difference of shifted logarithmic derivatives `f'(z) / (f(z) - a) - g'(z) / (g(z) - a)`. -/
noncomputable def logDerivDiff (f g : ℂ → ℂ) (a : ℂ) (z : ℂ) : ℂ :=
  deriv f z / (f z - a) - deriv g z / (g z - a)

/-- Definitional formula for `ValueDistribution.logDerivDiff`. -/
theorem logDerivDiff_def (f g : ℂ → ℂ) (a : ℂ) (z : ℂ) :
    logDerivDiff f g a z = deriv f z / (f z - a) - deriv g z / (g z - a) := rfl

/-- Auxiliary hyperbolic-type logarithmic derivative difference
`(f''/f' - 2 f'/(f - 1)) - (g''/g' - 2 g'/(g - 1))`. -/
noncomputable def hyperbolicLogDerivDiff (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (iteratedDeriv 2 f z / deriv f z - 2 * deriv f z / (f z - 1)) -
    (iteratedDeriv 2 g z / deriv g z - 2 * deriv g z / (g z - 1))

/-- Definitional formula for `ValueDistribution.hyperbolicLogDerivDiff`. -/
theorem hyperbolicLogDerivDiff_def (f g : ℂ → ℂ) (z : ℂ) :
    hyperbolicLogDerivDiff f g z =
      (iteratedDeriv 2 f z / deriv f z - 2 * deriv f z / (f z - 1)) -
        (iteratedDeriv 2 g z / deriv g z - 2 * deriv g z / (g z - 1)) := rfl

private lemma meromorphicAt_iteratedDeriv_two {u : ℂ → ℂ} {z : ℂ} (hu : MeromorphicAt u z) :
    MeromorphicAt (iteratedDeriv 2 u) z := by
  rw [show iteratedDeriv 2 u = deriv (deriv u) from funext fun w ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact hu.deriv.deriv

/-- Meromorphy of `logDerivDiff` at a point. -/
theorem meromorphicAt_logDerivDiff {f g : ℂ → ℂ} {a z : ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) : MeromorphicAt (logDerivDiff f g a) z :=
  (hf.deriv.div (hf.fun_sub (MeromorphicAt.const a z))).fun_sub
    (hg.deriv.div (hg.fun_sub (MeromorphicAt.const a z)))

/-- Global meromorphy of `logDerivDiff`. -/
theorem meromorphic_logDerivDiff {f g : ℂ → ℂ} (a : ℂ) (hf : Meromorphic f)
    (hg : Meromorphic g) : Meromorphic (logDerivDiff f g a) :=
  fun z ↦ meromorphicAt_logDerivDiff (hf z) (hg z)

/-- Meromorphy of `hyperbolicLogDerivDiff` at a point. -/
theorem meromorphicAt_hyperbolicLogDerivDiff {f g : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) :
    MeromorphicAt (hyperbolicLogDerivDiff f g) z := by
  change MeromorphicAt (fun w ↦
    (iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1)) -
      (iteratedDeriv 2 g w / deriv g w - 2 * deriv g w / (g w - 1))) z
  exact (((meromorphicAt_iteratedDeriv_two hf).div hf.deriv).fun_sub
    (((MeromorphicAt.const (2 : ℂ) z).fun_mul hf.deriv).div
      (hf.fun_sub (MeromorphicAt.const 1 z)))).fun_sub
    (((meromorphicAt_iteratedDeriv_two hg).div hg.deriv).fun_sub
      (((MeromorphicAt.const (2 : ℂ) z).fun_mul hg.deriv).div
        (hg.fun_sub (MeromorphicAt.const 1 z))))

/-- Global meromorphy of `hyperbolicLogDerivDiff`. -/
theorem meromorphic_hyperbolicLogDerivDiff {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) : Meromorphic (hyperbolicLogDerivDiff f g) :=
  fun z ↦ meromorphicAt_hyperbolicLogDerivDiff (hf z) (hg z)

private lemma meromorphic_hyperbolicTerm {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (fun z ↦ iteratedDeriv 2 f z / deriv f z - 2 * deriv f z / (f z - 1)) :=
  (Meromorphic.div (fun z ↦ meromorphicAt_iteratedDeriv_two (hf z)) hf.deriv).fun_sub
    ((meromorphic_const_mul hf.deriv).div (hf.fun_sub (Meromorphic.const 1)))

/-- Proximity of the single hyperbolic term `f''/f' - 2 f'/(f - 1)` is `IsSmallError f`. -/
theorem proximity_hyperbolicLogDeriv_isSmallError_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    IsSmallError f
      (fun r ↦ proximity (fun z ↦ iteratedDeriv 2 f z / deriv f z - 2 * deriv f z / (f z - 1))
        ⊤ r) := by
  have h1 := proximity_deriv_deriv_div_deriv_isSmallError_of_not_const hf hnf
  have h2 := proximity_deriv_div_sub_const_isSmallError_of_not_const hf hnf 1
  have h2mul : IsSmallError f (fun r ↦ proximity (fun z ↦ 2 * (deriv f z / (f z - 1))) ⊤ r) := by
    refine IsSmallError.of_abs_le ?_ (h2.add (IsSmallError.of_const_of_not_const hf hnf
      (Real.posLog ‖(2 : ℂ)‖)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    have hle := proximity_mul_top_le (Meromorphic.const (2 : ℂ))
      (hf.deriv.div (hf.fun_sub (Meromorphic.const 1))) r
    have hc : proximity (fun _ : ℂ ↦ (2 : ℂ)) ⊤ r = Real.posLog ‖(2 : ℂ)‖ := by
      simp [proximity_const]
    have hmul_fn : ((fun _ : ℂ ↦ (2 : ℂ)) * (deriv f / fun z ↦ f z - 1)) =
        fun z ↦ 2 * (deriv f z / (f z - 1)) := by ext z; rfl
    rw [hmul_fn] at hle
    have hdiv_fn : (deriv f / fun z ↦ f z - 1) = fun z ↦ deriv f z / (f z - 1) := rfl
    rw [hdiv_fn] at hle
    have hle' : proximity (fun z ↦ 2 * (deriv f z / (f z - 1))) ⊤ r ≤
        proximity (fun z ↦ deriv f z / (f z - 1)) ⊤ r + Real.posLog ‖(2 : ℂ)‖ := by
      simpa [Pi.add_apply, hc, add_comm] using hle
    rw [abs_of_nonneg (proximity_nonneg r),
      abs_of_nonneg (add_nonneg (proximity_nonneg r) Real.posLog_nonneg)]
    exact hle'
  refine IsSmallError.of_abs_le ?_ ((h1.add h2mul).add (IsSmallError.of_const_of_not_const hf hnf
    (Real.log 2)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
  have hm1 : Meromorphic (fun z ↦ iteratedDeriv 2 f z / deriv f z) :=
    Meromorphic.div (fun z ↦ meromorphicAt_iteratedDeriv_two (hf z)) hf.deriv
  have hm2 : Meromorphic (fun z ↦ -(2 * deriv f z / (f z - 1))) :=
    ((meromorphic_const_mul hf.deriv).div (hf.fun_sub (Meromorphic.const 1))).neg
  have hsum := proximity_add_top_le hm1 hm2 r
  have hsum_fn : (fun z ↦ iteratedDeriv 2 f z / deriv f z) +
      (fun z ↦ -(2 * deriv f z / (f z - 1))) =
      fun z ↦ iteratedDeriv 2 f z / deriv f z - 2 * deriv f z / (f z - 1) := by
    ext z; simp [sub_eq_add_neg]
  have hneg : proximity (fun z ↦ -(2 * deriv f z / (f z - 1))) ⊤ r =
      proximity (fun z ↦ 2 * (deriv f z / (f z - 1))) ⊤ r := by
    simp only [proximity_top, norm_neg, mul_div_assoc]
  rw [hsum_fn] at hsum; simp only [Pi.add_apply, hneg] at hsum
  have hnn1 : 0 ≤ proximity (fun z ↦ iteratedDeriv 2 f z / deriv f z) ⊤ r := proximity_nonneg r
  have hnn2 : 0 ≤ proximity (fun z ↦ 2 * (deriv f z / (f z - 1))) ⊤ r := proximity_nonneg r
  have hnn3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_of_nonneg (proximity_nonneg r), abs_of_nonneg (by positivity)]; exact hsum

/-- Pointwise proximity bound for `logDerivDiff f g a`. -/
theorem proximity_logDerivDiff_le {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (a : ℂ) (r : ℝ) :
    proximity (logDerivDiff f g a) ⊤ r ≤
      proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r +
        proximity (fun z ↦ deriv g z / (g z - a)) ⊤ r + Real.log 2 := by
  have hle := proximity_add_top_le (hf.deriv.div (hf.fun_sub (Meromorphic.const a)))
    (hg.deriv.div (hg.fun_sub (Meromorphic.const a))).neg r
  have hfn : ((deriv f / fun z ↦ f z - a) + -(deriv g / fun z ↦ g z - a)) = logDerivDiff f g a := by
    ext z; simp [logDerivDiff_def, sub_eq_add_neg]
  have hneg : proximity (-(deriv g / fun z ↦ g z - a)) ⊤ r =
      proximity (fun z ↦ deriv g z / (g z - a)) ⊤ r := by
    simp only [proximity_top, Pi.neg_apply, Pi.div_apply, norm_neg]
  have hdiv_fn : (deriv f / fun z ↦ f z - a) = fun z ↦ deriv f z / (f z - a) := rfl
  rw [hfn] at hle; rw [hdiv_fn] at hle; simpa [Pi.add_apply, hneg] using hle

/-- Pointwise proximity bound for `hyperbolicLogDerivDiff f g`. -/
theorem proximity_hyperbolicLogDerivDiff_le {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (r : ℝ) :
    proximity (hyperbolicLogDerivDiff f g) ⊤ r ≤
      proximity (fun z ↦ iteratedDeriv 2 f z / deriv f z - 2 * deriv f z / (f z - 1)) ⊤ r +
        proximity (fun z ↦ iteratedDeriv 2 g z / deriv g z - 2 * deriv g z / (g z - 1)) ⊤ r +
          Real.log 2 := by
  have hle := proximity_add_top_le (meromorphic_hyperbolicTerm hf)
    (meromorphic_hyperbolicTerm hg).neg r
  have hfn : ((fun z ↦ iteratedDeriv 2 f z / deriv f z - 2 * deriv f z / (f z - 1)) +
      -(fun z ↦ iteratedDeriv 2 g z / deriv g z - 2 * deriv g z / (g z - 1))) =
      hyperbolicLogDerivDiff f g := by ext z; simp [hyperbolicLogDerivDiff_def, sub_eq_add_neg]
  have hneg :
      proximity (-(fun z ↦ iteratedDeriv 2 g z / deriv g z - 2 * deriv g z / (g z - 1))) ⊤ r =
        proximity (fun z ↦ iteratedDeriv 2 g z / deriv g z - 2 * deriv g z / (g z - 1)) ⊤ r := by
    simp only [proximity_top, Pi.neg_apply, norm_neg]
  rw [hfn] at hle; simpa [Pi.add_apply, hneg] using hle

/-- Proximity of `logDerivDiff f g a` decomposes as `S₁ + S₂` with `IsSmallError f S₁` and
`IsSmallError g S₂`. -/
theorem proximity_logDerivDiff_le_isSmallError {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) (a : ℂ) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError f S₁ ∧ IsSmallError g S₂ ∧
      ∀ r : ℝ, proximity (logDerivDiff f g a) ⊤ r ≤ S₁ r + S₂ r :=
  ⟨fun r ↦ proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r + Real.log 2,
    fun r ↦ proximity (fun z ↦ deriv g z / (g z - a)) ⊤ r,
    (proximity_deriv_div_sub_const_isSmallError_of_not_const hf hnf a).add
      (IsSmallError.of_const_of_not_const hf hnf (Real.log 2)),
    proximity_deriv_div_sub_const_isSmallError_of_not_const hg hng a,
    fun r ↦ by linarith [proximity_logDerivDiff_le hf hg a r]⟩

/-- Proximity of `hyperbolicLogDerivDiff f g` decomposes as `S₁ + S₂` with `IsSmallError f S₁`
and `IsSmallError g S₂`. -/
theorem proximity_hyperbolicLogDerivDiff_le_isSmallError {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError f S₁ ∧ IsSmallError g S₂ ∧
      ∀ r : ℝ, proximity (hyperbolicLogDerivDiff f g) ⊤ r ≤ S₁ r + S₂ r :=
  ⟨fun r ↦ proximity (fun z ↦ iteratedDeriv 2 f z / deriv f z -
      2 * deriv f z / (f z - 1)) ⊤ r + Real.log 2,
    fun r ↦ proximity (fun z ↦ iteratedDeriv 2 g z / deriv g z -
      2 * deriv g z / (g z - 1)) ⊤ r,
    (proximity_hyperbolicLogDeriv_isSmallError_of_not_const hf hnf).add
      (IsSmallError.of_const_of_not_const hf hnf (Real.log 2)),
    proximity_hyperbolicLogDeriv_isSmallError_of_not_const hg hng,
    fun r ↦ by linarith [proximity_hyperbolicLogDerivDiff_le hf hg r]⟩

private lemma logDeriv_eventuallyEq_zpow_add {u : ℂ → ℂ} {z : ℂ} {m : ℤ}
    (hu : MeromorphicAt u z) (hord : meromorphicOrderAt u z = (m : WithTop ℤ)) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ U z ≠ 0 ∧
      logDeriv u =ᶠ[𝓝[≠] z] fun w ↦ (m : ℂ) / (w - z) + deriv U w / U w := by
  obtain ⟨U, hUa, hU0, hUeq⟩ := (meromorphicOrderAt_eq_int_iff hu).mp hord
  refine ⟨U, hUa, hU0, ?_⟩
  have hUeq' : u =ᶠ[𝓝[≠] z] fun y ↦ (y - z) ^ m * U y :=
    hUeq.mono fun y hy ↦ by simpa [smul_eq_mul] using hy
  filter_upwards [hUa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hUa.continuousAt.eventually_ne hU0).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin, hUeq', hUeq'.nhdsNE_deriv]
    with w hUw hUw0 hwne hw_eq hdw_eq
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hwne
  have hpow : HasDerivAt (fun y ↦ (y - z) ^ m) ((m : ℂ) * (w - z) ^ (m - 1)) w := by
    convert (hasDerivAt_zpow m (w - z) (Or.inl hwz)).comp w ((hasDerivAt_id w).sub_const z) using 1
    <;> [rfl; ring]
  have hdu : deriv u w = (m : ℂ) * (w - z) ^ (m - 1) * U w + (w - z) ^ m * deriv U w := by
    rw [hdw_eq, (hpow.fun_mul hUw.differentiableAt.hasDerivAt).deriv]
  have hzw_pow : (w - z) ^ m = (w - z) ^ (m - 1) * (w - z) := by
    rw [← zpow_add_one₀ hwz, sub_add_cancel]
  rw [logDeriv_apply, hdu, hw_eq, hzw_pow]; field_simp [zpow_ne_zero (m - 1) hwz, hwz, hUw0]

private lemma neg_one_le_meromorphicOrderAt_logDeriv {u : ℂ → ℂ} {z : ℂ}
    (hu : MeromorphicAt u z) : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv u) z := by
  cases hord : meromorphicOrderAt u z with
  | top =>
    have hu0 : u =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp hord
    have h0 : logDeriv u =ᶠ[𝓝[≠] z] 0 := by
      filter_upwards [hu0, hu0.nhdsNE_deriv] with w hw hdw; simp [logDeriv_apply, hw, hdw]
    have h0_top : meromorphicOrderAt (0 : ℂ → ℂ) z = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
    rw [meromorphicOrderAt_congr h0, h0_top]; exact le_top
  | coe m =>
    obtain ⟨U, hUa, hU0, hlog⟩ := logDeriv_eventuallyEq_zpow_add hu hord
    rw [meromorphicOrderAt_congr hlog]
    have hterm2 : AnalyticAt ℂ (fun w ↦ deriv U w / U w) z := hUa.deriv.div hUa hU0
    have h1 : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ (m : ℂ) / (w - z)) z := by
      by_cases hm : m = 0
      · subst hm; simp only [Int.cast_zero, zero_div]
        have h0_top : meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) z = ⊤ :=
          meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
        rw [h0_top]; exact le_top
      · have heq : (fun w ↦ (m : ℂ) / (w - z)) =
            fun w ↦ (w - z) ^ (-1 : ℤ) • (fun _ : ℂ ↦ (m : ℂ)) w := by
          ext w; simp only [zpow_neg_one, smul_eq_mul, div_eq_mul_inv, mul_comm]
        have hm1 : MeromorphicAt (fun w ↦ (w - z) ^ (-1 : ℤ) • (fun _ : ℂ ↦ (m : ℂ)) w) z :=
          ((analyticAt_id.sub analyticAt_const).meromorphicAt.fun_zpow (-1)).fun_smul
            analyticAt_const.meromorphicAt
        have hord_m1 : meromorphicOrderAt (fun w ↦ (m : ℂ) / (w - z)) z =
            ((-1 : ℤ) : WithTop ℤ) := by
          rw [heq]
          exact (meromorphicOrderAt_eq_int_iff hm1).mpr
            ⟨fun _ ↦ (m : ℂ), analyticAt_const, Int.cast_ne_zero.mpr hm,
              Eventually.of_forall fun _ ↦ rfl⟩
        exact le_of_eq (by simpa using hord_m1.symm)
    exact (le_min h1 (le_trans (WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ 0))
      hterm2.meromorphicOrderAt_nonneg)).trans
      (meromorphicOrderAt_add (by fun_prop) hterm2.meromorphicAt)

private lemma meromorphicOrderAt_logDeriv_sub_nonneg_of_order_eq {u v : ℂ → ℂ} {z : ℂ}
    {m : ℤ} (hu : MeromorphicAt u z) (hv : MeromorphicAt v z)
    (hou : meromorphicOrderAt u z = (m : WithTop ℤ))
    (hov : meromorphicOrderAt v z = (m : WithTop ℤ)) :
    0 ≤ meromorphicOrderAt (fun w ↦ logDeriv u w - logDeriv v w) z := by
  obtain ⟨U, hUa, hU0, hUeq⟩ := logDeriv_eventuallyEq_zpow_add hu hou
  obtain ⟨V, hVa, hV0, hVeq⟩ := logDeriv_eventuallyEq_zpow_add hv hov
  have hdiff : (fun w ↦ logDeriv u w - logDeriv v w) =ᶠ[𝓝[≠] z]
      fun w ↦ deriv U w / U w - deriv V w / V w :=
    (hUeq.and hVeq).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2]; ring
  rw [meromorphicOrderAt_congr hdiff]
  exact ((hUa.deriv.div hUa hU0).sub (hVa.deriv.div hVa hV0)).meromorphicOrderAt_nonneg

/-- Exact meromorphic order `(m : ℤ)` of `f - a` at a positive-multiplicity `a`-point. -/
theorem meromorphicOrderAt_sub_const_eq_of_zeroMult {f : ℂ → ℂ} (hf : Meromorphic f)
    {a z : ℂ} {m : ℕ} (hm : 0 < m) (hvm : valueMultiplicity f (a : WithTop ℂ) z = m) :
    meromorphicOrderAt (fun w ↦ f w - a) z = (m : WithTop ℤ) := by
  rw [valueMultiplicity_coe,
    divisor_apply (hf.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z)] at hvm
  cases ho : meromorphicOrderAt (fun w ↦ f w - a) z with
  | top => simp [ho] at hvm; omega
  | coe n => rw [ho, WithTop.untop₀_coe] at hvm; exact_mod_cast (by omega : n = (m : ℤ))

private lemma meromorphicOrderAt_sub_const_of_pole {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    {m : ℕ} (hm : 0 < m) (hpm : poleMultiplicity f z = m) (a : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - a) z = (-(m : ℤ) : WithTop ℤ) := by
  have hord_f : meromorphicOrderAt f z = (-(m : ℤ) : WithTop ℤ) := by
    rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)] at hpm
    cases ho : meromorphicOrderAt f z with
    | top => simp [ho] at hpm; omega
    | coe n => rw [ho, WithTop.untop₀_coe] at hpm; exact_mod_cast (by omega : n = -(m : ℤ))
  have hm_z : 0 < (m : ℤ) := Int.natCast_pos.mpr hm
  have hlt : meromorphicOrderAt f z < meromorphicOrderAt (fun _ : ℂ ↦ -a) z := by
    rw [hord_f]
    exact (WithTop.coe_lt_coe.mpr (by omega : -(m : ℤ) < 0)).trans_le
      analyticAt_const.meromorphicOrderAt_nonneg
  rw [show (fun w ↦ f w - a) = f + fun _ ↦ -a from funext fun w ↦ sub_eq_add_neg _ _]
  exact (meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-a) z) hlt).trans hord_f

/-- If `f` and `g` share a finite value `a : ℂ` with the same positive multiplicity at `z`, then
`0 ≤ meromorphicOrderAt (logDerivDiff f g a) z`. -/
theorem meromorphicOrderAt_logDerivDiff_nonneg_of_eq {f g : ℂ → ℂ} {a z : ℂ}
    (hf_pos : 0 < valueMultiplicity f (a : WithTop ℂ) z)
    (heq : valueMultiplicity f (a : WithTop ℂ) z = valueMultiplicity g (a : WithTop ℂ) z) :
    0 ≤ meromorphicOrderAt (logDerivDiff f g a) z := by
  have hf := meromorphic_of_valueMultiplicity_coe_pos hf_pos
  have hg := meromorphic_of_valueMultiplicity_coe_pos (heq ▸ hf_pos)
  rw [show logDerivDiff f g a = fun w ↦ logDeriv (fun y ↦ f y - a) w - logDeriv (fun y ↦ g y - a) w
    from funext fun w ↦ by simp [logDerivDiff_def, logDeriv_apply, deriv_sub_const]]
  exact meromorphicOrderAt_logDeriv_sub_nonneg_of_order_eq
    ((hf z).fun_sub (MeromorphicAt.const a z)) ((hg z).fun_sub (MeromorphicAt.const a z))
    (meromorphicOrderAt_sub_const_eq_of_zeroMult hf hf_pos rfl)
    (meromorphicOrderAt_sub_const_eq_of_zeroMult hg hf_pos heq.symm)

/-- If `f` and `g` have a pole of the same positive multiplicity at `z`, then
`0 ≤ meromorphicOrderAt (logDerivDiff f g a) z`. -/
theorem meromorphicOrderAt_logDerivDiff_nonneg_of_pole_eq {f g : ℂ → ℂ} {a z : ℂ}
    (hf_pos : 0 < poleMultiplicity f z) (heq : poleMultiplicity f z = poleMultiplicity g z) :
    0 ≤ meromorphicOrderAt (logDerivDiff f g a) z := by
  have hf := meromorphic_of_poleMultiplicity_pos hf_pos
  have hg := meromorphic_of_poleMultiplicity_pos (heq ▸ hf_pos)
  rw [show logDerivDiff f g a = fun w ↦ logDeriv (fun y ↦ f y - a) w - logDeriv (fun y ↦ g y - a) w
    from funext fun w ↦ by simp [logDerivDiff_def, logDeriv_apply, deriv_sub_const]]
  exact meromorphicOrderAt_logDeriv_sub_nonneg_of_order_eq
    ((hf z).fun_sub (MeromorphicAt.const a z)) ((hg z).fun_sub (MeromorphicAt.const a z))
    (meromorphicOrderAt_sub_const_of_pole hf hf_pos rfl a)
    (meromorphicOrderAt_sub_const_of_pole hg hf_pos heq.symm a)

private lemma poleMultiplicity_le_one_of_neg_one_le {h : ℂ → ℂ} {z : ℂ} (hm : Meromorphic h)
    (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt h z) : poleMultiplicity h z ≤ 1 := by
  rw [poleMultiplicity_def, divisor_apply hm.meromorphicOn (mem_univ z)]
  cases ho : meromorphicOrderAt h z with
  | top => simp
  | coe n =>
    have hn : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp (by simpa [ho] using hord)
    rw [WithTop.untop₀_coe]; omega

/-- Nonnegative meromorphic order implies zero pole multiplicity. -/
theorem poleMultiplicity_eq_zero_of_nonneg {h : ℂ → ℂ} {z : ℂ} (hm : Meromorphic h)
    (hord : 0 ≤ meromorphicOrderAt h z) : poleMultiplicity h z = 0 := by
  rw [poleMultiplicity_def, divisor_apply hm.meromorphicOn (mem_univ z)]
  cases ho : meromorphicOrderAt h z with
  | top => simp
  | coe n =>
    have hn : (0 : ℤ) ≤ n := WithTop.coe_le_coe.mp (by simpa [ho] using hord)
    rw [WithTop.untop₀_coe]; omega

/-- Every pole of `logDerivDiff f g a` is at most simple (`poleMultiplicity ≤ 1`). -/
theorem poleMultiplicity_logDerivDiff_le_one {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (a z : ℂ) : poleMultiplicity (logDerivDiff f g a) z ≤ 1 := by
  refine poleMultiplicity_le_one_of_neg_one_le (meromorphic_logDerivDiff a hf hg) ?_
  rw [show logDerivDiff f g a = (logDeriv fun y ↦ f y - a) + fun w ↦ -logDeriv (fun y ↦ g y - a) w
    from funext fun w ↦ by simp [logDerivDiff_def, logDeriv_apply, sub_eq_add_neg]]
  have h1 := neg_one_le_meromorphicOrderAt_logDeriv ((hf z).fun_sub (MeromorphicAt.const a z))
  have h2 : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ -logDeriv (fun y ↦ g y - a) w) z := by
    rw [← meromorphicOrderAt_fun_neg]
    exact neg_one_le_meromorphicOrderAt_logDeriv ((hg z).fun_sub (MeromorphicAt.const a z))
  exact (le_min h1 h2).trans (meromorphicOrderAt_add
    ((hf z).fun_sub (MeromorphicAt.const a z)).logDeriv
    ((hg z).fun_sub (MeromorphicAt.const a z)).logDeriv.neg)

/-- If `f` and `g` share both `a : ℂ` and `⊤` CM, then `logDerivDiff f g a` has nonnegative
meromorphic order everywhere. -/
theorem meromorphicOrderAt_logDerivDiff_nonneg_of_share_cm {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) {a : ℂ} (ha : ShareValueWithWeight f g (a : WithTop ℂ) ⊤)
    (htop : ShareValueWithWeight f g ⊤ ⊤) (z : ℂ) :
    0 ≤ meromorphicOrderAt (logDerivDiff f g a) z := by
  have ha_eq : valueMultiplicity f (a : WithTop ℂ) z = valueMultiplicity g (a : WithTop ℂ) z := by
    simpa using shareValueWithWeight_iff.mp ha z
  have htop_eq : poleMultiplicity f z = poleMultiplicity g z := by
    have h := shareValueWithWeight_iff.mp htop z
    simp only [top_add, min_top_right, Nat.cast_inj, valueMultiplicity_top,
      ← poleMultiplicity_def] at h
    exact h
  by_cases ha_pos : 0 < valueMultiplicity f (a : WithTop ℂ) z
  · exact meromorphicOrderAt_logDerivDiff_nonneg_of_eq ha_pos ha_eq
  · by_cases hp_pos : 0 < poleMultiplicity f z
    · exact meromorphicOrderAt_logDerivDiff_nonneg_of_pole_eq hp_pos htop_eq
    · have hord0 : ∀ u : ℂ → ℂ, Meromorphic u → valueMultiplicity u (a : WithTop ℂ) z = 0 →
          poleMultiplicity u z = 0 → 0 ≤ meromorphicOrderAt (logDeriv (fun y ↦ u y - a)) z := by
        intro u hu hau hpu
        rcases eq_or_ne (meromorphicOrderAt (fun y ↦ u y - a) z) ⊤ with htop_u | hntop_u
        · have hz0 : (fun y ↦ u y - a) =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp htop_u
          have h0 : logDeriv (fun y ↦ u y - a) =ᶠ[𝓝[≠] z] 0 := by
            filter_upwards [hz0, hz0.nhdsNE_deriv] with w hw hdw; simp [logDeriv_apply, hw, hdw]
          have h0_top : meromorphicOrderAt (0 : ℂ → ℂ) z = ⊤ :=
            meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
          rw [meromorphicOrderAt_congr h0, h0_top]; exact le_top
        · have hz_ord : meromorphicOrderAt (fun y ↦ u y - a) z = 0 := by
            have hu_nn := meromorphicOrderAt_nonneg_of_poleMultiplicity_zero hu hpu
            have hsub_nn : 0 ≤ meromorphicOrderAt (fun y ↦ u y - a) z := by
              rw [show (fun y ↦ u y - a) = u + fun _ ↦ -a from funext fun y ↦ sub_eq_add_neg _ _]
              exact (le_min hu_nn analyticAt_const.meromorphicOrderAt_nonneg).trans
                (meromorphicOrderAt_add (hu z) (MeromorphicAt.const (-a) z))
            cases hco : meromorphicOrderAt (fun y ↦ u y - a) z with
            | top => exact absurd hco hntop_u
            | coe n =>
              have hn_nn : 0 ≤ n := WithTop.coe_le_coe.mp (hco ▸ hsub_nn)
              rcases eq_or_lt_of_le hn_nn with rfl | hn_pos
              · rfl
              · rw [valueMultiplicity_coe,
                  divisor_apply (hu.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z),
                  hco, WithTop.untop₀_coe] at hau; omega
          exact meromorphicOrderAt_logDeriv_nonneg ((hu z).fun_sub (MeromorphicAt.const a z)) hz_ord
      rw [show logDerivDiff f g a =
          (logDeriv fun y ↦ f y - a) + fun w ↦ -logDeriv (fun y ↦ g y - a) w
        from funext fun w ↦ by simp [logDerivDiff_def, logDeriv_apply, sub_eq_add_neg]]
      have hf' := hord0 f hf (Nat.eq_zero_of_not_pos ha_pos) (Nat.eq_zero_of_not_pos hp_pos)
      have hg' : 0 ≤ meromorphicOrderAt (fun w ↦ -logDeriv (fun y ↦ g y - a) w) z := by
        rw [← meromorphicOrderAt_fun_neg]
        exact hord0 g hg (ha_eq ▸ Nat.eq_zero_of_not_pos ha_pos)
          (htop_eq ▸ Nat.eq_zero_of_not_pos hp_pos)
      exact (le_min hf' hg').trans (meromorphicOrderAt_add
        ((hf z).fun_sub (MeromorphicAt.const a z)).logDeriv
        ((hg z).fun_sub (MeromorphicAt.const a z)).logDeriv.neg)

private lemma hyperbolicLogDeriv_add_two_div_of_simple_one {u : ℂ → ℂ} {z : ℂ}
    (hu : Meromorphic u) (hu1 : valueMultiplicity u (1 : ℂ) z = 1) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A z ∧ A z = 0 ∧
      (fun w ↦ iteratedDeriv 2 u w / deriv u w - 2 * deriv u w / (u w - 1) + 2 / (w - z))
        =ᶠ[𝓝[≠] z] A := by
  have hord : meromorphicOrderAt (fun w ↦ u w - 1) z = (1 : WithTop ℤ) := by
    simpa using meromorphicOrderAt_sub_const_eq_of_zeroMult hu zero_lt_one hu1
  obtain ⟨U, hUa, hU0, hUeq⟩ := (meromorphicOrderAt_eq_int_iff
    ((hu z).fun_sub (MeromorphicAt.const 1 z))).mp hord
  have hUeq' : (fun w ↦ u w - 1) =ᶠ[𝓝[≠] z] fun w ↦ (w - z) * U w :=
    hUeq.mono fun w hw ↦ by simpa [zpow_one, smul_eq_mul] using hw
  let A : ℂ → ℂ := fun w ↦
    (2 * deriv U w + (w - z) * iteratedDeriv 2 U w) / (U w + (w - z) * deriv U w) -
      2 * deriv U w / U w
  have hd2U : AnalyticAt ℂ (iteratedDeriv 2 U) z := by
    rw [show iteratedDeriv 2 U = deriv (deriv U) from funext fun w ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]; exact hUa.deriv.deriv
  have hA_an : AnalyticAt ℂ A z :=
    (((analyticAt_const.mul hUa.deriv).add ((analyticAt_id.sub analyticAt_const).mul hd2U)).div
      (hUa.add ((analyticAt_id.sub analyticAt_const).mul hUa.deriv))
      (by simpa using hU0)).sub ((analyticAt_const.mul hUa.deriv).div hUa hU0)
  refine ⟨A, hA_an, by simp [A], ?_⟩
  have hdu_ev : deriv u =ᶠ[𝓝[≠] z] fun w ↦ U w + (w - z) * deriv U w := by
    rw [show deriv u = deriv (fun w ↦ u w - 1) from funext fun _ ↦ (deriv_sub_const 1).symm]
    filter_upwards [hUa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, hUeq'.nhdsNE_deriv]
      with w hUw hdw
    have hd : HasDerivAt (fun y ↦ (y - z) * U y) (U w + (w - z) * deriv U w) w := by
      simpa using ((hasDerivAt_id w).sub_const z).fun_mul hUw.differentiableAt.hasDerivAt
    rw [hdw, hd.deriv]
  have hd2u_ev : iteratedDeriv 2 u =ᶠ[𝓝[≠] z]
      fun w ↦ 2 * deriv U w + (w - z) * iteratedDeriv 2 U w := by
    rw [show iteratedDeriv 2 u = deriv (deriv u) from funext fun w ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    filter_upwards [hUa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, hdu_ev.nhdsNE_deriv]
      with w hUw hdw
    have h1 := ((hasDerivAt_id w).sub_const z).fun_mul hUw.deriv.differentiableAt.hasDerivAt
    rw [show deriv (deriv U) w = iteratedDeriv 2 U w by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h1
    have hd : HasDerivAt (fun y ↦ U y + (y - z) * deriv U y)
        (deriv U w + (deriv U w + (w - z) * iteratedDeriv 2 U w)) w := by
      simpa using hUw.differentiableAt.hasDerivAt.fun_add h1
    rw [hdw, hd.deriv]; ring
  have hden_ev : ∀ᶠ w in 𝓝[≠] z, U w + (w - z) * deriv U w ≠ 0 :=
    ((hUa.add ((analyticAt_id.sub analyticAt_const).mul hUa.deriv)).continuousAt.eventually_ne
      (by simpa using hU0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hden_ev, (hUa.continuousAt.eventually_ne hU0).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin, hUeq', hdu_ev, hd2u_ev] with w _ hUw0 hwne hw_eq hdu hdw2
  dsimp only [A]; rw [hdw2, hdu, hw_eq]
  rw [show (2 * deriv U w + (w - z) * iteratedDeriv 2 U w) / (U w + (w - z) * deriv U w) -
      2 * (U w + (w - z) * deriv U w) / ((w - z) * U w) + 2 / (w - z) =
      (2 * deriv U w + (w - z) * iteratedDeriv 2 U w) / (U w + (w - z) * deriv U w) -
        (2 * (U w + (w - z) * deriv U w) / ((w - z) * U w) - 2 / (w - z)) by ring]
  congr 1; field_simp [sub_ne_zero.mpr hwne, hUw0]; ring

/-- At a common simple `1`-point (`valueMultiplicity f 1 z = 1` and `valueMultiplicity g 1 z = 1`),
`hyperbolicLogDerivDiff f g` vanishes at `z` (`0 < meromorphicOrderAt`). -/
theorem meromorphicOrderAt_hyperbolicLogDerivDiff_pos_of_simple_one {f g : ℂ → ℂ} {z : ℂ}
    (hf1 : valueMultiplicity f (1 : ℂ) z = 1) (hg1 : valueMultiplicity g (1 : ℂ) z = 1) :
    0 < meromorphicOrderAt (hyperbolicLogDerivDiff f g) z := by
  have hf := meromorphic_of_valueMultiplicity_coe_pos (by rw [hf1]; exact Nat.zero_lt_one)
  have hg := meromorphic_of_valueMultiplicity_coe_pos (by rw [hg1]; exact Nat.zero_lt_one)
  obtain ⟨Af, hAfa, hAfz, hAfeq⟩ := hyperbolicLogDeriv_add_two_div_of_simple_one hf hf1
  obtain ⟨Ag, hAga, hAgz, hAgeq⟩ := hyperbolicLogDeriv_add_two_div_of_simple_one hg hg1
  have hcongr : hyperbolicLogDerivDiff f g =ᶠ[𝓝[≠] z] fun w ↦ Af w - Ag w :=
    (hAfeq.and hAgeq).mono fun _ ⟨hw1, hw2⟩ ↦ by
      rw [hyperbolicLogDerivDiff_def]; linear_combination hw1 - hw2
  have hsub_an : AnalyticAt ℂ (fun w ↦ Af w - Ag w) z := hAfa.sub hAga
  rw [meromorphicOrderAt_congr hcongr, hsub_an.meromorphicOrderAt_eq]
  have hpos := hsub_an.analyticOrderAt_ne_zero.mpr (by simp [hAfz, hAgz])
  cases ho : analyticOrderAt (fun w ↦ Af w - Ag w) z with
  | top => simp
  | coe n => rw [ho] at hpos; have hn : n ≠ 0 := by simpa using hpos
             simpa [ENat.map_natCast] using Nat.pos_of_ne_zero hn

private lemma hyperbolicTerm_eventuallyEq_logDeriv_deriv_inv_sub_one {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hdf_ne : ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0) :
    (fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1)) =ᶠ[𝓝[≠] z]
      logDeriv (deriv fun w ↦ (f w - 1)⁻¹) := by
  have hf1_ne : ∀ᶠ w in 𝓝[≠] z, f w - 1 ≠ 0 := by
    rcases (hf.fun_sub (MeromorphicAt.const 1 z)).eventually_eq_zero_or_eventually_ne_zero with
      h0 | hne
    · exfalso
      have h0' : (fun w ↦ f w - 1) =ᶠ[𝓝[≠] z] 0 := h0
      have hd0 : deriv f =ᶠ[𝓝[≠] z] 0 := by
        rw [show deriv f = deriv (fun w ↦ f w - 1) from funext fun _ ↦ (deriv_sub_const 1).symm]
        filter_upwards [h0'.nhdsNE_deriv] with w hw; simp [hw]
      obtain ⟨w, hw1, hw2⟩ := (hdf_ne.and hd0).exists; exact hw1 hw2
    · exact hne
  filter_upwards [hf.eventually_analyticAt, hf1_ne, hdf_ne] with w hwa hw1 hwd
  exact hyperbolicLogDeriv_eq_logDeriv_deriv_inv_sub_one hwa hw1 hwd

private lemma deriv_ne_zero_nhdsNE_of_inv_sub_one_ord_ne_top {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (h1_ntop : meromorphicOrderAt (fun w ↦ f w - 1) z ≠ ⊤)
    (hdu_ntop : meromorphicOrderAt (deriv fun w ↦ (f w - 1)⁻¹) z ≠ ⊤) :
    ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0 := by
  rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exfalso
    have h1_ne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (hf.fun_sub (MeromorphicAt.const 1 z))).mp h1_ntop
    have hd_inv : deriv (fun w ↦ (f w - 1)⁻¹) =ᶠ[𝓝[≠] z] 0 := by
      filter_upwards [hf.eventually_analyticAt, h1_ne, h0] with w hwa hw1 hdw
      have hsub : HasDerivAt (fun y ↦ f y - 1) (deriv f w) w := by
        simpa using hwa.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ))
      simpa [hdw] using (hsub.fun_inv hw1).deriv
    exact hdu_ntop (meromorphicOrderAt_eq_top_iff.mpr hd_inv)
  · exact hne

/-- At a common `1`-point of positive multiplicity
(`0 < valueMultiplicity f 1 z = valueMultiplicity g 1 z`),
`0 ≤ meromorphicOrderAt (hyperbolicLogDerivDiff f g) z`. -/
theorem meromorphicOrderAt_hyperbolicLogDerivDiff_nonneg_of_one_eq {f g : ℂ → ℂ} {z : ℂ}
    (hf_pos : 0 < valueMultiplicity f (1 : ℂ) z)
    (heq : valueMultiplicity f (1 : ℂ) z = valueMultiplicity g (1 : ℂ) z) :
    0 ≤ meromorphicOrderAt (hyperbolicLogDerivDiff f g) z := by
  have hf := meromorphic_of_valueMultiplicity_coe_pos hf_pos
  have hg := meromorphic_of_valueMultiplicity_coe_pos (heq ▸ hf_pos)
  set m : ℕ := valueMultiplicity f (1 : ℂ) z
  have hm_nz : ((-(m : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hord1_f := meromorphicOrderAt_sub_const_eq_of_zeroMult hf hf_pos rfl
  have hord1_g := meromorphicOrderAt_sub_const_eq_of_zeroMult hg (heq ▸ hf_pos) rfl
  have hinv_f : meromorphicOrderAt (fun w ↦ (f w - 1)⁻¹) z = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (fun w ↦ f w - 1)⁻¹ z = _; rw [meromorphicOrderAt_inv, hord1_f]; rfl
  have hinv_g : meromorphicOrderAt (fun w ↦ (g w - 1)⁻¹) z = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (fun w ↦ g w - 1)⁻¹ z = _
    rw [meromorphicOrderAt_inv, hord1_g, heq]; rfl
  have hord_df : meromorphicOrderAt (deriv fun w ↦ (f w - 1)⁻¹) z =
      ((-(m + 1 : ℤ) : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_deriv_eq_sub_one hm_nz hinv_f]
    exact_mod_cast (by ring : -(m : ℤ) - 1 = -(m + 1 : ℤ))
  have hord_dg : meromorphicOrderAt (deriv fun w ↦ (g w - 1)⁻¹) z =
      ((-(m + 1 : ℤ) : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_deriv_eq_sub_one hm_nz hinv_g]
    exact_mod_cast (by ring : -(m : ℤ) - 1 = -(m + 1 : ℤ))
  have hdf_ne := deriv_ne_zero_nhdsNE_of_inv_sub_one_ord_ne_top (hf z)
    (by rw [hord1_f]; exact WithTop.coe_ne_top) (by rw [hord_df]; exact WithTop.coe_ne_top)
  have hdg_ne := deriv_ne_zero_nhdsNE_of_inv_sub_one_ord_ne_top (hg z)
    (by rw [hord1_g]; exact WithTop.coe_ne_top) (by rw [hord_dg]; exact WithTop.coe_ne_top)
  have hcongr : hyperbolicLogDerivDiff f g =ᶠ[𝓝[≠] z]
      fun w ↦ logDeriv (deriv fun y ↦ (f y - 1)⁻¹) w - logDeriv (deriv fun y ↦ (g y - 1)⁻¹) w :=
    ((hyperbolicTerm_eventuallyEq_logDeriv_deriv_inv_sub_one (hf z) hdf_ne).and
      (hyperbolicTerm_eventuallyEq_logDeriv_deriv_inv_sub_one (hg z) hdg_ne)).mono
      fun _ ⟨hw1, hw2⟩ ↦ by dsimp only at hw1 hw2 ⊢; rw [hyperbolicLogDerivDiff_def, hw1, hw2]
  rw [meromorphicOrderAt_congr hcongr]
  exact meromorphicOrderAt_logDeriv_sub_nonneg_of_order_eq
    ((hf z).fun_sub (MeromorphicAt.const 1 z)).inv.deriv
    ((hg z).fun_sub (MeromorphicAt.const 1 z)).inv.deriv hord_df hord_dg

/-- At a simple pole of `f` (`poleMultiplicity f z = 1`), the single hyperbolic term
`f''/f' - 2 f'/(f - 1)` is regular (`0 ≤ meromorphicOrderAt`). -/
theorem meromorphicOrderAt_hyperbolicLogDeriv_nonneg_of_simple_pole {f : ℂ → ℂ} {z : ℂ}
    (hp : poleMultiplicity f z = 1) :
    0 ≤ meromorphicOrderAt
      (fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1)) z := by
  have hf := meromorphic_of_poleMultiplicity_pos (by omega : 0 < poleMultiplicity f z)
  have hord1 := meromorphicOrderAt_sub_const_of_pole hf (by omega : 0 < poleMultiplicity f z) rfl 1
  rw [hp] at hord1
  have hinv : meromorphicOrderAt (fun w ↦ (f w - 1)⁻¹) z = (1 : WithTop ℤ) := by
    change meromorphicOrderAt (fun w ↦ f w - 1)⁻¹ z = _; rw [meromorphicOrderAt_inv, hord1]; rfl
  have hdu : meromorphicOrderAt (deriv fun w ↦ (f w - 1)⁻¹) z = (0 : WithTop ℤ) := by
    simpa using meromorphicOrderAt_deriv_eq_sub_one (n := (1 : ℤ)) (by norm_num) hinv
  have hdf_ne := deriv_ne_zero_nhdsNE_of_inv_sub_one_ord_ne_top (hf z)
    (by rw [hord1]; exact WithTop.coe_ne_top) (by rw [hdu]; exact WithTop.coe_ne_top)
  rw [meromorphicOrderAt_congr
    (hyperbolicTerm_eventuallyEq_logDeriv_deriv_inv_sub_one (hf z) hdf_ne)]
  exact meromorphicOrderAt_logDeriv_nonneg ((hf z).fun_sub (MeromorphicAt.const 1 z)).inv.deriv hdu

/-- At a common simple pole (`poleMultiplicity f z = 1` and `poleMultiplicity g z = 1`),
`hyperbolicLogDerivDiff f g` is regular (`0 ≤ meromorphicOrderAt`). -/
theorem meromorphicOrderAt_hyperbolicLogDerivDiff_nonneg_of_simple_pole {f g : ℂ → ℂ} {z : ℂ}
    (hpf : poleMultiplicity f z = 1) (hpg : poleMultiplicity g z = 1) :
    0 ≤ meromorphicOrderAt (hyperbolicLogDerivDiff f g) z := by
  have hf := meromorphic_of_poleMultiplicity_pos (by rw [hpf]; exact Nat.zero_lt_one)
  have hg := meromorphic_of_poleMultiplicity_pos (by rw [hpg]; exact Nat.zero_lt_one)
  have hg_nn' : 0 ≤ meromorphicOrderAt
      (fun w ↦ -(iteratedDeriv 2 g w / deriv g w - 2 * deriv g w / (g w - 1))) z := by
    rw [← meromorphicOrderAt_fun_neg]
    exact meromorphicOrderAt_hyperbolicLogDeriv_nonneg_of_simple_pole hpg
  change 0 ≤ meromorphicOrderAt
    ((fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1)) +
      (fun w ↦ -(iteratedDeriv 2 g w / deriv g w - 2 * deriv g w / (g w - 1)))) z
  exact (le_min (meromorphicOrderAt_hyperbolicLogDeriv_nonneg_of_simple_pole hpf) hg_nn').trans
    (meromorphicOrderAt_add (meromorphic_hyperbolicTerm hf z) (meromorphic_hyperbolicTerm hg z).neg)

private lemma neg_one_le_meromorphicOrderAt_hyperbolicTerm {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      (fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1)) z := by
  rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · have hterm0 : (fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1))
        =ᶠ[𝓝[≠] z] 0 := h0.mono fun w hw ↦ by simp [hw]
    have h0_top : meromorphicOrderAt (0 : ℂ → ℂ) z = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
    rw [meromorphicOrderAt_congr hterm0, h0_top]; exact le_top
  · rw [meromorphicOrderAt_congr (hyperbolicTerm_eventuallyEq_logDeriv_deriv_inv_sub_one hf hne)]
    exact neg_one_le_meromorphicOrderAt_logDeriv ((hf.fun_sub (MeromorphicAt.const 1 z)).inv.deriv)

/-- Every pole of `hyperbolicLogDerivDiff f g` is at most simple (`poleMultiplicity ≤ 1`). -/
theorem poleMultiplicity_hyperbolicLogDerivDiff_le_one {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (z : ℂ) : poleMultiplicity (hyperbolicLogDerivDiff f g) z ≤ 1 := by
  refine poleMultiplicity_le_one_of_neg_one_le (meromorphic_hyperbolicLogDerivDiff hf hg) ?_
  have h2' : (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      (fun w ↦ -(iteratedDeriv 2 g w / deriv g w - 2 * deriv g w / (g w - 1))) z := by
    rw [← meromorphicOrderAt_fun_neg]; exact neg_one_le_meromorphicOrderAt_hyperbolicTerm (hg z)
  change (-1 : WithTop ℤ) ≤ meromorphicOrderAt
    ((fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1)) +
      (fun w ↦ -(iteratedDeriv 2 g w / deriv g w - 2 * deriv g w / (g w - 1)))) z
  exact (le_min (neg_one_le_meromorphicOrderAt_hyperbolicTerm (hf z)) h2').trans
    (meromorphicOrderAt_add (meromorphic_hyperbolicTerm hf z) (meromorphic_hyperbolicTerm hg z).neg)

private lemma meromorphicOrderAt_hyperbolicTerm_nonneg_of_cases {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hp_le1 : poleMultiplicity f z ≤ 1) (h1 : valueMultiplicity f (1 : ℂ) z = 0)
    (h0_le1 : valueMultiplicity f 0 z ≤ 1)
    (hram : ramificationDivisor f {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z = 0) :
    0 ≤ meromorphicOrderAt
      (fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1)) z := by
  rcases Nat.eq_zero_or_pos (poleMultiplicity f z) with hp0 | _
  · rcases (hf z).deriv.eventually_eq_zero_or_eventually_ne_zero with hd0 | hdne
    · have h0_top : meromorphicOrderAt (0 : ℂ → ℂ) z = ⊤ :=
        meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
      have hcongr : (fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1))
          =ᶠ[𝓝[≠] z] 0 := hd0.mono fun w hw ↦ by change _ = (0 : ℂ); simp [hw]
      rw [meromorphicOrderAt_congr hcongr, h0_top]; exact le_top
    · have hf_nn := meromorphicOrderAt_nonneg_of_poleMultiplicity_zero hf hp0
      let f₀ := toMeromorphicNFAt f z
      have hf₀_an := (hf z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hf_nn
      have hf₀_eq : f =ᶠ[𝓝[≠] z] f₀ := (hf z).eq_nhdsNE_toMeromorphicNFAt
      have hntop_sub1 : meromorphicOrderAt (fun w ↦ f w - 1) z ≠ ⊤ := fun htop ↦ by
        have h0' : (fun w ↦ f w - 1) =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp htop
        have hd0 : deriv f =ᶠ[𝓝[≠] z] 0 := by
          rw [show deriv f = deriv (fun w ↦ f w - 1) from funext fun _ ↦ (deriv_sub_const 1).symm]
          exact h0'.nhdsNE_deriv.mono fun w hw ↦ by simp [hw]
        obtain ⟨w, hw1, hw2⟩ := (hdne.and hd0).exists; exact hw1 hw2
      have hf_ne1 : f₀ z ≠ 1 := nf_at_ne_of_valueMultiplicity_zero hf hf_nn h1 hntop_sub1
      by_cases hdf0 : deriv f₀ z ≠ 0
      · have hd1 := hf₀_eq.nhdsNE_deriv
        have hd2 : iteratedDeriv 2 f =ᶠ[𝓝[≠] z] iteratedDeriv 2 f₀ := by
          rw [show iteratedDeriv 2 f = deriv (deriv f) from funext fun _ ↦ by
              rw [iteratedDeriv_succ, iteratedDeriv_one],
            show iteratedDeriv 2 f₀ = deriv (deriv f₀) from funext fun _ ↦ by
              rw [iteratedDeriv_succ, iteratedDeriv_one]]
          exact hd1.nhdsNE_deriv
        have hterm_eq : (fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1))
            =ᶠ[𝓝[≠] z] fun w ↦ iteratedDeriv 2 f₀ w / deriv f₀ w - 2 * deriv f₀ w / (f₀ w - 1) := by
          filter_upwards [hf₀_eq, hd1, hd2] with w hw hw1 hw2; simp [hw, hw1, hw2]
        rw [meromorphicOrderAt_congr hterm_eq]
        have hd2f₀ : AnalyticAt ℂ (iteratedDeriv 2 f₀) z := by
          rw [show iteratedDeriv 2 f₀ = deriv (deriv f₀) from funext fun _ ↦ by
            rw [iteratedDeriv_succ, iteratedDeriv_one]]
          exact hf₀_an.deriv.deriv
        exact ((hd2f₀.div hf₀_an.deriv hdf0).sub ((analyticAt_const.mul hf₀_an.deriv).div
          (hf₀_an.sub analyticAt_const) (sub_ne_zero.mpr hf_ne1))).meromorphicOrderAt_nonneg
      · push Not at hdf0
        have hntop_df₀ : analyticOrderAt (deriv f₀) z ≠ ⊤ := fun htop ↦ by
          have hdz : deriv f₀ =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
          have hd0' : deriv f =ᶠ[𝓝[≠] z] 0 := hf₀_eq.nhdsNE_deriv.trans
            (hdz.filter_mono nhdsWithin_le_nhds)
          obtain ⟨w, hw1, hw2⟩ := (hdne.and hd0').exists; exact hw1 hw2
        have hf_ne0 : f₀ z ≠ 0 := fun heq0 ↦ by
          have h1_df := Order.one_le_iff_ne_zero.mpr (hf₀_an.deriv.analyticOrderAt_ne_zero.mpr hdf0)
          have hord2 : 2 ≤ analyticOrderAt f₀ z := by
            have heq_ord := hf₀_an.analyticOrderAt_deriv_add_one
            dsimp only [f₀] at heq0; rw [heq0] at heq_ord; simp only [sub_zero] at heq_ord
            rw [← heq_ord]
            exact (by norm_num : (2 : ℕ∞) ≤ 1 + 1).trans
              (by simpa [add_comm] using add_le_add_right h1_df 1)
          cases ho : analyticOrderAt f₀ z with
          | top =>
            have h0z : f₀ =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp ho
            exact hntop_df₀ (analyticOrderAt_eq_top.mpr (h0z.deriv.mono fun w hw ↦ by simp [hw]))
          | coe n =>
            rw [ho] at hord2; have hn2 : 2 ≤ n := by exact_mod_cast hord2
            rw [valueMultiplicity_zero, divisor_apply hf.meromorphicOn (mem_univ z),
              meromorphicOrderAt_congr hf₀_eq, hf₀_an.meromorphicOrderAt_eq, ho] at h0_le1
            simp only [ENat.map_natCast, WithTop.untop₀_coe] at h0_le1; omega
        have hdiv_df_pos : 0 < (divisor (deriv f) univ)⁺ z := by
          have hpos_an := hf₀_an.deriv.analyticOrderAt_ne_zero.mpr hdf0
          rw [Function.locallyFinsuppWithin.posPart_apply,
            divisor_apply hf.deriv.meromorphicOn (mem_univ z),
            meromorphicOrderAt_congr hf₀_eq.nhdsNE_deriv, hf₀_an.deriv.meromorphicOrderAt_eq]
          cases ho : analyticOrderAt (deriv f₀) z with
          | top => exact absurd ho hntop_df₀
          | coe n =>
            rw [ho] at hpos_an; have hn : n ≠ 0 := by simpa using hpos_an
            simp only [ENat.map_natCast, WithTop.untop₀_coe, posPart_def]; omega
        have hcond1 : 0 ≤ divisor f univ z := by
          rw [divisor_apply hf.meromorphicOn (mem_univ z)]
          cases ho : meromorphicOrderAt f z with
          | top => simp
          | coe n => have := WithTop.coe_le_coe.mp (ho ▸ hf_nn); simp; omega
        have hcond2 : ∀ a ∈ ({(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} : Finset (WithTop ℂ)),
            ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0 := by
          intro a ha a₀ ha₀; subst ha₀
          simp only [Finset.mem_insert, Finset.mem_singleton, WithTop.coe_eq_coe,
            WithTop.coe_ne_top, or_false] at ha
          rcases ha with h0 | h1'
          · obtain rfl : a₀ = 0 := by simpa using h0
            have hsub0 : (fun w ↦ f w - (0 : ℂ)) =ᶠ[𝓝[≠] z] f₀ :=
              hf₀_eq.mono fun w hw ↦ by dsimp only; rw [hw, sub_zero]
            rw [divisor_apply (hf.fun_sub (Meromorphic.const 0)).meromorphicOn (mem_univ z),
              meromorphicOrderAt_congr hsub0,
              hf₀_an.meromorphicOrderAt_eq, hf₀_an.analyticOrderAt_eq_zero.mpr hf_ne0]; simp
          · obtain rfl : a₀ = 1 := by simpa using h1'
            have hsub_an : AnalyticAt ℂ (fun w ↦ f₀ w - 1) z := hf₀_an.sub analyticAt_const
            have hsub1 : (fun w ↦ f w - (1 : ℂ)) =ᶠ[𝓝[≠] z] fun w ↦ f₀ w - 1 :=
              hf₀_eq.mono fun w hw ↦ by dsimp only; rw [hw]
            rw [divisor_apply (hf.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z),
              meromorphicOrderAt_congr hsub1, hsub_an.meromorphicOrderAt_eq,
              hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hf_ne1)]
            simp
        rw [ramificationDivisor_apply_pos hcond1 hcond2] at hram; omega
  · exact meromorphicOrderAt_hyperbolicLogDeriv_nonneg_of_simple_pole (by omega)

/-- When `f` and `g` share `1` CM (`ShareValueWithWeight f g 1 ⊤`), the pole multiplicity of
`hyperbolicLogDerivDiff f g` at `z` is bounded by the indicator sum for multiple `0`-points,
multiple poles, and ramification divisors of `f` and `g` off `{0, 1, ⊤}`. -/
theorem poleMultiplicity_hyperbolicLogDerivDiff_le_sum {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hshare : ShareValueWithWeight f g (1 : ℂ) ⊤) (z : ℂ) :
    poleMultiplicity (hyperbolicLogDerivDiff f g) z ≤
      (if 2 ≤ valueMultiplicity f 0 z then 1 else 0) +
        (if 2 ≤ valueMultiplicity g 0 z then 1 else 0) +
        (if 2 ≤ poleMultiplicity f z then 1 else 0) +
        (if 2 ≤ poleMultiplicity g z then 1 else 0) +
        (ramificationDivisor f {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z).toNat +
        (ramificationDivisor g {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z).toNat := by
  have h1_eq : valueMultiplicity f (1 : ℂ) z = valueMultiplicity g (1 : ℂ) z := by
    simpa using shareValueWithWeight_iff.mp hshare z
  by_cases h1_pos : 0 < valueMultiplicity f (1 : ℂ) z
  · have := poleMultiplicity_eq_zero_of_nonneg (meromorphic_hyperbolicLogDerivDiff hf hg)
      (meromorphicOrderAt_hyperbolicLogDerivDiff_nonneg_of_one_eq h1_pos h1_eq); omega
  · have h1_f0 : valueMultiplicity f (1 : ℂ) z = 0 := Nat.eq_zero_of_not_pos h1_pos
    have h1_g0 : valueMultiplicity g (1 : ℂ) z = 0 := h1_eq ▸ h1_f0
    by_cases h_exc :
        2 ≤ valueMultiplicity f 0 z ∨ 2 ≤ valueMultiplicity g 0 z ∨
          2 ≤ poleMultiplicity f z ∨ 2 ≤ poleMultiplicity g z ∨
          0 < ramificationDivisor f {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z ∨
          0 < ramificationDivisor g {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z
    · have hle1 := poleMultiplicity_hyperbolicLogDerivDiff_le_one hf hg z
      rcases h_exc with h | h | h | h | h | h
      · have : (if 2 ≤ valueMultiplicity f 0 z then 1 else 0) = 1 := ite_eq_left h; omega
      · have : (if 2 ≤ valueMultiplicity g 0 z then 1 else 0) = 1 := ite_eq_left h; omega
      · have : (if 2 ≤ poleMultiplicity f z then 1 else 0) = 1 := ite_eq_left h; omega
      · have : (if 2 ≤ poleMultiplicity g z then 1 else 0) = 1 := ite_eq_left h; omega
      · have : 1 ≤ (ramificationDivisor f {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z).toNat :=
          by omega
        omega
      · have : 1 ≤ (ramificationDivisor g {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z).toNat :=
          by omega
        omega
    · push Not at h_exc
      rcases h_exc with ⟨hf0_le, hg0_le, hpf_le, hpg_le, hrf_le, hrg_le⟩
      have hnn_f := meromorphicOrderAt_hyperbolicTerm_nonneg_of_cases hf (by omega) h1_f0
        (by omega) (le_antisymm hrf_le (ramificationDivisor_nonneg f _ z))
      have hnn_g := meromorphicOrderAt_hyperbolicTerm_nonneg_of_cases hg (by omega) h1_g0
        (by omega) (le_antisymm hrg_le (ramificationDivisor_nonneg g _ z))
      have hnn_g' : 0 ≤ meromorphicOrderAt
          (fun w ↦ -(iteratedDeriv 2 g w / deriv g w - 2 * deriv g w / (g w - 1))) z := by
        rw [← meromorphicOrderAt_fun_neg]; exact hnn_g
      have hnn : 0 ≤ meromorphicOrderAt (hyperbolicLogDerivDiff f g) z := by
        change 0 ≤ meromorphicOrderAt
          ((fun w ↦ iteratedDeriv 2 f w / deriv f w - 2 * deriv f w / (f w - 1)) +
            (fun w ↦ -(iteratedDeriv 2 g w / deriv g w - 2 * deriv g w / (g w - 1)))) z
        exact (le_min hnn_f hnn_g').trans
          (meromorphicOrderAt_add (meromorphic_hyperbolicTerm hf z)
            (meromorphic_hyperbolicTerm hg z).neg)
      have := poleMultiplicity_eq_zero_of_nonneg (meromorphic_hyperbolicLogDerivDiff hf hg) hnn
      omega

/-- Integrated pole-counting bound for `hyperbolicLogDerivDiff` when `f` and `g` share `1` CM. -/
theorem logCounting_hyperbolicLogDerivDiff_top_le {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hshare : ShareValueWithWeight f g (1 : ℂ) ⊤) {r : ℝ} (hr : 1 ≤ r) :
    logCounting (hyperbolicLogDerivDiff f g) ⊤ r ≤
      reducedFilteredLogCounting f 0 (2 ≤ ·) r + reducedFilteredLogCounting g 0 (2 ≤ ·) r +
        reducedFilteredLogCounting f ⊤ (2 ≤ ·) r + reducedFilteredLogCounting g ⊤ (2 ≤ ·) r +
        ramificationCounting f {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} r +
        ramificationCounting g {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} r := by
  have hdiv : (divisor (hyperbolicLogDerivDiff f g) univ)⁻ ≤
      reducedFilterDivisor (valueDivisor f 0) (2 ≤ ·) +
        reducedFilterDivisor (valueDivisor g 0) (2 ≤ ·) +
        reducedFilterDivisor (valueDivisor f ⊤) (2 ≤ ·) +
        reducedFilterDivisor (valueDivisor g ⊤) (2 ≤ ·) +
        ramificationDivisor f {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} +
        ramificationDivisor g {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} := fun z ↦ by
    have hpt := poleMultiplicity_hyperbolicLogDerivDiff_le_sum hf hg hshare z
    have hpz : (divisor (hyperbolicLogDerivDiff f g) univ)⁻ z =
        (poleMultiplicity (hyperbolicLogDerivDiff f g) z : ℤ) := by
      rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega
    have hred : ∀ (u : ℂ → ℂ) (a : WithTop ℂ),
        reducedFilterDivisor (valueDivisor u a) (2 ≤ ·) z =
          if 2 ≤ valueMultiplicity u a z then (1 : ℤ) else 0 := fun u a ↦ by
      rw [reducedFilterDivisor_valueDivisor_apply]
      split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1.2 h2; exact absurd ⟨by omega, h2⟩ h1; rfl]
    have hrf : ramificationDivisor f {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z =
        ((ramificationDivisor f {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z).toNat : ℤ) :=
      (Int.toNat_of_nonneg (ramificationDivisor_nonneg f _ z)).symm
    have hrg : ramificationDivisor g {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z =
        ((ramificationDivisor g {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z).toNat : ℤ) :=
      (Int.toNat_of_nonneg (ramificationDivisor_nonneg g _ z)).symm
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
    rw [hpz, hred f 0, hred g 0, hred f ⊤, hred g ⊤, hrf, hrg]
    have hpt' : ((poleMultiplicity (hyperbolicLogDerivDiff f g) z : ℕ) : ℤ) ≤
        ((if 2 ≤ valueMultiplicity f 0 z then 1 else 0) +
          (if 2 ≤ valueMultiplicity g 0 z then 1 else 0) +
          (if 2 ≤ poleMultiplicity f z then 1 else 0) +
          (if 2 ≤ poleMultiplicity g z then 1 else 0) +
          (ramificationDivisor f {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z).toNat +
          (ramificationDivisor g {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤} z).toNat : ℕ) := by
      exact_mod_cast hpt
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hpt'
    rw [valueMultiplicity_top, ← poleMultiplicity_def,
      valueMultiplicity_top, ← poleMultiplicity_def]
    exact hpt'
  have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  simp only [map_add, Pi.add_apply] at hlog
  simpa only [logCounting_top, reducedFilteredLogCounting_def, ramificationCounting_def] using hlog

end AuxiliaryFunctions

end ValueDistribution
