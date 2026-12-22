/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.SingularODE

import PaperLib.Analysis.ODE.DegenerateWavefront.QuadratureEquiv
import PaperLib.Analysis.ODE.DegenerateWavefront.TailAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Positive-Diffusivity Semi-Wavefronts Connecting `q` at a Finite Left Endpoint to `p` at `+∞`

Existence, uniqueness up to horizontal shift, minimal-speed threshold, left-endpoint slope
asymptotics, and right-tail classical-versus-sharp regularity for non-increasing Kirchhoff
semi-wavefronts `φ` on `(ξ_q, +∞)` connecting `φ(ξ_q⁺) = q` to `φ(+∞) = p` (`p < q`) under
positive interior diffusivity `D > 0` on `(p, q)` and positive reaction `g > 0` on `(p, q]` with
`g p = 0`.

## Main declarations

* `ODE.IsPosSemiWavefrontTo`, `ODE.isPosSemiWavefrontTo_def`, `ODE.isPosSemiWavefrontTo_iff`,
  `ODE.IsPosSemiWavefrontTo.comp_sub`, `ODE.semiWavefrontTo_tendsto_flux_comp_sub`: predicate and
  horizontal translation invariance for positive-diffusivity semi-wavefronts on `(ξ_q, +∞)`.
* `ODE.semiWavefrontTo_flux_reduction`: forward reduction of any semi-wavefront to
  `ODE.singularFlux`, strict monotonicity on `{φ > p}`, and the infinite-versus-finite right-tail
  dichotomy.
* `ODE.exists_semiWavefrontTo_of_singularFlux_left_zero`: backward quadrature reconstruction of a
  semi-wavefront from any terminal flux `ℓ ≤ 0` with `singularFlux p q h D g c ℓ p = 0`.
* `ODE.semiWavefrontTo_shift_unique`: horizontal shift uniqueness given equal limiting flux `ℓ` at
  the finite left endpoint `ξ_q⁺`.
* `ODE.exists_semiWavefrontTo_threshold`: critical speed threshold `c_*`, sharp lower and upper
  speed bounds, existence equivalence `c_* ≤ c`, and shooting parameterization `ℓ ∈ [β(c), 0]`
  for `c > c_*`.
* `ODE.semiWavefrontTo_slope_left`: exact limiting slope `φ'(ξ_q⁺)` at a degenerate left
  boundary `D q = 0` (`g q > 0`).
* `ODE.semiWavefrontTo_strict_and_classical_of_pos_left`,
  `ODE.semiWavefrontTo_classical_of_gt_threshold`, `ODE.semiWavefrontTo_sharp_of_eq_threshold`:
  right-tail strict monotonicity, classical regularity, and sharp-wavefront classification at `p`.

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace ODE

/-! ### 1. Semi-Wavefront Predicate and Translation Invariance -/

section Definition

/-- Positive-diffusivity semi-wavefront connecting `q` at finite left endpoint `ξ_q⁺` to `p` at
`+∞`: a non-increasing Kirchhoff traveling-wave solution on `(ξ_q, +∞)` valued in `[p, q]` with
`φ(ξ_q⁺) = q` and `φ(+∞) = p`. -/
def IsPosSemiWavefrontTo (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_q : ℝ)
    (φ : ℝ → ℝ) : Prop :=
  IsKirchhoffTWSol p q hpq f D g c (Ioi ξ_q) φ ∧ AntitoneOn φ (Ioi ξ_q) ∧
    Tendsto φ (𝓝[>] ξ_q) (𝓝 q) ∧ Tendsto φ atTop (𝓝 p)

/-- Definitional expansion of `ODE.IsPosSemiWavefrontTo`. -/
theorem isPosSemiWavefrontTo_def (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_q : ℝ)
    (φ : ℝ → ℝ) :
    IsPosSemiWavefrontTo p q hpq f D g c ξ_q φ =
      (IsKirchhoffTWSol p q hpq f D g c (Ioi ξ_q) φ ∧ AntitoneOn φ (Ioi ξ_q) ∧
        Tendsto φ (𝓝[>] ξ_q) (𝓝 q) ∧ Tendsto φ atTop (𝓝 p)) := rfl

@[simp, grind =]
theorem isPosSemiWavefrontTo_iff {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_q : ℝ}
    {φ : ℝ → ℝ} :
    IsPosSemiWavefrontTo p q hpq f D g c ξ_q φ ↔
      IsKirchhoffTWSol p q hpq f D g c (Ioi ξ_q) φ ∧ AntitoneOn φ (Ioi ξ_q) ∧
        Tendsto φ (𝓝[>] ξ_q) (𝓝 q) ∧ Tendsto φ atTop (𝓝 p) := Iff.rfl

private lemma tendsto_sub_nhdsGT (ξ_q τ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ξ - τ) (𝓝[>] (ξ_q + τ)) (𝓝[>] ξ_q) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun ξ (hξ : ξ_q + τ < ξ) ↦ by
    change ξ_q < ξ - τ; linarith⟩
  have h1 : Tendsto (fun ξ : ℝ ↦ ξ - τ) (𝓝 (ξ_q + τ)) (𝓝 (ξ_q + τ - τ)) :=
    (continuous_id.sub continuous_const).continuousAt.tendsto
  rw [add_sub_cancel_right] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- Horizontal translation invariance of `ODE.IsPosSemiWavefrontTo`: shifting `φ` right by `τ`
produces a semi-wavefront on `(ξ_q + τ, +∞)`. -/
theorem IsPosSemiWavefrontTo.comp_sub {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_q : ℝ}
    {φ : ℝ → ℝ} (hφ : IsPosSemiWavefrontTo p q hpq f D g c ξ_q φ) (τ : ℝ) :
    IsPosSemiWavefrontTo p q hpq f D g c (ξ_q + τ) (fun ξ ↦ φ (ξ - τ)) := by
  let φ_τ : ℝ → ℝ := fun ξ ↦ φ (ξ - τ)
  have hsub_map : MapsTo (fun ξ : ℝ ↦ ξ - τ) (Ioi (ξ_q + τ)) (Ioi ξ_q) := fun ξ hξ ↦ by
    change ξ_q < ξ - τ; linarith [show ξ_q + τ < ξ from hξ]
  have hderiv_eq : ∀ ξ : ℝ, deriv φ_τ ξ = deriv φ (ξ - τ) := fun ξ ↦ by
    simpa [φ_τ] using deriv_comp_sub_const φ τ ξ
  have hsol : IsKirchhoffTWSol p q hpq f D g c (Ioi (ξ_q + τ)) φ_τ := by
    rw [isKirchhoffTWSol_iff, isDegenerateTWSol_iff]
    refine ⟨⟨hφ.1.1.1.comp (continuous_id.sub continuous_const).continuousOn hsub_map,
      fun ξ hξ ↦ hφ.1.1.2.1 (ξ - τ) (hsub_map hξ), ?_, fun x y hxy ↦ ?_,
      fun ψ hψ hcpt hsupp ↦ ?_⟩, fun x y hxy ↦ ?_⟩
    · have hmp : MeasurePreserving (fun ξ : ℝ ↦ ξ - τ) volume volume :=
        measurePreserving_sub_right volume τ
      have hemb : MeasurableEmbedding (fun ξ : ℝ ↦ ξ - τ) :=
        (MeasurableEquiv.subRight τ).measurableEmbedding
      have hpre : (fun ξ : ℝ ↦ ξ - τ) ⁻¹' Ioi ξ_q = Ioi (ξ_q + τ) := by
        ext ξ; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hmpr := hpre ▸ hmp.restrict_preimage_emb hemb (Ioi ξ_q)
      filter_upwards [hmpr.quasiMeasurePreserving.ae hφ.1.1.2.2.1] with ξ hd
      exact hd.comp ξ ((hasDerivAt_id' ξ).sub_const τ).differentiableAt
    · have hxy' : uIcc (x - τ) (y - τ) ⊆ Ioi ξ_q := fun s hs ↦ by
        have hs' : s + τ ∈ uIcc x y := by
          simp only [mem_uIcc] at hs ⊢
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        have hmem := hsub_map (hxy hs')
        dsimp only at hmem; rwa [add_sub_cancel_right] at hmem
      have hint := (hφ.1.1.2.2.2.1 (x - τ) (y - τ) hxy').comp_sub_right τ
      rw [sub_add_cancel, sub_add_cancel] at hint
      exact hint.congr fun ξ _ ↦ by dsimp only [φ_τ]; rw [hderiv_eq ξ]
    · let χ : ℝ → ℝ := fun t ↦ ψ (t + τ)
      have hχ_cd : ContDiff ℝ ∞ χ := hψ.comp (contDiff_id.add contDiff_const)
      have hχ_cpt : HasCompactSupport χ := by
        simpa [χ, Function.comp_def] using
          hcpt.comp_homeomorph (Homeomorph.addRight τ)
      have hχ_supp : tsupport χ ⊆ Ioi ξ_q := by
        intro t ht
        have hts : tsupport χ = (fun s : ℝ ↦ s + τ) ⁻¹' tsupport ψ :=
          tsupport_comp_eq_preimage ψ (Homeomorph.addRight τ)
        rw [hts, mem_preimage] at ht
        have hmem := hsupp ht
        change ξ_q < t; linarith [show ξ_q + τ < t + τ from hmem]
      have hweak := hφ.1.1.2.2.2.2 χ hχ_cd hχ_cpt hχ_supp
      rw [← integral_sub_right_eq_self _ τ] at hweak
      refine hweak ▸ integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hdχ : deriv χ (ξ - τ) = deriv ψ ξ := by
        have h1 : deriv χ (ξ - τ) = deriv ψ ((ξ - τ) + τ) := by
          simpa [χ] using deriv_comp_add_const ψ τ (ξ - τ)
        rwa [sub_add_cancel] at h1
      dsimp only [φ_τ, χ]
      rw [hderiv_eq ξ, hdχ, sub_add_cancel]
    · have hxy' : uIcc (x - τ) (y - τ) ⊆ Ioi ξ_q := fun s hs ↦ by
        have hs' : s + τ ∈ uIcc x y := by
          simp only [mem_uIcc] at hs ⊢
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        have hmem := hsub_map (hxy hs')
        dsimp only at hmem; rwa [add_sub_cancel_right] at hmem
      have hkir := hφ.1.2 (x - τ) (y - τ) hxy'
      dsimp only [φ_τ]
      rw [hkir, ← intervalIntegral.integral_comp_sub_right (fun s ↦ D (φ s) * deriv φ s) τ]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by rw [hderiv_eq ξ]
  refine ⟨hsol, fun x hx y hy hxy ↦ hφ.2.1 (hsub_map hx) (hsub_map hy) (by linarith),
    hφ.2.2.1.comp (tendsto_sub_nhdsGT ξ_q τ),
    hφ.2.2.2.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩

/-- Horizontal translation preserves the limiting diffusive flux at the finite left endpoint. -/
theorem semiWavefrontTo_tendsto_flux_comp_sub {D φ : ℝ → ℝ} {ξ_q ℓ : ℝ} (τ : ℝ)
    (hflux : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 ℓ)) :
    Tendsto (fun ξ ↦ D (φ (ξ - τ)) * deriv (fun s ↦ φ (s - τ)) ξ) (𝓝[>] (ξ_q + τ)) (𝓝 ℓ) :=
  (hflux.comp (tendsto_sub_nhdsGT ξ_q τ)).congr' (Eventually.of_forall fun ξ ↦ by
    dsimp only [Function.comp_def]; rw [deriv_comp_sub_const φ τ ξ])

end Definition

/-! ### 2. Private Analytic and Quadrature Helpers -/

section Helpers

private lemma continuousOn_h_of_contDiffOn {p q : ℝ} (hpq : p < q) {f h : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ) :
    ContinuousOn h (Icc p q) :=
  (hf1.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl).congr fun ρ hρ ↦
    ((hf_deriv ρ hρ).derivWithin ((uniqueDiffOn_Icc hpq) ρ hρ)).symm

private lemma isClassicalTWOn_congr_open {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {U : Set ℝ}
    {φ₁ φ₂ : ℝ → ℝ} (hU : IsOpen U) (heq : EqOn φ₁ φ₂ U)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c U φ₁) : IsClassicalTWOn a₀ b₀ h D g c U φ₂ := by
  have hev : ∀ ξ ∈ U, φ₁ =ᶠ[𝓝 ξ] φ₂ := fun ξ hξ ↦ eventually_of_mem (hU.mem_nhds hξ) heq
  refine ⟨fun ξ hξ ↦ heq hξ ▸ hφ.1 ξ hξ,
    fun ξ hξ ↦ (hφ.2.1 ξ hξ).congr_of_eventuallyEq (hev ξ hξ).symm,
    fun x y hxy hsub ↦ (hφ.2.2.1 x y hxy hsub).congr fun ξ hξ ↦ ?_, ?_⟩
  · have hξU := hsub (by simpa only [uIcc_of_le hxy] using hξ)
    dsimp only; rw [heq hξU, (hev ξ hξU).deriv_eq]
  · filter_upwards [hφ.2.2.2, ae_restrict_mem hU.measurableSet] with ξ hξ_d hξU
    have hevZ : (fun τ ↦ D (φ₂ τ) * deriv φ₂ τ) =ᶠ[𝓝 ξ] (fun τ ↦ D (φ₁ τ) * deriv φ₁ τ) :=
      eventually_of_mem (hU.mem_nhds hξU) fun τ hτ ↦ by
        dsimp only; rw [heq hτ, (hev τ hτ).deriv_eq]
    rw [heq hξU, (hev ξ hξU).deriv_eq] at hξ_d; exact hξ_d.congr_of_eventuallyEq hevZ

private lemma isSharpAtLiteral_congr_open {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    {φ₁ φ₂ : ℝ → ℝ} {ℓ : ℝ} (hI : IsOpen I) (heq : EqOn φ₁ φ₂ I)
    (hsh : IsSharpAtLiteral a₀ b₀ h D g c I φ₁ ℓ) :
    IsSharpAtLiteral a₀ b₀ h D g c I φ₂ ℓ := by
  obtain ⟨ξ, hξ, hval, hnd, hcl⟩ := hsh
  have hev : φ₁ =ᶠ[𝓝 ξ] φ₂ := eventually_of_mem (hI.mem_nhds hξ) heq
  refine ⟨ξ, hξ, heq hξ ▸ hval, fun hd ↦ hnd (hd.congr_of_eventuallyEq hev),
    isClassicalTWOn_congr_open (hI.sdiff isClosed_singleton) (heq.mono sdiff_subset) hcl⟩

private lemma tendsto_profileOfFlux_atTop_of_not_bddAbove {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z)
    (hnba : ¬ BddAbove (quadratureDomain D z p q)) :
    Tendsto (profileOfFlux D z p q) atTop (𝓝 p) := by
  let T := quadratureCoord D z p q; let J := quadratureDomain D z p q
  have hanti := strictAntiOn_quadratureCoord hpq hD hD_pos hz
  have hc := isConnected_quadratureDomain hpq hD hz
  rw [Metric.tendsto_nhds]; intro ε hε
  let r₀ := min ((p + q) / 2) (p + ε / 2)
  have hr₀ : r₀ ∈ Ioo p q := ⟨lt_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith)⟩
  refine eventually_of_mem (Ioi_mem_atTop (T r₀)) fun ξ hξ ↦ ?_
  obtain ⟨y, hy, hgt⟩ := not_bddAbove_iff.mp hnba ξ
  have hξJ : ξ ∈ J := hc.Icc_subset ⟨r₀, hr₀, rfl⟩ hy ⟨hξ.le, hgt.le⟩
  have hφξ := profileOfFlux_mem_Ioo D z p q hξJ
  have hlt_r₀ : profileOfFlux D z p q ξ < r₀ := by
    by_contra hge; push Not at hge
    exact hξ.not_ge ((quadratureCoord_profileOfFlux D z p q hξJ) ▸ hanti.antitoneOn hr₀ hφξ hge)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hφξ.1], by linarith [min_le_right ((p + q) / 2) (p + ε / 2)]⟩

private lemma quadratureLeftEReal_eq_coe_csInf {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hbb : BddBelow (quadratureDomain D z p q)) :
    quadratureLeftEReal D z p q = ((sInf (quadratureDomain D z p q) : ℝ) : EReal) ∧
      sInf (quadratureDomain D z p q) < 0 := by
  let J := quadratureDomain D z p q
  have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  have hc := isConnected_quadratureDomain hpq hD hz
  have hlt := (bot_lt_quadratureLeftEReal_iff hpq).mpr hbb
  have h0 : quadratureLeftEReal D z p q ≤ (0 : EReal) :=
    sInf_le ⟨0, zero_mem_quadratureDomain hpq, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, quadratureLeftEReal D z p q = m := by
    cases h : quadratureLeftEReal D z p q
    · exact False.elim (hlt.ne' h)
    · exact ⟨_, rfl⟩
    · exact False.elim (not_lt_of_ge h0 (h ▸ EReal.coe_lt_top 0))
  have hmeq : m = sInf J := le_antisymm
    (le_csInf hc.nonempty fun x hx ↦ EReal.coe_le_coe_iff.mp (hm ▸ sInf_le ⟨x, hx, rfl⟩))
    (EReal.coe_le_coe_iff.mp (hm ▸ le_sInf fun e ⟨x, hx, he⟩ ↦
      he ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbb hx)))
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho 0 (zero_mem_quadratureDomain hpq)
  have hneg : sInf J < 0 :=
    (csInf_le hbb (hb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
      linarith : -(δ / 2) ∈ Metric.ball 0 δ))).trans_lt (by linarith)
  exact ⟨by rw [hm, hmeq], hneg⟩

private lemma quadratureDomain_eq_Ioi_of_bddBelow_not_bddAbove {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hbb : BddBelow (quadratureDomain D z p q))
    (hnba : ¬ BddAbove (quadratureDomain D z p q)) :
    quadratureDomain D z p q = Ioi (sInf (quadratureDomain D z p q)) := by
  have hL := (quadratureLeftEReal_eq_coe_csInf hpq hD hD_pos hz hbb).1
  have hR : quadratureRightEReal D z p q = ⊤ :=
    eq_top_iff.mpr (not_lt.mp fun hlt ↦ hnba ((quadratureRightEReal_lt_top_iff hpq).mp hlt))
  ext ξ
  simp only [mem_quadratureDomain_iff_ereal hpq hD hD_pos hz, hL, hR, EReal.coe_lt_coe_iff,
    EReal.coe_lt_top, and_true, mem_Ioi]

private lemma quadratureDomain_eq_Ioo_of_bddBelow_bddAbove {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hbb : BddBelow (quadratureDomain D z p q))
    (hba : BddAbove (quadratureDomain D z p q)) :
    sInf (quadratureDomain D z p q) < 0 ∧ 0 < sSup (quadratureDomain D z p q) ∧
      quadratureDomain D z p q =
        Ioo (sInf (quadratureDomain D z p q)) (sSup (quadratureDomain D z p q)) := by
  let J := quadratureDomain D z p q; have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  have hcJ := isConnected_quadratureDomain hpq hD hz
  have hmem : ∀ ξ ∈ J, sInf J < ξ ∧ ξ < sSup J := fun ξ hξ ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho ξ hξ
    exact ⟨(csInf_le hbb (hb (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
        linarith))).trans_lt (by linarith),
      (lt_add_of_pos_right ξ (half_pos hδ)).trans_le (le_csSup hba (hb (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        linarith)))⟩
  refine ⟨(hmem 0 (zero_mem_quadratureDomain hpq)).1, (hmem 0 (zero_mem_quadratureDomain hpq)).2,
    Set.ext fun ξ ↦ ⟨fun hξ ↦ hmem ξ hξ, fun hξ ↦ ?_⟩⟩
  obtain ⟨x, hx, hlt⟩ := (isGLB_lt_iff (isGLB_csInf hcJ.nonempty hbb)).mp hξ.1
  obtain ⟨y, hy, hgt⟩ := (lt_isLUB_iff (isLUB_csSup hcJ.nonempty hba)).mp hξ.2
  exact hcJ.Icc_subset hx hy ⟨hlt.le, hgt.le⟩

private lemma not_bddAbove_quadratureDomain_of_Ioi {p q ξ_q c : ℝ} {h D g φ z : ℝ → ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hcl : IsClassicalTWOn p q h D g c (Ioi ξ_q) φ) (hneg : ∀ ξ ∈ Ioi ξ_q, deriv φ ξ < 0)
    (him : φ '' Ioi ξ_q = Ioo p q) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz_eq : ∀ ξ ∈ Ioi ξ_q, z (φ ξ) = D (φ ξ) * deriv φ ξ) :
    ¬ BddAbove (quadratureDomain D z p q) := by
  obtain ⟨-, hdom, -⟩ := invFunOn_eq_add_quadratureCoord hpq isOpen_Ioi isConnected_Ioi
    hD hD_pos hcl hneg him hz hz_eq
  rintro ⟨M, hM⟩
  let ξ_m := Function.invFunOn φ (Ioi ξ_q) ((p + q) / 2)
  let ξ := max ξ_q (ξ_m + M) + 1
  have hξ : ξ ∈ Ioi ξ_q := show ξ_q < ξ by dsimp [ξ]; linarith [le_max_left ξ_q (ξ_m + M)]
  have hle : ξ - ξ_m ≤ M := hM ((hdom ξ).mp hξ)
  dsimp [ξ] at hle; linarith [le_max_right ξ_q (ξ_m + M)]

private lemma bddAbove_quadratureDomain_of_Ioo {p q ξ_q ξ_p c : ℝ} {h D g φ z : ℝ → ℝ}
    (hpq : p < q) (hξ : ξ_q < ξ_p) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hcl : IsClassicalTWOn p q h D g c (Ioo ξ_q ξ_p) φ)
    (hneg : ∀ ξ ∈ Ioo ξ_q ξ_p, deriv φ ξ < 0) (him : φ '' Ioo ξ_q ξ_p = Ioo p q)
    (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz_eq : ∀ ξ ∈ Ioo ξ_q ξ_p, z (φ ξ) = D (φ ξ) * deriv φ ξ) :
    BddAbove (quadratureDomain D z p q) := by
  obtain ⟨-, hdom, -⟩ := invFunOn_eq_add_quadratureCoord hpq isOpen_Ioo (isConnected_Ioo hξ)
    hD hD_pos hcl hneg him hz hz_eq
  let ξ_m := Function.invFunOn φ (Ioo ξ_q ξ_p) ((p + q) / 2)
  refine ⟨ξ_p - ξ_m, fun t ht ↦ ?_⟩
  have hmem : t + ξ_m ∈ Ioo ξ_q ξ_p :=
    (hdom (t + ξ_m)).mpr (by dsimp [ξ_m]; simpa only [add_sub_cancel_right] using ht)
  linarith [hmem.2]

private lemma derivWithin_right_nonpos {p q : ℝ} (hpq : p < q) {D : ℝ → ℝ}
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDq : D q = 0) :
    derivWithin D (Icc p q) q ≤ 0 := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp ((hD1.differentiableOn one_ne_zero q
    (right_mem_Icc.mpr hpq.le)).hasDerivWithinAt)).mono_left
    (nhdsWithin_mono q (s := Ioo p q) (t := Icc p q \ {q})
      fun r hr ↦ ⟨Ioo_subset_Icc_self hr, ne_of_lt hr.2⟩)
  rw [nhdsWithin_Ioo_eq_nhdsLT hpq] at hslope
  refine le_of_tendsto hslope (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦ ?_)
  rw [slope_def_field, hDq, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hD_pos r hr).le (sub_nonpos.mpr hr.2.le)

private lemma derivWithin_left_nonneg {p q : ℝ} (hpq : p < q) {D : ℝ → ℝ}
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : D p = 0) :
    0 ≤ derivWithin D (Icc p q) p := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp ((hD1.differentiableOn one_ne_zero p
    (left_mem_Icc.mpr hpq.le)).hasDerivWithinAt)).mono_left
    (nhdsWithin_mono p (s := Ioo p q) (t := Icc p q \ {p})
      fun r hr ↦ ⟨Ioo_subset_Icc_self hr, ne_of_gt hr.1⟩)
  rw [nhdsWithin_Ioo_eq_nhdsGT hpq] at hslope
  refine ge_of_tendsto hslope (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦ ?_)
  rw [slope_def_field, hDp, sub_zero]
  exact div_nonneg (hD_pos r hr).le (sub_pos.mpr hr.1).le

private lemma tendsto_flux_div_invFunOn_congr {p q : ℝ} {D φ z : ℝ → ℝ} {I : Set ℝ}
    {l l' : Filter ℝ} (him : φ '' I = Ioo p q) (hz_eq : ∀ ξ ∈ I, D (φ ξ) * deriv φ ξ = z (φ ξ))
    (hIoo : Ioo p q ∈ l') (hlim : Tendsto (fun r ↦ z r / D r) l' l) :
    Tendsto (fun r ↦ (D (Function.invFunOn φ I r |> φ) *
      deriv φ (Function.invFunOn φ I r)) / D (Function.invFunOn φ I r |> φ)) l' l :=
  hlim.congr' (eventually_of_mem hIoo fun r hr ↦ by
    have hrim : r ∈ φ '' I := by rw [him]; exact hr
    dsimp only; rw [hz_eq _ (Function.invFunOn_mem hrim), Function.invFunOn_eq hrim])

end Helpers

/-! ### 3. Forward Reduction and Right-Tail Dichotomy -/

section ForwardReduction

/-- **Structure and forward flux reduction of a positive-diffusivity semi-wavefront**: any
non-increasing Kirchhoff semi-wavefront `φ` on `(ξ_q, +∞)` connecting `q` to `p` satisfies
`φ < q` throughout `(ξ_q, +∞)`, `φ' < 0` wherever `p < φ`, reduces on `{φ > p}` to the canonical
first-order flux `ODE.singularFlux p q h D g c ℓ` with `ℓ ≤ 0` and `singularFlux ... p = 0`, and
either remains strictly above `p` on all of `(ξ_q, +∞)` or reaches `p` at a finite point
`ξ_p > ξ_q` and stays identically `p` on `[ξ_p, +∞)`. -/
theorem semiWavefrontTo_flux_reduction {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    {c ξ_q : ℝ} {φ : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hg_pos : ∀ r ∈ Ioc p q, 0 < g r)
    (hφ : IsPosSemiWavefrontTo p q hpq.le f D g c ξ_q φ) :
    (∀ ξ ∈ Ioi ξ_q, φ ξ < q) ∧
      (∀ ξ ∈ Ioi ξ_q, p < φ ξ → φ ξ < q → deriv φ ξ < 0) ∧
      (∃ ℓ ≤ 0, Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 ℓ) ∧
        singularFlux p q h D g c ℓ p = 0 ∧
        ∀ ξ ∈ Ioi ξ_q, p < φ ξ → D (φ ξ) * deriv φ ξ = singularFlux p q h D g c ℓ (φ ξ)) ∧
      (((∀ ξ ∈ Ioi ξ_q, p < φ ξ) ∧ φ '' Ioi ξ_q = Ioo p q ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) atTop (𝓝 0)) ∨
        (∃ ξ_p ∈ Ioi ξ_q, (∀ ξ ∈ Ioo ξ_q ξ_p, p < φ ξ) ∧ (∀ ξ ∈ Ici ξ_p, φ ξ = p) ∧
          φ '' Ioo ξ_q ξ_p = Ioo p q ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_p) (𝓝 0))) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ioc_self hr))
  have hgq : 0 < g q := hg_pos q ⟨hpq, le_rfl⟩
  have hlt_q : ∀ ξ ∈ Ioi ξ_q, φ ξ < q := fun ξ₀ hξ₀ ↦
    lt_of_le_of_ne (hφ.1.1.2.1 ξ₀ hξ₀).2 fun heq ↦
      not_isDegenerateTWSol_of_constant_on_Ioo hξ₀ Ioo_subset_Ioi_self
        (fun τ hτ ↦ le_antisymm (hφ.1.1.2.1 τ hτ.1).2 (heq ▸ hφ.2.1 hτ.1 hξ₀ hτ.2.le))
        hgq.ne' hφ.1.1
  by_cases hall : ∀ ξ ∈ Ioi ξ_q, p < φ ξ
  · have him : φ '' Ioi ξ_q = Ioo p q := by
      ext r; constructor
      · rintro ⟨ξ, hξ, rfl⟩; exact ⟨hall ξ hξ, hlt_q ξ hξ⟩
      · intro hr
        obtain ⟨ξ₁, hξ₁_gt, hξ₁⟩ :=
          ((hφ.2.2.1.eventually (Ioi_mem_nhds hr.2)).and self_mem_nhdsWithin).exists
        obtain ⟨ξ₂, hξ₂_lt, hξ₁₂⟩ :=
          ((hφ.2.2.2.eventually (Iio_mem_nhds hr.1)).and (Ioi_mem_atTop ξ₁)).exists
        have hIcc_sub : Icc ξ₁ ξ₂ ⊆ Ioi ξ_q := fun τ hτ ↦ hξ₁.trans_le hτ.1
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' hξ₁₂.le (hφ.1.1.1.mono hIcc_sub)
          ⟨hξ₂_lt.le, hξ₁_gt.le⟩
        exact ⟨ξ, hIcc_sub hξ_mem, hξ_eq⟩
    have hD_ne : ∀ ξ ∈ Ioi ξ_q, D (φ ξ) ≠ 0 := fun ξ hξ ↦ (hD_pos _ ⟨hall ξ hξ, hlt_q ξ hξ⟩).ne'
    have hg_ne : ∀ ξ ∈ Ioi ξ_q, g (φ ξ) ≠ 0 := fun ξ hξ ↦
      (hg_pos _ ⟨hall ξ hξ, (hlt_q ξ hξ).le⟩).ne'
    have hneg := deriv_neg_of_isKirchhoffTWSol_antitoneOn hpq isOpen_Ioi hf1 hf_deriv hD1 hg
      hφ.1 hφ.2.1 hD_ne hg_ne
    have hcl := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioi Subset.rfl hf1 hf_deriv hD1 hg
      hφ.1 hD_ne).isClassicalTWOn isOpen_Ioi hh hD1.continuousOn hg
    obtain ⟨z, hzsol, hz_eq, hzp_lim, hzq_lim⟩ := exists_isFirstOrderFluxSol_of_isKirchhoffTWSol
      hpq isOpen_Ioi isConnected_Ioi hf1 hf_deriv hD1 hg Subset.rfl hh hD_pos hφ.1 hneg him
    have hstrict := strictAntiOn_of_isConnected_deriv_neg isConnected_Ioi hcl.2.1 hneg
    have hflux_q :=
      (tendsto_comp_invFunOn_nhdsLT_Ioi_iff (F := fun ξ ↦ D (φ ξ) * deriv φ ξ) hstrict him).mp
        hzq_lim
    have hflux_p :=
      (tendsto_comp_invFunOn_nhdsGT_Ioi_iff (F := fun ξ ↦ D (φ ξ) * deriv φ ξ) hstrict him).mp
        hzp_lim
    have hnba := not_bddAbove_quadratureDomain_of_Ioi hpq hD1.continuousOn hD_pos hcl hneg him
      hzsol hz_eq
    have hzp0 : z p = 0 := flux_left_eq_zero_of_not_bddAbove hpq hD1.continuousOn
      (fun r hr ↦ (hD_pos r hr).le) hzsol hnba
    have hℓ_le : z q ≤ 0 := hzsol.nonpos hpq (right_mem_Icc.mpr hpq.le)
    have heq_sf := eqOn_singularFlux hpq hh hD1.continuousOn hg hdg c hℓ_le hzsol.1 hzsol.2 rfl
    refine ⟨hlt_q, fun ξ hξ _ _ ↦ hneg ξ hξ,
      ⟨z q, hℓ_le, hflux_q, (heq_sf (left_mem_Icc.mpr hpq.le)).symm.trans hzp0,
        fun ξ hξ _ ↦ by
          rw [← hz_eq ξ hξ, heq_sf (Ioo_subset_Icc_self ⟨hall ξ hξ, hlt_q ξ hξ⟩)]⟩,
      Or.inl ⟨hall, him, hzp0 ▸ hflux_p⟩⟩
  · push Not at hall; obtain ⟨ξ₀, hξ₀, hφξ₀⟩ := hall
    let S : Set ℝ := {ξ ∈ Ioi ξ_q | p < φ ξ}
    have hS_ne : S.Nonempty := by
      obtain ⟨ξ₁, hφξ₁, hξ₁⟩ :=
        ((hφ.2.2.1.eventually (Ioi_mem_nhds hpq)).and self_mem_nhdsWithin).exists
      exact ⟨ξ₁, hξ₁, hφξ₁⟩
    have hS_ba : BddAbove S := ⟨ξ₀, fun ξ hξ ↦ by
      by_contra hlt; push Not at hlt
      have h1 : φ ξ ≤ φ ξ₀ := hφ.2.1 hξ₀ hξ.1 hlt.le
      linarith [hξ.2]⟩
    let ξ_p := sSup S
    have hξp_gt : ξ_q < ξ_p := by
      obtain ⟨ξ₁, hξ₁S⟩ := hS_ne
      exact hξ₁S.1.trans_le (le_csSup hS_ba hξ₁S)
    have hpos_oo : ∀ ξ ∈ Ioo ξ_q ξ_p, p < φ ξ := fun ξ hξ ↦ by
      obtain ⟨y, hyS, hlt⟩ := (lt_isLUB_iff (isLUB_csSup hS_ne hS_ba)).mp hξ.2
      exact hyS.2.trans_le (hφ.2.1 hξ.1 hyS.1 hlt.le)
    have hφ_ξp : φ ξ_p = p := le_antisymm (by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        ((hφ.1.1.1.continuousAt (isOpen_Ioi.mem_nhds hξp_gt)).tendsto.eventually (Ioi_mem_nhds hgt))
      have hmem : ξ_p + δ / 2 ∈ S := ⟨show ξ_q < ξ_p + δ / 2 by linarith [hξp_gt], hball (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)⟩
      linarith [le_csSup hS_ba hmem]) (hφ.1.1.2.1 ξ_p hξp_gt).1
    have htail : ∀ ξ ∈ Ici ξ_p, φ ξ = p := fun ξ hξ ↦
      le_antisymm (hφ_ξp ▸ hφ.2.1 hξp_gt (hξp_gt.trans_le hξ) hξ)
        (hφ.1.1.2.1 ξ (hξp_gt.trans_le hξ)).1
    have him : φ '' Ioo ξ_q ξ_p = Ioo p q := by
      ext r; constructor
      · rintro ⟨ξ, hξ, rfl⟩; exact ⟨hpos_oo ξ hξ, hlt_q ξ hξ.1⟩
      · intro hr
        obtain ⟨ξ₁, hξ₁_gt, hξ₁_oo⟩ :=
          ((hφ.2.2.1.eventually (Ioi_mem_nhds hr.2)).and (Ioo_mem_nhdsGT hξp_gt)).exists
        have hIcc_sub : Icc ξ₁ ξ_p ⊆ Ioi ξ_q := fun τ hτ ↦ hξ₁_oo.1.trans_le hτ.1
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' hξ₁_oo.2.le (hφ.1.1.1.mono hIcc_sub)
          ⟨hφ_ξp.symm ▸ hr.1.le, hξ₁_gt.le⟩
        have hξ_lt : ξ < ξ_p := lt_of_le_of_ne hξ_mem.2 fun hEq ↦ by
          have : p = r := hφ_ξp.symm.trans (hEq ▸ hξ_eq); linarith [hr.1]
        exact ⟨ξ, ⟨hξ₁_oo.1.trans_le hξ_mem.1, hξ_lt⟩, hξ_eq⟩
    have hsol_oo := hφ.1.mono (Ioo_subset_Ioi_self : Ioo ξ_q ξ_p ⊆ Ioi ξ_q)
    have hD_ne : ∀ ξ ∈ Ioo ξ_q ξ_p, D (φ ξ) ≠ 0 := fun ξ hξ ↦
      (hD_pos _ ⟨hpos_oo ξ hξ, hlt_q ξ hξ.1⟩).ne'
    have hg_ne : ∀ ξ ∈ Ioo ξ_q ξ_p, g (φ ξ) ≠ 0 := fun ξ hξ ↦
      (hg_pos _ ⟨hpos_oo ξ hξ, (hlt_q ξ hξ.1).le⟩).ne'
    have hneg := deriv_neg_of_isKirchhoffTWSol_antitoneOn hpq isOpen_Ioo hf1 hf_deriv hD1 hg
      hsol_oo (hφ.2.1.mono Ioo_subset_Ioi_self) hD_ne hg_ne
    have hcl := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Subset.rfl hf1 hf_deriv hD1 hg
      hsol_oo hD_ne).isClassicalTWOn isOpen_Ioo hh hD1.continuousOn hg
    obtain ⟨z, hzsol, hz_eq, hzp_lim, hzq_lim⟩ := exists_isFirstOrderFluxSol_of_isKirchhoffTWSol
      hpq isOpen_Ioo (isConnected_Ioo hξp_gt) hf1 hf_deriv hD1 hg Subset.rfl hh hD_pos hsol_oo
      hneg him
    have hstrict := strictAntiOn_of_isConnected_deriv_neg (isConnected_Ioo hξp_gt) hcl.2.1 hneg
    have hflux_q := (tendsto_comp_invFunOn_nhdsLT_Ioo_iff (F := fun ξ ↦ D (φ ξ) * deriv φ ξ)
      hξp_gt hstrict him).mp hzq_lim
    have hflux_p := (tendsto_comp_invFunOn_nhdsGT_Ioo_iff (F := fun ξ ↦ D (φ ξ) * deriv φ ξ)
      hξp_gt hstrict him).mp hzp_lim
    have hzp0 : z p = 0 := flux_eq_zero_of_constant_tail_right isOpen_Ioi isConnected_Ioi hξp_gt
      hf1.continuousOn hg hφ.1 (fun ξ _ hξ ↦ htail ξ hξ) hflux_p
    have hℓ_le : z q ≤ 0 := hzsol.nonpos hpq (right_mem_Icc.mpr hpq.le)
    have heq_sf := eqOn_singularFlux hpq hh hD1.continuousOn hg hdg c hℓ_le hzsol.1 hzsol.2 rfl
    have hlt_ξp_of_pos : ∀ {ξ}, ξ ∈ Ioi ξ_q → p < φ ξ → ξ ∈ Ioo ξ_q ξ_p := fun {ξ} hξ hp ↦
      ⟨hξ, lt_of_not_ge fun hge ↦ by linarith [htail ξ hge]⟩
    refine ⟨hlt_q, fun ξ hξ hp _ ↦ hneg ξ (hlt_ξp_of_pos hξ hp),
      ⟨z q, hℓ_le, hflux_q, (heq_sf (left_mem_Icc.mpr hpq.le)).symm.trans hzp0,
        fun ξ hξ hp ↦ by
          rw [← hz_eq ξ (hlt_ξp_of_pos hξ hp), heq_sf (Ioo_subset_Icc_self ⟨hp, hlt_q ξ hξ⟩)]⟩,
      Or.inr ⟨ξ_p, hξp_gt, hpos_oo, htail, him, hzp0 ▸ hflux_p⟩⟩

end ForwardReduction

/-! ### 4. Backward Quadrature Construction and Shift Uniqueness -/

section ReconstructionAndUniqueness

/-- **Backward quadrature construction**: for any speed `c` and terminal flux `ℓ ≤ 0` such that
`singularFlux p q h D g c ℓ p = 0`, there exists a positive-diffusivity semi-wavefront `φ` on
`(ξ_q, +∞)` with limiting flux `ℓ` at `ξ_q⁺`. -/
theorem exists_semiWavefrontTo_of_singularFlux_left_zero {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} {c ℓ : ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hgp : g p = 0) (hg_pos : ∀ r ∈ Ioc p q, 0 < g r)
    (hℓ : ℓ ≤ 0) (hzp : singularFlux p q h D g c ℓ p = 0) :
    ∃ ξ_q : ℝ, ∃ φ : ℝ → ℝ,
      IsPosSemiWavefrontTo p q hpq.le f D g c ξ_q φ ∧
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 ℓ) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ioc_self hr))
  let z := singularFlux p q h D g c ℓ
  have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c hℓ
  have hzsol : IsFirstOrderFluxSol h D g c p q z := ⟨hzs.1, hzs.2.1⟩
  have hbb := bddBelow_quadratureDomain_of_pos_reaction hpq hh hD1 hg hD_pos
    (hg_pos q ⟨hpq, le_rfl⟩) hzsol
  let J := quadratureDomain D z p q; let ξ_q := sInf J
  obtain ⟨hL_eq, hξq_neg⟩ := quadratureLeftEReal_eq_coe_csInf hpq hD1.continuousOn hD_pos hzsol hbb
  have hleft_raw := tendsto_profileOfFlux_nhdsGT_of_bddBelow hpq hD1.continuousOn hD_pos hzsol hbb
  have hanti_J : StrictAntiOn (profileOfFlux D z p q) J :=
    strictAntiOn_of_isConnected_deriv_neg (isConnected_quadratureDomain hpq hD1.continuousOn hzsol)
      (fun ξ hξ ↦ (hasDerivAt_profileOfFlux hpq hD1.continuousOn hD_pos hzsol hξ).differentiableAt)
      (fun ξ hξ ↦ deriv_profileOfFlux_neg hpq hD1.continuousOn hD_pos hzsol hξ)
  by_cases hba : BddAbove J
  · let ξ_p := sSup J
    obtain ⟨-, h0_lt_ξp, hJ_eq⟩ := quadratureDomain_eq_Ioo_of_bddBelow_bddAbove hpq hD1.continuousOn
      hD_pos hzsol hbb hba
    let φext : ℝ → ℝ := fun ξ ↦ if ξ < ξ_p then profileOfFlux D z p q ξ else p
    have hIext_eq : {ξ : ℝ | quadratureLeftEReal D z p q < (ξ : EReal)} = Ioi ξ_q := by
      ext ξ; simp only [mem_ofPred_eq, hL_eq, EReal.coe_lt_coe_iff, mem_Ioi, ξ_q, J]
    have hkir : IsKirchhoffTWSol p q hpq.le f D g c (Ioi ξ_q) φext := hIext_eq ▸
      isKirchhoffTWSol_profileOfFlux_extendRight hpq hf_deriv hf1.continuousOn hh hD1.continuousOn
        hg hD_pos hzsol hzp hgp hba
    have hmem_J : ∀ {ξ}, ξ ∈ Ioo ξ_q ξ_p → ξ ∈ J := fun {ξ} hξ ↦ by
      dsimp only [J]; rw [hJ_eq]; exact hξ
    have hanti : AntitoneOn φext (Ioi ξ_q) := fun x hx y hy hxy ↦ by
      dsimp only [φext]
      by_cases hy_lt : y < ξ_p
      · have hx_lt : x < ξ_p := hxy.trans_lt hy_lt
        rw [ite_eq_left hx_lt, ite_eq_left hy_lt]
        exact hanti_J.antitoneOn (hmem_J ⟨hx, hx_lt⟩) (hmem_J ⟨hy, hy_lt⟩) hxy
      · rw [ite_eq_right hy_lt]
        by_cases hx_lt : x < ξ_p
        · rw [ite_eq_left hx_lt]
          exact (profileOfFlux_mem_Ioo D z p q (hmem_J ⟨hx, hx_lt⟩)).1.le
        · rw [ite_eq_right hx_lt]
    have hξqp : ξ_q < ξ_p := hξq_neg.trans h0_lt_ξp
    have hleft : Tendsto φext (𝓝[>] ξ_q) (𝓝 q) := hleft_raw.congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hξqp) fun ξ hξ ↦ (ite_eq_left hξ.2).symm)
    have hright : Tendsto φext atTop (𝓝 p) := tendsto_const_nhds.congr'
      (eventually_of_mem (Ioi_mem_atTop ξ_p) fun ξ (hξ : ξ_p < ξ) ↦ (ite_eq_right hξ.not_gt).symm)
    have hflux : Tendsto (fun ξ ↦ D (φext ξ) * deriv φext ξ) (𝓝[>] ξ_q) (𝓝 ℓ) := by
      rw [← hzs.2.2]
      refine ((hzs.1.continuousWithinAt (right_mem_Icc.mpr hpq.le)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hleft_raw, eventually_of_mem (Ioo_mem_nhdsGT hξqp) fun ξ hξ ↦
          Ioo_subset_Icc_self (profileOfFlux_mem_Ioo D z p q (hJ_eq ▸ hξ))⟩)).congr'
        (eventually_of_mem (Ioo_mem_nhdsGT hξqp) fun ξ hξ ↦ ?_)
      have hev : φext =ᶠ[𝓝 ξ] profileOfFlux D z p q :=
        eventually_of_mem (Iio_mem_nhds hξ.2) fun τ (hτ : τ < ξ_p) ↦ ite_eq_left hτ
      dsimp only [Function.comp_def]
      rw [show φext ξ = profileOfFlux D z p q ξ from ite_eq_left hξ.2, hev.deriv_eq,
        mul_deriv_profileOfFlux_eq hpq hD1.continuousOn hD_pos hzsol (hJ_eq ▸ hξ)]
    exact ⟨ξ_q, φext, ⟨hkir, hanti, hleft, hright⟩, hflux⟩
  · have hJ_eq := quadratureDomain_eq_Ioi_of_bddBelow_not_bddAbove hpq hD1.continuousOn hD_pos
      hzsol hbb hba
    let φ := profileOfFlux D z p q
    have hkir : IsKirchhoffTWSol p q hpq.le f D g c (Ioi ξ_q) φ := hJ_eq ▸
      isKirchhoffTWSol_profileOfFlux hpq hf_deriv hf1.continuousOn hh hD1.continuousOn hg hD_pos
        hzsol
    have hright := tendsto_profileOfFlux_atTop_of_not_bddAbove hpq hD1.continuousOn hD_pos hzsol hba
    have hflux : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 ℓ) := by
      rw [← hzs.2.2]
      refine ((hzs.1.continuousWithinAt (right_mem_Icc.mpr hpq.le)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hleft_raw, eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦
          Ioo_subset_Icc_self (profileOfFlux_mem_Ioo D z p q (hJ_eq ▸ hξ))⟩)).congr'
        (eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦ ?_)
      dsimp only [Function.comp_def]
      rw [mul_deriv_profileOfFlux_eq hpq hD1.continuousOn hD_pos hzsol (hJ_eq ▸ hξ)]
    exact ⟨ξ_q, φ, ⟨hkir, hJ_eq ▸ hanti_J.antitoneOn, hleft_raw, hright⟩, hflux⟩

/-- **Uniqueness up to horizontal shift**: two semi-wavefronts at the same speed `c` sharing the
same limiting diffusive flux `ℓ` at their finite left endpoints `ξ₁⁺` and `ξ₂⁺` coincide up to the
horizontal shift `ξ₂ - ξ₁` throughout `(ξ₁, +∞)`. -/
theorem semiWavefrontTo_shift_unique {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    {c ξ₁ ξ₂ ℓ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hg_pos : ∀ r ∈ Ioc p q, 0 < g r)
    (hφ₁ : IsPosSemiWavefrontTo p q hpq.le f D g c ξ₁ φ₁)
    (hφ₂ : IsPosSemiWavefrontTo p q hpq.le f D g c ξ₂ φ₂)
    (hflux₁ : Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[>] ξ₁) (𝓝 ℓ))
    (hflux₂ : Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[>] ξ₂) (𝓝 ℓ)) :
    ∀ ξ ∈ Ioi ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ioc_self hr))
  obtain ⟨hlt₁, hneg₁, ⟨ℓ₁, hℓ₁, hfl₁, -, hz₁⟩, hdich₁⟩ :=
    semiWavefrontTo_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ₁
  obtain ⟨hlt₂, hneg₂, ⟨ℓ₂, -, hfl₂, -, hz₂⟩, hdich₂⟩ :=
    semiWavefrontTo_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ₂
  have hℓ₁_eq : ℓ₁ = ℓ := tendsto_nhds_unique hfl₁ hflux₁
  have hℓ₂_eq : ℓ₂ = ℓ := tendsto_nhds_unique hfl₂ hflux₂
  subst hℓ₁_eq; rw [hℓ₂_eq] at hz₂
  let z := singularFlux p q h D g c ℓ₁
  have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c hℓ₁
  have hzsol : IsFirstOrderFluxSol h D g c p q z := ⟨hzs.1, hzs.2.1⟩
  rcases hdich₁ with ⟨hall₁, him₁, -⟩ | ⟨ξ_p1, hξp1, hoo₁, htail₁, him₁, -⟩
  · have hcl₁ := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioi Subset.rfl hf1 hf_deriv hD1 hg
      hφ₁.1 fun ξ hξ ↦ (hD_pos _ ⟨hall₁ ξ hξ, hlt₁ ξ hξ⟩).ne').isClassicalTWOn isOpen_Ioi hh
      hD1.continuousOn hg
    have hneg₁' : ∀ ξ ∈ Ioi ξ₁, deriv φ₁ ξ < 0 := fun ξ hξ ↦ hneg₁ ξ hξ (hall₁ ξ hξ) (hlt₁ ξ hξ)
    have hz₁' : ∀ ξ ∈ Ioi ξ₁, z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ :=
      fun ξ hξ ↦ (hz₁ ξ hξ (hall₁ ξ hξ)).symm
    rcases hdich₂ with ⟨hall₂, him₂, -⟩ | ⟨ξ_p2, hξp2, hoo₂, -, him₂, -⟩
    · have hcl₂ := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioi Subset.rfl hf1 hf_deriv hD1 hg
        hφ₂.1 fun ξ hξ ↦ (hD_pos _ ⟨hall₂ ξ hξ, hlt₂ ξ hξ⟩).ne').isClassicalTWOn isOpen_Ioi hh
        hD1.continuousOn hg
      exact shift_eq_Ioi_of_eqOn_flux hpq hD1.continuousOn hD_pos hcl₁ hneg₁' him₁ hcl₂
        (fun ξ hξ ↦ hneg₂ ξ hξ (hall₂ ξ hξ) (hlt₂ ξ hξ)) him₂ hzsol hz₁'
        fun ξ hξ ↦ (hz₂ ξ hξ (hall₂ ξ hξ)).symm
    · exfalso
      have hcl₂ := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Ioo_subset_Ioi_self hf1
        hf_deriv hD1 hg hφ₂.1 fun ξ hξ ↦ (hD_pos _ ⟨hoo₂ ξ hξ, hlt₂ ξ hξ.1⟩).ne').isClassicalTWOn
        isOpen_Ioo hh hD1.continuousOn hg
      exact not_bddAbove_quadratureDomain_of_Ioi hpq hD1.continuousOn hD_pos hcl₁ hneg₁' him₁
        hzsol hz₁' (bddAbove_quadratureDomain_of_Ioo hpq hξp2 hD1.continuousOn hD_pos hcl₂
          (fun ξ hξ ↦ hneg₂ ξ hξ.1 (hoo₂ ξ hξ) (hlt₂ ξ hξ.1)) him₂ hzsol
          fun ξ hξ ↦ (hz₂ ξ hξ.1 (hoo₂ ξ hξ)).symm)
  · have hcl₁ := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Ioo_subset_Ioi_self hf1
      hf_deriv hD1 hg hφ₁.1 fun ξ hξ ↦ (hD_pos _ ⟨hoo₁ ξ hξ, hlt₁ ξ hξ.1⟩).ne').isClassicalTWOn
      isOpen_Ioo hh hD1.continuousOn hg
    have hneg₁' : ∀ ξ ∈ Ioo ξ₁ ξ_p1, deriv φ₁ ξ < 0 :=
      fun ξ hξ ↦ hneg₁ ξ hξ.1 (hoo₁ ξ hξ) (hlt₁ ξ hξ.1)
    have hz₁' : ∀ ξ ∈ Ioo ξ₁ ξ_p1, z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ :=
      fun ξ hξ ↦ (hz₁ ξ hξ.1 (hoo₁ ξ hξ)).symm
    rcases hdich₂ with ⟨hall₂, him₂, -⟩ | ⟨ξ_p2, hξp2, hoo₂, htail₂, him₂, -⟩
    · exfalso
      have hcl₂ := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioi Subset.rfl hf1 hf_deriv hD1 hg
        hφ₂.1 fun ξ hξ ↦ (hD_pos _ ⟨hall₂ ξ hξ, hlt₂ ξ hξ⟩).ne').isClassicalTWOn isOpen_Ioi hh
        hD1.continuousOn hg
      exact not_bddAbove_quadratureDomain_of_Ioi hpq hD1.continuousOn hD_pos hcl₂
        (fun ξ hξ ↦ hneg₂ ξ hξ (hall₂ ξ hξ) (hlt₂ ξ hξ)) him₂ hzsol
        (fun ξ hξ ↦ (hz₂ ξ hξ (hall₂ ξ hξ)).symm)
        (bddAbove_quadratureDomain_of_Ioo hpq hξp1 hD1.continuousOn hD_pos hcl₁ hneg₁' him₁ hzsol
          hz₁')
    · have hcl₂ := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Ioo_subset_Ioi_self hf1
        hf_deriv hD1 hg hφ₂.1 fun ξ hξ ↦ (hD_pos _ ⟨hoo₂ ξ hξ, hlt₂ ξ hξ.1⟩).ne').isClassicalTWOn
        isOpen_Ioo hh hD1.continuousOn hg
      obtain ⟨hlen, heq_oo⟩ := shift_eq_Ioo_of_eqOn_flux hpq hξp1 hξp2 hD1.continuousOn hD_pos
        hcl₁ hneg₁' him₁ hcl₂ (fun ξ hξ ↦ hneg₂ ξ hξ.1 (hoo₂ ξ hξ) (hlt₂ ξ hξ.1)) him₂ hzsol hz₁'
        fun ξ hξ ↦ (hz₂ ξ hξ.1 (hoo₂ ξ hξ)).symm
      intro ξ hξ
      rcases lt_or_ge ξ ξ_p1 with hlt | hge
      · exact heq_oo ξ ⟨hξ, hlt⟩
      · rw [htail₁ ξ hge, htail₂ (ξ + (ξ₂ - ξ₁)) (show ξ_p2 ≤ ξ + (ξ₂ - ξ₁) by linarith)]

end ReconstructionAndUniqueness

/-! ### 5. Critical Threshold Speed and Shooting Parameterization -/

section Threshold

/-- **Existence threshold and shooting parameterization for positive-diffusivity semi-wavefronts**:
under `D > 0` on `(p, q)`, `g p = 0`, `g > 0` on `(p, q]`, and finite upper right Dini derivative
of `D * g` at `p`, there exists a unique threshold speed `c_*` obeying the sharp lower and upper
speed bounds such that:
1. a semi-wavefront connecting `q` to `p` exists iff `c_* ≤ c` (iff `singularFlux ... c 0 p = 0`);
2. for every `c > c_*`, there exists `β(c) < 0` such that a semi-wavefront with limiting flux `ℓ`
   at `ξ_q⁺` exists iff `ℓ ∈ [β(c), 0]`. -/
theorem exists_semiWavefrontTo_threshold {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hgp : g p = 0) (hg_pos : ∀ r ∈ Ioc p q, 0 < g r)
    (hdg_top : Real.upperRightDini (fun r ↦ D r * g r) p < ⊤) :
    ∃ c_star : ℝ,
      (∀ c : ℝ, singularFlux p q h D g c 0 p = 0 ↔ c_star ≤ c) ∧
      max (sSup (diffQuot f p '' Ioc p q))
        (h p + 2 * Real.sqrt (Real.lowerRightDini (fun r ↦ D r * g r) p).toReal) ≤ c_star ∧
      c_star ≤ sSup (diffQuot f p '' Ioc p q) +
        2 * Real.sqrt (sSup ((fun φ ↦ (φ - p)⁻¹ *
          ∫ s in p..φ, D s * g s / (s - p)) '' Ioc p q)) ∧
      c_star ≤ sSup (diffQuot f p '' Ioc p q) +
        2 * Real.sqrt (sSup (diffQuot (fun r ↦ D r * g r) p '' Ioc p q)) ∧
      (∀ c : ℝ, (∃ (ξ_q : ℝ) (φ : ℝ → ℝ),
        IsPosSemiWavefrontTo p q hpq.le f D g c ξ_q φ) ↔ c_star ≤ c) ∧
      ∀ c : ℝ, c_star < c → ∃ β_val < 0, ∀ ℓ : ℝ,
        (∃ (ξ_q : ℝ) (φ : ℝ → ℝ), IsPosSemiWavefrontTo p q hpq.le f D g c ξ_q φ ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 ℓ)) ↔ ℓ ∈ Icc β_val 0 := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ioc_self hr))
  obtain ⟨c_star, hlo, hmp, hdq, hex_z, hsf_iff, hparam_z⟩ :=
    exists_singularFlux_threshold hpq hf_deriv hh hD1.continuousOn hg hdg
      (by rw [hgp, mul_zero]) hdg_top
  refine ⟨c_star, hsf_iff, hlo, hmp, hdq, fun c ↦ ⟨?_, ?_⟩, fun c hc_gt ↦ ?_⟩
  · rintro ⟨ξ_q, φ, hφ⟩
    obtain ⟨-, -, ⟨ℓ, hℓ, -, hzp, -⟩, -⟩ :=
      semiWavefrontTo_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
    have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c hℓ
    exact (hex_z c).mp ⟨singularFlux p q h D g c ℓ, hzs.1, hzs.2.1, hzp, hzs.2.2.le.trans hℓ⟩
  · intro hc
    obtain ⟨ξ_q, φ, hφ, -⟩ := exists_semiWavefrontTo_of_singularFlux_left_zero hpq hf1 hf_deriv hD1
      hg hD_pos hgp hg_pos le_rfl ((hsf_iff c).mpr hc)
    exact ⟨ξ_q, φ, hφ⟩
  · obtain ⟨β_val, hβ_neg, hβ_iff⟩ := hparam_z c hc_gt
    refine ⟨β_val, hβ_neg, fun ℓ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨ξ_q, φ, hφ, hflux⟩
      obtain ⟨-, -, ⟨ℓ', hℓ', hfl', hzp', -⟩, -⟩ :=
        semiWavefrontTo_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
      have hℓ_eq : ℓ' = ℓ := tendsto_nhds_unique hfl' hflux
      subst hℓ_eq
      have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c hℓ'
      exact (hβ_iff ℓ').mp ⟨singularFlux p q h D g c ℓ', hzs.1, hzs.2.1, hzp', hzs.2.2⟩
    · intro hℓ_mem
      obtain ⟨z, hzc, hz, hzp, hzq⟩ := (hβ_iff ℓ).mpr hℓ_mem
      have heq := eqOn_singularFlux hpq hh hD1.continuousOn hg hdg c hℓ_mem.2 hzc hz hzq
      exact exists_semiWavefrontTo_of_singularFlux_left_zero hpq hf1 hf_deriv hD1 hg hD_pos hgp
        hg_pos hℓ_mem.2 ((heq (left_mem_Icc.mpr hpq.le)).symm.trans hzp)

end Threshold

/-! ### 6. Left-Endpoint Slope Asymptotics at `ξ_q⁺` -/

section LeftSlope

/-- **Left-endpoint slope asymptotics at `D q = 0` (`g q > 0`)**: for any semi-wavefront `φ` with
limiting flux `ℓ` at `ξ_q⁺`, the profile slope `φ'(ξ_q⁺)` diverges to `-∞` when `ℓ < 0` or when
`ℓ = 0`, `D'(q⁻) = 0`, and `c ≤ h q`, and converges to the negative finite limit
`g q / quadRootMinus (D'(q⁻)) (g q) (h q) c` when `ℓ = 0` and either `D'(q⁻) < 0` or `h q < c`. -/
theorem semiWavefrontTo_slope_left {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    {c ξ_q ℓ : ℝ} {φ : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDq : D q = 0) (hg_pos : ∀ r ∈ Ioc p q, 0 < g r)
    (hφ : IsPosSemiWavefrontTo p q hpq.le f D g c ξ_q φ)
    (hflux : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 ℓ)) :
    (ℓ < 0 → Tendsto (deriv φ) (𝓝[>] ξ_q) atBot) ∧
      (ℓ = 0 → (derivWithin D (Icc p q) q < 0 ∨ h q < c) →
        Tendsto (deriv φ) (𝓝[>] ξ_q)
          (𝓝 (g q / quadRootMinus (derivWithin D (Icc p q) q) (g q) (h q) c)) ∧
          g q / quadRootMinus (derivWithin D (Icc p q) q) (g q) (h q) c < 0) ∧
      (ℓ = 0 → derivWithin D (Icc p q) q = 0 → c ≤ h q →
        Tendsto (deriv φ) (𝓝[>] ξ_q) atBot) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ioc_self hr))
  have hgq : 0 < g q := hg_pos q ⟨hpq, le_rfl⟩
  obtain ⟨hlt, hneg, ⟨ℓ', hℓ', hfl', -, hz_eq⟩, hdich⟩ :=
    semiWavefrontTo_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
  have hℓ_eq : ℓ' = ℓ := tendsto_nhds_unique hfl' hflux
  subst hℓ_eq
  let z := singularFlux p q h D g c ℓ'
  have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c hℓ'
  have hzsol : IsFirstOrderFluxSol h D g c p q z := ⟨hzs.1, hzs.2.1⟩
  have hzq : z q = ℓ' := hzs.2.2
  have hJ : ∃ J : Set ℝ, IsOpen J ∧ IsConnected J ∧ BddBelow J ∧ sInf J = ξ_q ∧
      φ '' J = Ioo p q ∧ IsClassicalTWOn p q h D g c J φ ∧ (∀ ξ ∈ J, deriv φ ξ < 0) ∧
      ∀ ξ ∈ J, D (φ ξ) * deriv φ ξ = z (φ ξ) := by
    rcases hdich with ⟨hall, him, -⟩ | ⟨ξ_p, hξp, hoo, -, him, -⟩
    · exact ⟨Ioi ξ_q, isOpen_Ioi, isConnected_Ioi, bddBelow_Ioi, csInf_Ioi, him,
        (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioi Subset.rfl hf1 hf_deriv hD1 hg hφ.1
          fun ξ hξ ↦ (hD_pos _ ⟨hall ξ hξ, hlt ξ hξ⟩).ne').isClassicalTWOn isOpen_Ioi hh
          hD1.continuousOn hg,
        fun ξ hξ ↦ hneg ξ hξ (hall ξ hξ) (hlt ξ hξ), fun ξ hξ ↦ hz_eq ξ hξ (hall ξ hξ)⟩
    · exact ⟨Ioo ξ_q ξ_p, isOpen_Ioo, isConnected_Ioo hξp, bddBelow_Ioo, csInf_Ioo hξp, him,
        (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Ioo_subset_Ioi_self hf1 hf_deriv hD1 hg
          hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hoo ξ hξ, hlt ξ hξ.1⟩).ne').isClassicalTWOn isOpen_Ioo hh
          hD1.continuousOn hg,
        fun ξ hξ ↦ hneg ξ hξ.1 (hoo ξ hξ) (hlt ξ hξ.1), fun ξ hξ ↦ hz_eq ξ hξ.1 (hoo ξ hξ)⟩
  obtain ⟨J, hJ_open, hJ_conn, hJ_bb, hJ_inf, hJ_im, hJ_cl, hJ_neg, hJ_z⟩ := hJ
  have hfin : ∀ {s : ℝ}, Tendsto (fun r ↦ z r / D r) (𝓝[<] q) (𝓝 s) →
      Tendsto (deriv φ) (𝓝[>] ξ_q) (𝓝 s) := fun hlim ↦
    tendsto_deriv_of_isClassicalTWOn_right_finite hJ_open hJ_conn hJ_cl hD_pos hJ_im hJ_bb hJ_inf
      hJ_neg (tendsto_flux_div_invFunOn_congr hJ_im hJ_z (Ioo_mem_nhdsLT hpq) hlim)
  have hinf : Tendsto (fun r ↦ z r / D r) (𝓝[<] q) atBot →
      Tendsto (deriv φ) (𝓝[>] ξ_q) atBot := fun hlim ↦
    tendsto_deriv_of_isClassicalTWOn_right_infinite hJ_open hJ_conn hJ_cl hD_pos hJ_im hJ_bb hJ_inf
      hJ_neg (tendsto_flux_div_invFunOn_congr hJ_im hJ_z (Ioo_mem_nhdsLT hpq) hlim)
  have h_all := tendsto_flux_div_diffusivity_of_contDiffOn hpq hh hD1 hg hD_pos hzsol hDq hgq
  have hd_le := derivWithin_right_nonpos hpq hD1 hD_pos hDq
  refine ⟨fun hℓ_neg ↦ hinf (h_all.1 (hzq.trans_lt hℓ_neg)), fun hℓ0 hcond ↦ ?_,
    fun hℓ0 hd0 hch ↦ hinf (h_all.2.2.2 (hzq.trans hℓ0) hd0 hch)⟩
  rcases lt_or_eq_of_le hd_le with hd_neg | hd0
  · exact ⟨hfin (h_all.2.1 (hzq.trans hℓ0) hd_neg),
      div_neg_of_pos_of_neg hgq (quadRootMinus_neg (Or.inr (mul_neg_of_neg_of_pos hd_neg hgq)))⟩
  · have hhc : h q < c := hcond.resolve_left (by linarith)
    refine ⟨?_, div_neg_of_pos_of_neg hgq (quadRootMinus_neg (Or.inl hhc))⟩
    simpa only [hd0] using hfin (h_all.2.2.1 (hzq.trans hℓ0) hd0 hhc)

end LeftSlope

/-! ### 7. Right-Tail Regularity at `p`: Strictness, Classicality, and Sharpness -/

section RightTailRegularity

/-- **Non-degenerate left diffusivity (`0 < D p`)**: every positive-diffusivity semi-wavefront
remains strictly above `p` on all of `(ξ_q, +∞)`, is strictly decreasing on `(ξ_q, +∞)`, and is a
`C²` classical traveling-wave solution throughout `(ξ_q, +∞)`. -/
theorem semiWavefrontTo_strict_and_classical_of_pos_left {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} {c ξ_q : ℝ} {φ : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : 0 < D p) (hg_pos : ∀ r ∈ Ioc p q, 0 < g r)
    (hφ : IsPosSemiWavefrontTo p q hpq.le f D g c ξ_q φ) :
    (∀ ξ ∈ Ioi ξ_q, p < φ ξ) ∧ StrictAntiOn φ (Ioi ξ_q) ∧
      IsClassicalTWOn p q h D g c (Ioi ξ_q) φ ∧ IsC2ClassicalTWOn p q h D g c (Ioi ξ_q) φ := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ioc_self hr))
  obtain ⟨hlt, hneg, ⟨ℓ, hℓ, -, hzp, hz_eq⟩, hdich⟩ :=
    semiWavefrontTo_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
  let z := singularFlux p q h D g c ℓ
  have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c hℓ
  have hzsol : IsFirstOrderFluxSol h D g c p q z := ⟨hzs.1, hzs.2.1⟩
  have hnba := not_bddAbove_quadratureDomain_of_pos_left hpq hh hD1.continuousOn hD_pos hDp
    (fun r hr ↦ (hg_pos r (Ioo_subset_Ioc_self hr)).le) hzsol hzp
  have hall : ∀ ξ ∈ Ioi ξ_q, p < φ ξ := by
    rcases hdich with ⟨h1, -, -⟩ | ⟨ξ_p, hξp, hoo, -, him, -⟩
    · exact h1
    · exfalso
      have hcl := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Ioo_subset_Ioi_self hf1
        hf_deriv hD1 hg hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hoo ξ hξ, hlt ξ hξ.1⟩).ne').isClassicalTWOn
        isOpen_Ioo hh hD1.continuousOn hg
      exact hnba (bddAbove_quadratureDomain_of_Ioo hpq hξp hD1.continuousOn hD_pos hcl
        (fun ξ hξ ↦ hneg ξ hξ.1 (hoo ξ hξ) (hlt ξ hξ.1)) him hzsol
        fun ξ hξ ↦ (hz_eq ξ hξ.1 (hoo ξ hξ)).symm)
  have hc2 := contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioi Subset.rfl hf1 hf_deriv hD1 hg
    hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hall ξ hξ, hlt ξ hξ⟩).ne'
  have hcl := hc2.isClassicalTWOn isOpen_Ioi hh hD1.continuousOn hg
  exact ⟨hall, strictAntiOn_of_isConnected_deriv_neg isConnected_Ioi hcl.2.1
    (fun ξ hξ ↦ hneg ξ hξ (hall ξ hξ) (hlt ξ hξ)), hcl, hc2⟩

/-- **Supercritical zero-flux semi-wavefront regularity (`D p = 0, c_* < c, ℓ = 0`)**: every
semi-wavefront at speed `c > c_*` with zero limiting flux at `ξ_q⁺` is a classical traveling-wave
solution on `(ξ_q, +∞)`; moreover, if `Real.upperRightDini g p < ⊤`, it stays strictly above `p`
and is strictly decreasing throughout `(ξ_q, +∞)`. -/
theorem semiWavefrontTo_classical_of_gt_threshold {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} {c_star c ξ_q : ℝ} {φ : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : D p = 0) (hgp : g p = 0)
    (hg_pos : ∀ r ∈ Ioc p q, 0 < g r)
    (hc_thresh : ∀ c' : ℝ, singularFlux p q h D g c' 0 p = 0 ↔ c_star ≤ c')
    (hc_gt : c_star < c) (hφ : IsPosSemiWavefrontTo p q hpq.le f D g c ξ_q φ)
    (hflux : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 0)) :
    IsClassicalTWOn p q h D g c (Ioi ξ_q) φ ∧
      (Real.upperRightDini g p < ⊤ →
        (∀ ξ ∈ Ioi ξ_q, p < φ ξ) ∧ StrictAntiOn φ (Ioi ξ_q)) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ioc_self hr))
  obtain ⟨hlt, hneg, ⟨ℓ, hℓ, hfl, hzp, hz_eq⟩, hdich⟩ :=
    semiWavefrontTo_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
  have hℓ0 : ℓ = 0 := tendsto_nhds_unique hfl hflux
  subst hℓ0
  let z₀ := singularFlux p q h D g c_star 0
  let z := singularFlux p q h D g c 0
  have hz₀s := singularFlux_spec hpq hh hD1.continuousOn hg hdg c_star le_rfl
  have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c le_rfl
  have hz₀sol : IsFirstOrderFluxSol h D g c_star p q z₀ := ⟨hz₀s.1, hz₀s.2.1⟩
  have hzsol : IsFirstOrderFluxSol h D g c p q z := ⟨hzs.1, hzs.2.1⟩
  have hz₀p : z₀ p = 0 := (hc_thresh c_star).mpr le_rfl
  have hhp_le : h p ≤ c_star := by
    obtain ⟨hdq_le, -, -⟩ := singularFlux_lower_bound_of_left_zero hpq hh hD1.continuousOn hg hdg
      hf_deriv hz₀s.1 hz₀s.2.1 hz₀p hz₀s.2.2.le
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
      ((hf_deriv p (left_mem_Icc.mpr hpq.le)).mono Ioo_subset_Icc_self)
    rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr fun (h' : p ∈ Ioo p q) ↦ lt_irrefl p h'.1),
      nhdsWithin_Ioo_eq_nhdsGT hpq] at hslope
    exact le_of_tendsto (hslope.congr fun r ↦ (diffQuot_eq_slope f p r).symm)
      (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦ hdq_le r (Ioo_subset_Ioc_self hr))
  have h_lt_c : h p < c := hhp_le.trans_lt hc_gt
  have hlt_z : ∀ r ∈ Ioo p q, z₀ r < z r := singularFlux_strict_of_lt_speed_or_right hpq hc_gt.le
    ((hD1.continuousOn.mul hg).mono Ioo_subset_Icc_self) (fun r hr ↦ (hdg r hr).le)
    hz₀s.1 hz₀s.2.1 hzs.1 hzs.2.1 (by dsimp only [z₀, z]; rw [hz₀s.2.2, hzs.2.2]) (Or.inl hc_gt)
  have hg_nn : ∀ r ∈ Ioo p q, 0 ≤ g r := fun r hr ↦ (hg_pos r (Ioo_subset_Ioc_self hr)).le
  rcases hdich with ⟨hall, -, -⟩ | ⟨ξ_p, hξp, hoo, htail, him, -⟩
  · have hc2 := contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioi Subset.rfl hf1 hf_deriv hD1 hg
      hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hall ξ hξ, hlt ξ hξ⟩).ne'
    have hcl := hc2.isClassicalTWOn isOpen_Ioi hh hD1.continuousOn hg
    exact ⟨hcl, fun _ ↦ ⟨hall, strictAntiOn_of_isConnected_deriv_neg isConnected_Ioi hcl.2.1
      fun ξ hξ ↦ hneg ξ hξ (hall ξ hξ) (hlt ξ hξ)⟩⟩
  · have hsplit : Ioi ξ_q ∩ Iio ξ_p = Ioo ξ_q ξ_p := rfl
    have hc2 := contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Ioo_subset_Ioi_self hf1 hf_deriv
      hD1 hg hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hoo ξ hξ, hlt ξ hξ.1⟩).ne'
    have hcl_oo := hc2.isClassicalTWOn isOpen_Ioo hh hD1.continuousOn hg
    have hneg_oo : ∀ ξ ∈ Ioo ξ_q ξ_p, deriv φ ξ < 0 :=
      fun ξ hξ ↦ hneg ξ hξ.1 (hoo ξ hξ) (hlt ξ hξ.1)
    have hquot0 := tendsto_flux_div_diffusivity_zero_of_gt_speed hpq hh hD1 hg hD_pos hg_nn hgp
      hc_gt h_lt_c hz₀sol hzsol hz₀p hzp hlt_z
    have hφ'_lim : Tendsto (deriv φ) (𝓝[<] ξ_p) (𝓝 0) :=
      tendsto_deriv_of_isClassicalTWOn_left_finite isOpen_Ioo (isConnected_Ioo hξp) hcl_oo hD_pos
        him bddAbove_Ioo (csSup_Ioo hξp) hneg_oo
        (tendsto_flux_div_invFunOn_congr him (fun ξ hξ ↦ hz_eq ξ hξ.1 (hoo ξ hξ))
          (Ioo_mem_nhdsGT hpq) hquot0)
    have hφ_lim : Tendsto φ (𝓝[<] ξ_p) (𝓝 p) := by
      have hca := (hφ.1.1.1.continuousAt (isOpen_Ioi.mem_nhds hξp)).tendsto
      rw [htail ξ_p le_rfl] at hca
      exact hca.mono_left nhdsWithin_le_nhds
    have hcφ' : ContinuousOn (deriv φ) (Ioi ξ_q ∩ Iio ξ_p) :=
      (hc2.2.1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    have hcl_ext := (isClassicalTWOn_extendRight_of_tendsto_zero isOpen_Ioi hξp hh hD1.continuousOn
      hg hgp (hsplit.symm ▸ hcl_oo) hcφ' hc2.2.2 hφ_lim hφ'_lim).1
    have heq_ext : EqOn (fun ξ ↦ if ξ < ξ_p then φ ξ else p) φ (Ioi ξ_q) := fun ξ _ ↦ by
      dsimp only
      by_cases hlt' : ξ < ξ_p
      · exact ite_eq_left hlt'
      · rw [ite_eq_right hlt', htail ξ (not_lt.mp hlt')]
    refine ⟨isClassicalTWOn_congr_open isOpen_Ioi heq_ext hcl_ext, fun hg_top ↦ ?_⟩
    exfalso
    exact not_bddAbove_quadratureDomain_of_gt_speed_upperRightDini_lt_top hpq hh hD1 hg hD_pos
      hg_nn hDp hgp hg_top hc_gt h_lt_c hz₀sol hzsol hz₀p hzp hlt_z
      (bddAbove_quadratureDomain_of_Ioo hpq hξp hD1.continuousOn hD_pos hcl_oo hneg_oo him hzsol
        fun ξ hξ ↦ (hz_eq ξ hξ.1 (hoo ξ hξ)).symm)

/-- **Critical-speed sharpness at `p` (`D p = 0, c = c_* > h p`)**: any positive-diffusivity
semi-wavefront at the critical threshold speed `c_* > h p` attains `p` at a finite point
`ξ_p > ξ_q`, stays identically `p` on `[ξ_p, +∞)`, is globally sharp (`ODE.IsSharpAtLiteral`) at
`p`, and has left-hand limiting slope `(h p - c_*) / D'(p⁺) < 0` if `D'(p⁺) > 0` and `-∞` if
`D'(p⁺) = 0`. -/
theorem semiWavefrontTo_sharp_of_eq_threshold {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} {c_star ξ_q : ℝ} {φ : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : D p = 0) (hgp : g p = 0)
    (hg_pos : ∀ r ∈ Ioc p q, 0 < g r)
    (hc_thresh : ∀ c' : ℝ, singularFlux p q h D g c' 0 p = 0 ↔ c_star ≤ c')
    (hc_gt : h p < c_star) (hφ : IsPosSemiWavefrontTo p q hpq.le f D g c_star ξ_q φ) :
    ∃ ξ_p ∈ Ioi ξ_q, (∀ ξ ∈ Ioo ξ_q ξ_p, p < φ ξ) ∧ (∀ ξ ∈ Ici ξ_p, φ ξ = p) ∧
      IsSharpAtLiteral p q h D g c_star (Ioi ξ_q) φ p ∧
      (0 < derivWithin D (Icc p q) p →
        Tendsto (deriv φ) (𝓝[<] ξ_p) (𝓝 ((h p - c_star) / derivWithin D (Icc p q) p)) ∧
          (h p - c_star) / derivWithin D (Icc p q) p < 0) ∧
      (derivWithin D (Icc p q) p = 0 → Tendsto (deriv φ) (𝓝[<] ξ_p) atBot) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ioc_self hr))
  obtain ⟨hlt, hneg, ⟨ℓ, hℓ, -, hzp, hz_eq⟩, hdich⟩ :=
    semiWavefrontTo_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
  let z := singularFlux p q h D g c_star ℓ
  have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c_star hℓ
  have hzsol : IsFirstOrderFluxSol h D g c_star p q z := ⟨hzs.1, hzs.2.1⟩
  have hc_no : ∀ c < c_star, ¬ ∃ z' : ℝ → ℝ, ContinuousOn z' (Icc p q) ∧
      (∀ r ∈ Ioo p q, z' r < 0 ∧ HasDerivAt z' (h r - c - D r * g r / z' r) r) ∧
      z' p = 0 ∧ z' q ≤ 0 := fun c hc ⟨z', hz'c, hz', hz'p, hz'q⟩ ↦ by
    have hz0s := singularFlux_spec hpq hh hD1.continuousOn hg hdg c le_rfl
    have hz0_sol : IsFirstOrderFluxSol h D g c p q (singularFlux p q h D g c 0) :=
      ⟨hz0s.1, hz0s.2.1⟩
    have hle := singularFlux_mono_speed hpq.le le_rfl (fun r hr ↦ (hdg r hr).le) hz'c hz'
      hz0s.1 hz0s.2.1 (by rw [hz0s.2.2]; exact hz'q) p (left_mem_Icc.mpr hpq.le)
    have h0 : singularFlux p q h D g c 0 p = 0 :=
      le_antisymm (hz0_sol.nonpos hpq (left_mem_Icc.mpr hpq.le)) (hz'p ▸ hle)
    exact hc.not_ge ((hc_thresh c).mp h0)
  obtain ⟨hba, hpos_q, hzero_q⟩ := bddAbove_quadratureDomain_and_slope_of_threshold_gt hpq hh hD1
    hg hD_pos (fun r hr ↦ hg_pos r (Ioo_subset_Ioc_self hr)) hDp hgp hc_no hc_gt hzsol hzp
  rcases hdich with ⟨hall, him, -⟩ | ⟨ξ_p, hξp, hoo, htail, him, -⟩
  · exfalso
    have hcl := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioi Subset.rfl hf1 hf_deriv hD1 hg
      hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hall ξ hξ, hlt ξ hξ⟩).ne').isClassicalTWOn isOpen_Ioi hh
      hD1.continuousOn hg
    exact not_bddAbove_quadratureDomain_of_Ioi hpq hD1.continuousOn hD_pos hcl
      (fun ξ hξ ↦ hneg ξ hξ (hall ξ hξ) (hlt ξ hξ)) him hzsol
      (fun ξ hξ ↦ (hz_eq ξ hξ (hall ξ hξ)).symm) hba
  · have hcl_oo := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Ioo_subset_Ioi_self hf1
      hf_deriv hD1 hg hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hoo ξ hξ, hlt ξ hξ.1⟩).ne').isClassicalTWOn
      isOpen_Ioo hh hD1.continuousOn hg
    have hneg_oo : ∀ ξ ∈ Ioo ξ_q ξ_p, deriv φ ξ < 0 :=
      fun ξ hξ ↦ hneg ξ hξ.1 (hoo ξ hξ) (hlt ξ hξ.1)
    have hslope_pos : 0 < derivWithin D (Icc p q) p →
        Tendsto (deriv φ) (𝓝[<] ξ_p) (𝓝 ((h p - c_star) / derivWithin D (Icc p q) p)) ∧
          (h p - c_star) / derivWithin D (Icc p q) p < 0 := fun hd_pos ↦
      ⟨tendsto_deriv_of_isClassicalTWOn_left_finite isOpen_Ioo (isConnected_Ioo hξp) hcl_oo hD_pos
        him bddAbove_Ioo (csSup_Ioo hξp) hneg_oo
        (tendsto_flux_div_invFunOn_congr him (fun ξ hξ ↦ hz_eq ξ hξ.1 (hoo ξ hξ))
          (Ioo_mem_nhdsGT hpq) (hpos_q hd_pos)),
        div_neg_of_neg_of_pos (sub_neg.mpr hc_gt) hd_pos⟩
    have hslope_zero : derivWithin D (Icc p q) p = 0 → Tendsto (deriv φ) (𝓝[<] ξ_p) atBot :=
      fun hd0 ↦ tendsto_deriv_of_isClassicalTWOn_left_infinite isOpen_Ioo (isConnected_Ioo hξp)
        hcl_oo hD_pos him bddAbove_Ioo (csSup_Ioo hξp) hneg_oo
        (tendsto_flux_div_invFunOn_congr him (fun ξ hξ ↦ hz_eq ξ hξ.1 (hoo ξ hξ))
          (Ioo_mem_nhdsGT hpq) (hzero_q hd0))
    have hφ_lim : Tendsto φ (𝓝[<] ξ_p) (𝓝 p) := by
      have hca := (hφ.1.1.1.continuousAt (isOpen_Ioi.mem_nhds hξp)).tendsto
      rw [htail ξ_p le_rfl] at hca
      exact hca.mono_left nhdsWithin_le_nhds
    have hnd : ¬ DifferentiableAt ℝ (fun ξ ↦ if ξ < ξ_p then φ ξ else p) ξ_p := by
      rcases lt_or_eq_of_le (derivWithin_left_nonneg hpq hD1 hD_pos hDp) with hd_pos | hd0
      · exact not_differentiableAt_extendRight_of_tendsto_deriv_neg ⟨ξ_q, hξp, hcl_oo.2.1⟩ hφ_lim
          (hslope_pos hd_pos).1 (hslope_pos hd_pos).2
      · exact not_differentiableAt_extendRight_of_tendsto_deriv_atBot ⟨ξ_q, hξp, hcl_oo.2.1⟩ hφ_lim
          (hslope_zero hd0.symm)
    have hsh_ext := isSharpAtLiteral_extendRight_of_not_differentiableAt isOpen_Ioi hξp
      (left_mem_Icc.mpr hpq.le) hgp hcl_oo hnd
    have heq_ext : EqOn (fun ξ ↦ if ξ < ξ_p then φ ξ else p) φ (Ioi ξ_q) := fun ξ _ ↦ by
      dsimp only
      by_cases hlt' : ξ < ξ_p
      · exact ite_eq_left hlt'
      · rw [ite_eq_right hlt', htail ξ (not_lt.mp hlt')]
    exact ⟨ξ_p, hξp, hoo, htail, isSharpAtLiteral_congr_open isOpen_Ioi heq_ext hsh_ext,
      hslope_pos, hslope_zero⟩

end RightTailRegularity

end ODE

end
