/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.SingularODE

import PaperLib.Analysis.ODE.DegenerateWavefront.QuadratureEquiv
import PaperLib.Analysis.ODE.DegenerateWavefront.TailAsymptotics
import PaperLib.Analysis.ODE.DegenerateWavefront.ThresholdSlope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure

/-!
# Semi-Wavefronts from a Boundary Equilibrium

Complete theory of decreasing semi-wavefront traveling-wave profiles `φ` on a left half-line
`(-∞, ξ_p)` connecting a boundary equilibrium `q` (`g q = 0`) at `-∞` to a positive-reaction
boundary point `p` (`p < q`, `g > 0` on `[p, q)`) at a finite right endpoint `ξ_p⁻`, for the
degenerate diffusion-convection-reaction equation

`(D(φ) φ')' + (c - h(φ)) φ' + g(φ) = 0`, `h = f'`, `D > 0` on `(p, q)`.

## Main declarations

* `ODE.IsPosSemiWavefrontFrom`, `ODE.isPosSemiWavefrontFrom_def`,
  `ODE.isPosSemiWavefrontFrom_iff`, `ODE.IsPosSemiWavefrontFrom.congr_of_eqOn`,
  `ODE.IsPosSemiWavefrontFrom.comp_add_right`: semi-wavefront predicate on `(-∞, ξ_p)` and its
  basic equivalence and translation-invariance API.
* `ODE.semiWavefrontFrom_flux_reduction`: forward first-order flux reduction of any
  `ODE.IsPosSemiWavefrontFrom` to `ODE.singularFlux p q h D g c 0`, establishing `p < φ`, strict
  monotonicity on `{φ < q}`, limiting flux at `ξ_p⁻`, and the left-tail dichotomy (strictly below
  `q` everywhere vs. constant tail `φ = q` on `(-∞, ξ_q]`).
* `ODE.exists_semiWavefrontFrom_all`, `ODE.exists_semiWavefrontFrom_at`,
  `ODE.semiWavefrontFrom_shift_unique`: global existence for every wave speed `c ∈ ℝ` (at an
  arbitrary right endpoint `ξ_p`) and uniqueness up to horizontal translation.
* `ODE.exists_semiWavefrontFrom_threshold`: sharp critical threshold speed `c_*` characterizing
  vanishing right-endpoint flux (`(D(φ) φ')(ξ_p⁻) = 0 ↔ c_* ≤ c`), together with its difference-
  quotient / characteristic-root lower bound and Marcelli–Papalini integral-mean upper bound.
* `ODE.semiWavefrontFrom_slope_right`: complete right-endpoint slope classification for `φ'(ξ_p⁻)`
  at `D p = 0` across supercritical (`c_* < c`), critical (`c = c_*`), and subcritical
  (`c < c_*`) speeds.
* `ODE.semiWavefrontFrom_classical_of_pos_right`,
  `ODE.semiWavefrontFrom_continuousOn_deriv_of_pos_right`,
  `ODE.semiWavefrontFrom_classical_of_zero_right`,
  `ODE.semiWavefrontFrom_continuousOn_deriv_of_zero_right`,
  `ODE.semiWavefrontFrom_sharp_of_zero_right_lt`: left-tail classical-versus-sharp regularity
  classification at the equilibrium `q` for both `D q > 0` and `D q = 0`.

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace ODE

/-! ### 1. Semi-Wavefront Predicate and Translation Invariance -/

section Predicate

/-- A decreasing semi-wavefront traveling-wave profile from `q` (at `-∞`) to `p` (at a finite
right endpoint `ξ_p⁻`): a Kirchhoff traveling-wave solution `φ` on `(-∞, ξ_p)` valued in `[p, q]`,
antitone on `(-∞, ξ_p)`, with `φ(ξ) → q` as `ξ → -∞` and `φ(ξ) → p` as `ξ → ξ_p⁻`. -/
@[expose] public def IsPosSemiWavefrontFrom (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_p : ℝ)
    (φ : ℝ → ℝ) : Prop :=
  IsKirchhoffTWSol p q hpq f D g c (Iio ξ_p) φ ∧ AntitoneOn φ (Iio ξ_p) ∧
    Tendsto φ atBot (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_p) (𝓝 p)

/-- Definitional expansion of `ODE.IsPosSemiWavefrontFrom`. -/
public theorem isPosSemiWavefrontFrom_def (p q : ℝ) (hpq : p ≤ q) (f D g : ℝ → ℝ) (c ξ_p : ℝ)
    (φ : ℝ → ℝ) :
    IsPosSemiWavefrontFrom p q hpq f D g c ξ_p φ =
      (IsKirchhoffTWSol p q hpq f D g c (Iio ξ_p) φ ∧ AntitoneOn φ (Iio ξ_p) ∧
        Tendsto φ atBot (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_p) (𝓝 p)) := rfl

/-- Characterization of `ODE.IsPosSemiWavefrontFrom`. -/
public theorem isPosSemiWavefrontFrom_iff {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ} {c ξ_p : ℝ}
    {φ : ℝ → ℝ} :
    IsPosSemiWavefrontFrom p q hpq f D g c ξ_p φ ↔
      IsKirchhoffTWSol p q hpq f D g c (Iio ξ_p) φ ∧ AntitoneOn φ (Iio ξ_p) ∧
        Tendsto φ atBot (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_p) (𝓝 p) := Iff.rfl

/-- Congruence of `ODE.IsPosSemiWavefrontFrom` for profiles agreeing on `(-∞, ξ_p)`. -/
public theorem IsPosSemiWavefrontFrom.congr_of_eqOn {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ}
    {c ξ_p : ℝ} {φ₁ φ₂ : ℝ → ℝ} (hφ : IsPosSemiWavefrontFrom p q hpq f D g c ξ_p φ₁)
    (heq : EqOn φ₁ φ₂ (Iio ξ_p)) :
    IsPosSemiWavefrontFrom p q hpq f D g c ξ_p φ₂ := by
  refine ⟨hφ.1.congr_of_isOpen isOpen_Iio heq,
    fun x hx y hy hxy ↦ by rw [← heq hx, ← heq hy]; exact hφ.2.1 hx hy hxy, ?_, ?_⟩
  · exact hφ.2.2.1.congr' (eventually_of_mem (Iio_mem_atBot ξ_p) fun ξ hξ ↦ heq hξ)
  · exact hφ.2.2.2.congr' (eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦ heq hξ)

private lemma isKirchhoffTWSol_comp_add_right {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀} {f D g : ℝ → ℝ}
    {c ξ_p : ℝ} {φ : ℝ → ℝ} (hφ : IsKirchhoffTWSol a₀ b₀ hab f D g c (Iio ξ_p) φ) (τ : ℝ) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c (Iio (ξ_p - τ)) (fun ξ ↦ φ (ξ + τ)) := by
  have hmaps : MapsTo (fun ξ : ℝ ↦ ξ + τ) (Iio (ξ_p - τ)) (Iio ξ_p) := fun ξ hξ ↦ by
    simpa only [mem_Iio, lt_sub_iff_add_lt] using hξ
  have hderiv : ∀ ξ : ℝ, deriv (fun t ↦ φ (t + τ)) ξ = deriv φ (ξ + τ) := fun ξ ↦
    deriv_comp_add_const φ τ ξ
  have hmp : MeasurePreserving (fun ξ : ℝ ↦ ξ + τ) (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume τ
  have hemb : MeasurableEmbedding (fun ξ : ℝ ↦ ξ + τ) :=
    (MeasurableEquiv.addRight τ).measurableEmbedding
  have hpre : (fun ξ : ℝ ↦ ξ + τ) ⁻¹' Iio ξ_p = Iio (ξ_p - τ) := by
    ext ξ; simp only [mem_preimage, mem_Iio, lt_sub_iff_add_lt]
  have hmpr := hmp.restrict_preimage_emb hemb (Iio ξ_p)
  rw [hpre] at hmpr
  refine ⟨⟨hφ.1.1.comp (continuous_id.add continuous_const).continuousOn hmaps,
    fun ξ hξ ↦ hφ.1.2.1 (ξ + τ) (hmaps hξ), ?_, fun x y hxy ↦ ?_, fun ψ hψ hcpt hsupp ↦ ?_⟩,
    fun x y hxy ↦ ?_⟩
  · filter_upwards [hmpr.quasiMeasurePreserving.ae hφ.1.2.2.1] with ξ hξ
    exact hξ.comp ξ (differentiableAt_id.add_const τ)
  · have hxy' : uIcc (x + τ) (y + τ) ⊆ Iio ξ_p := fun u hu ↦ by
      have hu' : u - τ ∈ uIcc x y := by
        simp only [mem_uIcc] at hu ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      simpa only [sub_add_cancel] using hmaps (hxy hu')
    have hint := (hφ.1.2.2.2.1 (x + τ) (y + τ) hxy').comp_add_right τ
    simpa only [add_sub_cancel_right, hderiv] using hint
  · let χ : ℝ → ℝ := fun u ↦ ψ (u - τ)
    have hχ_cd : ContDiff ℝ ∞ χ := hψ.comp (contDiff_id.sub contDiff_const)
    have hχ_cpt : HasCompactSupport χ := hcpt.comp_homeomorph (Homeomorph.subRight τ)
    have hχ_supp : tsupport χ ⊆ Iio ξ_p := by
      have h1 : tsupport χ ⊆ (fun u ↦ u - τ) ⁻¹' tsupport ψ :=
        closure_minimal (fun u hu ↦ subset_tsupport ψ hu)
          ((isClosed_tsupport ψ).preimage (continuous_id.sub continuous_const))
      intro u hu
      have h2 : u - τ < ξ_p - τ := hsupp (h1 hu)
      exact show u < ξ_p by linarith
    have hweak := hφ.1.2.2.2.2 χ hχ_cd hχ_cpt hχ_supp
    have hψd : ∀ ξ : ℝ, deriv χ (ξ + τ) = deriv ψ ξ := fun ξ ↦ by
      simpa only [add_sub_cancel_right] using deriv_comp_sub_const ψ τ (ξ + τ)
    rw [← MeasureTheory.integral_add_right_eq_self _ τ] at hweak
    simpa only [hderiv, hψd, χ, add_sub_cancel_right] using hweak
  · have hxy' : uIcc (x + τ) (y + τ) ⊆ Iio ξ_p := fun u hu ↦ by
      have hu' : u - τ ∈ uIcc x y := by
        simp only [mem_uIcc] at hu ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      simpa only [sub_add_cancel] using hmaps (hxy hu')
    have hk := hφ.2 (x + τ) (y + τ) hxy'
    rw [← intervalIntegral.integral_comp_add_right (fun u ↦ D (φ u) * deriv φ u) τ] at hk
    simpa only [hderiv] using hk

/-- Horizontal translation invariance of `ODE.IsPosSemiWavefrontFrom`: shifting `φ` by `τ`
produces a semi-wavefront ending at `ξ_p - τ`. -/
public theorem IsPosSemiWavefrontFrom.comp_add_right {p q : ℝ} {hpq : p ≤ q} {f D g : ℝ → ℝ}
    {c ξ_p : ℝ} {φ : ℝ → ℝ} (hφ : IsPosSemiWavefrontFrom p q hpq f D g c ξ_p φ) (τ : ℝ) :
    IsPosSemiWavefrontFrom p q hpq f D g c (ξ_p - τ) (fun ξ ↦ φ (ξ + τ)) := by
  refine ⟨isKirchhoffTWSol_comp_add_right hφ.1 τ, fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · exact hφ.2.1 (lt_sub_iff_add_lt.mp hx) (lt_sub_iff_add_lt.mp hy) (by linarith)
  · have hbot : Tendsto (fun ξ : ℝ ↦ ξ + τ) atBot atBot :=
      tendsto_atBot_mono (fun _ ↦ le_rfl) (tendsto_id.atBot_add tendsto_const_nhds)
    exact hφ.2.2.1.comp hbot
  · have hlt : Tendsto (fun ξ : ℝ ↦ ξ + τ) (𝓝[<] (ξ_p - τ)) (𝓝[<] ξ_p) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun ξ (hξ : ξ < ξ_p - τ) ↦ by
        change ξ + τ < ξ_p; linarith⟩
      have h1 : Tendsto (fun ξ : ℝ ↦ ξ + τ) (𝓝 (ξ_p - τ)) (𝓝 (ξ_p - τ + τ)) :=
        continuousAt_id.add continuousAt_const
      rw [sub_add_cancel] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact hφ.2.2.2.comp hlt

end Predicate

/-! ### 2. Shared Analytic and Congruence Helpers -/

section Helpers

private lemma continuousOn_h_of_contDiffOn {p q : ℝ} (hpq : p < q) {f h : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ) :
    ContinuousOn h (Icc p q) :=
  (hf1.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl).congr fun ρ hρ ↦
    ((hf_deriv ρ hρ).derivWithin ((uniqueDiffOn_Icc hpq) ρ hρ)).symm

private lemma singularFlux_zero_spec {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hg_pos : ∀ r ∈ Ico p q, 0 < g r) (c : ℝ) :
    IsFirstOrderFluxSol h D g c p q (singularFlux p q h D g c 0) ∧
      singularFlux p q h D g c 0 q = 0 := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ico_self hr))
  have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c le_rfl
  exact ⟨⟨hzs.1, hzs.2.1⟩, hzs.2.2⟩

private lemma quadratureRightEReal_eq_coe_sSup {h D g z : ℝ → ℝ} {c p q : ℝ} (hpq : p < q)
    (hD : ContinuousOn D (Icc p q)) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hba : BddAbove (quadratureDomain D z p q)) :
    quadratureRightEReal D z p q = ((sSup (quadratureDomain D z p q) : ℝ) : EReal) := by
  have hc := isConnected_quadratureDomain hpq hD hz
  have hlt := (quadratureRightEReal_lt_top_iff hpq).mpr hba
  have h0 : (0 : EReal) ≤ quadratureRightEReal D z p q :=
    le_sSup ⟨0, zero_mem_quadratureDomain hpq, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, quadratureRightEReal D z p q = M := by
    cases h : quadratureRightEReal D z p q
    · exact False.elim (not_lt_of_ge h0 (h ▸ EReal.bot_lt_coe 0))
    · exact ⟨_, rfl⟩
    · exact False.elim (hlt.ne h)
  have hMeq : M = sSup (quadratureDomain D z p q) := le_antisymm
    (EReal.coe_le_coe_iff.mp (hM ▸ sSup_le fun e ⟨x, hx, he⟩ ↦
      he ▸ EReal.coe_le_coe_iff.mpr (le_csSup hba hx)))
    (csSup_le hc.nonempty fun x hx ↦ EReal.coe_le_coe_iff.mp (hM ▸ le_sSup ⟨x, hx, rfl⟩))
  rw [hM, hMeq]

private lemma quadratureLeftEReal_eq_coe_sInf {h D g z : ℝ → ℝ} {c p q : ℝ} (hpq : p < q)
    (hD : ContinuousOn D (Icc p q)) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hbb : BddBelow (quadratureDomain D z p q)) :
    quadratureLeftEReal D z p q = ((sInf (quadratureDomain D z p q) : ℝ) : EReal) := by
  have hc := isConnected_quadratureDomain hpq hD hz
  have hlt := (bot_lt_quadratureLeftEReal_iff hpq).mpr hbb
  have h0 : quadratureLeftEReal D z p q ≤ (0 : EReal) :=
    sInf_le ⟨0, zero_mem_quadratureDomain hpq, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, quadratureLeftEReal D z p q = m := by
    cases h : quadratureLeftEReal D z p q
    · exact False.elim (hlt.ne' h)
    · exact ⟨_, rfl⟩
    · exact False.elim (not_lt_of_ge h0 (h ▸ EReal.coe_lt_top 0))
  have hmeq : m = sInf (quadratureDomain D z p q) := le_antisymm
    (le_csInf hc.nonempty fun x hx ↦ EReal.coe_le_coe_iff.mp (hm ▸ sInf_le ⟨x, hx, rfl⟩))
    (EReal.coe_le_coe_iff.mp (hm ▸ le_sInf fun e ⟨x, hx, he⟩ ↦
      he ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbb hx)))
  rw [hm, hmeq]

private lemma quadratureLeftEReal_eq_bot {D z : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hnbb : ¬ BddBelow (quadratureDomain D z p q)) :
    quadratureLeftEReal D z p q = ⊥ :=
  le_bot_iff.mp (not_lt.mp ((bot_lt_quadratureLeftEReal_iff hpq).not.mpr hnbb))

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

private lemma isSharpAtLiteral_congr_open {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {U : Set ℝ}
    {φ₁ φ₂ : ℝ → ℝ} {ℓ : ℝ} (hU : IsOpen U) (heq : EqOn φ₁ φ₂ U)
    (hs : IsSharpAtLiteral a₀ b₀ h D g c U φ₁ ℓ) : IsSharpAtLiteral a₀ b₀ h D g c U φ₂ ℓ := by
  obtain ⟨ξ, hξU, hφξ, hnd, hcl⟩ := hs
  have hev : φ₁ =ᶠ[𝓝 ξ] φ₂ := eventually_of_mem (hU.mem_nhds hξU) heq
  refine ⟨ξ, hξU, heq hξU ▸ hφξ, fun hd ↦ hnd (hd.congr_of_eventuallyEq hev),
    isClassicalTWOn_congr_open (hU.sdiff isClosed_singleton) (heq.mono sdiff_subset) hcl⟩

private lemma derivWithin_nonpos_right_of_pos_zero {p q : ℝ} (hpq : p < q) {D : ℝ → ℝ}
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

private lemma not_bddBelow_of_Iio_equiv {D z : ℝ → ℝ} {p q ξ_p ξ_m : ℝ}
    (hdom : ∀ ξ, ξ ∈ Iio ξ_p ↔ ξ - ξ_m ∈ quadratureDomain D z p q) :
    ¬ BddBelow (quadratureDomain D z p q) := by
  rintro ⟨M, hM⟩
  let ξ₀ := min ξ_p (M + ξ_m) - 1
  have hξ₀ : ξ₀ ∈ Iio ξ_p := show ξ₀ < ξ_p by dsimp [ξ₀]; linarith [min_le_left ξ_p (M + ξ_m)]
  have hle : M ≤ ξ₀ - ξ_m := hM ((hdom ξ₀).mp hξ₀)
  dsimp [ξ₀] at hle; linarith [min_le_right ξ_p (M + ξ_m)]

private lemma bddBelow_of_Ioo_equiv {D z : ℝ → ℝ} {p q ξ_q ξ_p ξ_m : ℝ}
    (hdom : ∀ ξ, ξ ∈ Ioo ξ_q ξ_p ↔ ξ - ξ_m ∈ quadratureDomain D z p q) :
    BddBelow (quadratureDomain D z p q) := by
  refine ⟨ξ_q - ξ_m, fun y hy ↦ ?_⟩
  have hmem : y + ξ_m ∈ Ioo ξ_q ξ_p := (hdom (y + ξ_m)).mpr (by simpa only [add_sub_cancel_right])
  linarith [hmem.1]

end Helpers

/-! ### 3. Forward First-Order Flux Reduction -/

section FluxReduction

private lemma semiWavefrontFrom_gt_left {p q : ℝ} (hpq : p < q) {f D g : ℝ → ℝ} {c ξ_p : ℝ}
    {φ : ℝ → ℝ} (hgp : 0 < g p) (hφ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ) :
    ∀ ξ ∈ Iio ξ_p, p < φ ξ := by
  intro ξ₀ hξ₀
  have hmem := hφ.1.1.2.1 ξ₀ hξ₀
  refine lt_of_le_of_ne hmem.1 fun heq ↦ ?_
  refine not_isDegenerateTWSol_of_constant_on_Ioo (a := ξ₀) (b := ξ_p) (v := p) hξ₀
    (fun _ hτ ↦ hτ.2) (fun τ hτ ↦ ?_) hgp.ne' hφ.1.1
  exact le_antisymm (heq ▸ hφ.2.1 hξ₀ hτ.2 hτ.1.le) (hφ.1.1.2.1 τ hτ.2).1

private lemma image_Iio_eq_Ioo_of_lt_right {p q ξ_p : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Iio ξ_p)) (hanti : AntitoneOn φ (Iio ξ_p))
    (hbot : Tendsto φ atBot (𝓝 q)) (hright : Tendsto φ (𝓝[<] ξ_p) (𝓝 p))
    (hgt : ∀ ξ ∈ Iio ξ_p, p < φ ξ) (hlt : ∀ ξ ∈ Iio ξ_p, φ ξ < q) :
    φ '' Iio ξ_p = Ioo p q := by
  ext r; refine ⟨by rintro ⟨ξ, hξ, rfl⟩; exact ⟨hgt ξ hξ, hlt ξ hξ⟩, fun hr ↦ ?_⟩
  obtain ⟨ξ₁, hξ₁_gt, hξ₁_lt⟩ :=
    ((hbot.eventually (Ioi_mem_nhds hr.2)).and (Iio_mem_atBot ξ_p)).exists
  obtain ⟨ξ₂, hξ₂_lt, hξ₂_mem⟩ :=
    ((hright.eventually (Iio_mem_nhds hr.1)).and self_mem_nhdsWithin).exists
  have h12 : ξ₁ ≤ ξ₂ := by
    by_contra! hlt_ξ; linarith [hanti hξ₂_mem hξ₁_lt hlt_ξ.le]
  have hIcc_sub : Icc ξ₁ ξ₂ ⊆ Iio ξ_p := fun τ hτ ↦ hτ.2.trans_lt hξ₂_mem
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' h12 (hcont.mono hIcc_sub)
    ⟨hξ₂_lt.le, hξ₁_gt.le⟩
  exact ⟨ξ, hIcc_sub hξ_mem, hξ_eq⟩

private lemma image_Ioo_eq_Ioo_of_cut {p q ξ_q ξ_p : ℝ} {φ : ℝ → ℝ} (hξq : ξ_q < ξ_p)
    (hcont : ContinuousOn φ (Iio ξ_p)) (hanti : AntitoneOn φ (Iio ξ_p))
    (hval : φ ξ_q = q) (hright : Tendsto φ (𝓝[<] ξ_p) (𝓝 p))
    (hgt : ∀ ξ ∈ Ioo ξ_q ξ_p, p < φ ξ) (hlt : ∀ ξ ∈ Ioo ξ_q ξ_p, φ ξ < q) :
    φ '' Ioo ξ_q ξ_p = Ioo p q := by
  ext r; refine ⟨by rintro ⟨ξ, hξ, rfl⟩; exact ⟨hgt ξ hξ, hlt ξ hξ⟩, fun hr ↦ ?_⟩
  have hφ_lim_q : Tendsto φ (𝓝[>] ξ_q) (𝓝 q) := by
    rw [← hval]
    exact (hcont.continuousAt (isOpen_Iio.mem_nhds hξq)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ξ₁, hξ₁_gt, hξ₁_mem⟩ :=
    ((hφ_lim_q.eventually (Ioi_mem_nhds hr.2)).and (Ioo_mem_nhdsGT hξq)).exists
  obtain ⟨ξ₂, hξ₂_lt, hξ₂_mem⟩ :=
    ((hright.eventually (Iio_mem_nhds hr.1)).and (Ioo_mem_nhdsLT hξq)).exists
  have h12 : ξ₁ ≤ ξ₂ := by
    by_contra! hlt_ξ; linarith [hanti hξ₂_mem.2 hξ₁_mem.2 hlt_ξ.le]
  have hIcc_sub : Icc ξ₁ ξ₂ ⊆ Ioo ξ_q ξ_p := Icc_subset_Ioo hξ₁_mem.1 hξ₂_mem.2
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' h12
    (hcont.mono (hIcc_sub.trans fun _ h ↦ h.2)) ⟨hξ₂_lt.le, hξ₁_gt.le⟩
  exact ⟨ξ, hIcc_sub hξ_mem, hξ_eq⟩

/-- **Forward first-order flux reduction for `ODE.IsPosSemiWavefrontFrom`**: every decreasing
semi-wavefront on `(-∞, ξ_p)` with `D > 0` on `(p, q)` and `g > 0` on `[p, q)` satisfies `p < φ`
everywhere, has strictly negative derivative wherever `φ < q`, has unique first-order flux
`z = ODE.singularFlux p q h D g c 0`, satisfies `(D(φ) φ')(ξ_p⁻) = z(p)`, and either stays
strictly below `q` on all of `(-∞, ξ_p)` (with `(D(φ) φ')(-∞) = 0`) or attains `q` on a constant
left tail `(-∞, ξ_q]` with `φ < q` on `(ξ_q, ξ_p)` and `(D(φ) φ')(ξ_q⁺) = 0`. -/
public theorem semiWavefrontFrom_flux_reduction {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    {c ξ_p : ℝ} {φ : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (hφ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ) :
    (∀ ξ ∈ Iio ξ_p, p < φ ξ) ∧
      (∀ ξ ∈ Iio ξ_p, p < φ ξ → φ ξ < q → deriv φ ξ < 0) ∧
      (∀ ξ ∈ Iio ξ_p, φ ξ < q → D (φ ξ) * deriv φ ξ = singularFlux p q h D g c 0 (φ ξ)) ∧
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_p) (𝓝 (singularFlux p q h D g c 0 p)) ∧
      (((∀ ξ ∈ Iio ξ_p, φ ξ < q) ∧ φ '' Iio ξ_p = Ioo p q ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) atBot (𝓝 0)) ∨
        (∃ ξ_q ∈ Iio ξ_p, (∀ ξ ∈ Iic ξ_q, φ ξ = q) ∧ (∀ ξ ∈ Ioo ξ_q ξ_p, φ ξ < q) ∧
          φ '' Ioo ξ_q ξ_p = Ioo p q ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 0))) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hgp : 0 < g p := hg_pos p (left_mem_Ico.mpr hpq)
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ico_self hr))
  have hgt_p := semiWavefrontFrom_gt_left hpq hgp hφ
  by_cases hall : ∀ ξ ∈ Iio ξ_p, φ ξ < q
  · have him := image_Iio_eq_Ioo_of_lt_right hφ.1.1.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2 hgt_p hall
    have hD_ne : ∀ ξ ∈ Iio ξ_p, D (φ ξ) ≠ 0 := fun ξ hξ ↦
      (hD_pos (φ ξ) ⟨hgt_p ξ hξ, hall ξ hξ⟩).ne'
    have hg_ne : ∀ ξ ∈ Iio ξ_p, g (φ ξ) ≠ 0 := fun ξ hξ ↦
      (hg_pos (φ ξ) ⟨(hgt_p ξ hξ).le, hall ξ hξ⟩).ne'
    have hneg := deriv_neg_of_isKirchhoffTWSol_antitoneOn hpq isOpen_Iio hf1 hf_deriv hD1 hg
      hφ.1 hφ.2.1 hD_ne hg_ne
    have hcl := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Iio Subset.rfl hf1 hf_deriv hD1 hg
      hφ.1 hD_ne).isClassicalTWOn isOpen_Iio hh hD1.continuousOn hg
    obtain ⟨z, hz, hz_eq, hzp_lim, hzq_lim⟩ := exists_isFirstOrderFluxSol_of_isKirchhoffTWSol
      hpq isOpen_Iio isConnected_Iio hf1 hf_deriv hD1 hg Subset.rfl hh hD_pos hφ.1 hneg him
    have hstrict := strictAntiOn_of_isConnected_deriv_neg isConnected_Iio hcl.2.1 hneg
    obtain ⟨-, hdom, -⟩ := invFunOn_eq_add_quadratureCoord hpq isOpen_Iio isConnected_Iio
      hD1.continuousOn hD_pos hcl hneg him hz hz_eq
    have hnbb : ¬ BddBelow (quadratureDomain D z p q) := not_bddBelow_of_Iio_equiv hdom
    have hzq : z q = 0 :=
      flux_right_eq_zero_of_not_bddBelow hpq hD1.continuousOn (fun r hr ↦ (hD_pos r hr).le) hz hnbb
    have heq_sf : EqOn z (singularFlux p q h D g c 0) (Icc p q) :=
      eqOn_singularFlux hpq hh hD1.continuousOn hg hdg c le_rfl hz.1 hz.2 hzq
    have hlim_R : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_p)
        (𝓝 (singularFlux p q h D g c 0 p)) := by
      rw [← heq_sf (left_mem_Icc.mpr hpq.le)]
      exact (tendsto_comp_invFunOn_nhdsGT_Iio_iff hstrict him).mp hzp_lim
    have hlim_L : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) atBot (𝓝 0) := by
      rw [← hzq]
      exact (tendsto_comp_invFunOn_nhdsLT_Iio_iff hstrict him).mp hzq_lim
    refine ⟨hgt_p, fun ξ hξ _ _ ↦ hneg ξ hξ, fun ξ hξ _ ↦ ?_, hlim_R, Or.inl ⟨hall, him, hlim_L⟩⟩
    rw [← hz_eq ξ hξ, heq_sf ⟨(hgt_p ξ hξ).le, (hall ξ hξ).le⟩]
  · push Not at hall
    obtain ⟨ξ₀, hξ₀_lt, hξ₀_ge⟩ := hall
    let A : Set ℝ := {ξ ∈ Iio ξ_p | φ ξ = q}
    have hA_ne : A.Nonempty := ⟨ξ₀, hξ₀_lt, le_antisymm (hφ.1.1.2.1 ξ₀ hξ₀_lt).2 hξ₀_ge⟩
    obtain ⟨ξ₁, hξ₁_lt_q, hξ₁_mem⟩ :=
      ((hφ.2.2.2.eventually (Iio_mem_nhds hpq)).and self_mem_nhdsWithin).exists
    have hA_ub : ∀ a ∈ A, a ≤ ξ₁ := fun a ha ↦ by
      by_contra! hlt
      have h1 : φ a ≤ φ ξ₁ := hφ.2.1 hξ₁_mem ha.1 hlt.le
      linarith [ha.2]
    have hA_bdd : BddAbove A := ⟨ξ₁, hA_ub⟩
    let ξ_q := sSup A
    have hξq_le_ξ₁ : ξ_q ≤ ξ₁ := csSup_le hA_ne hA_ub
    have hξq_lt : ξ_q < ξ_p := hξq_le_ξ₁.trans_lt hξ₁_mem
    have hconst_lt : ∀ ξ < ξ_q, φ ξ = q := fun ξ hξ ↦ by
      obtain ⟨a, ha, hξa⟩ := exists_lt_of_lt_csSup hA_ne hξ
      have hξ_mem : ξ ∈ Iio ξ_p := hξa.trans ha.1
      exact le_antisymm (hφ.1.1.2.1 ξ hξ_mem).2 (ha.2 ▸ hφ.2.1 hξ_mem ha.1 hξa.le)
    have hφ_ξq : φ ξ_q = q := by
      have hlim1 : Tendsto φ (𝓝[<] ξ_q) (𝓝 (φ ξ_q)) :=
        (hφ.1.1.1.continuousAt (isOpen_Iio.mem_nhds hξq_lt)).tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto φ (𝓝[<] ξ_q) (𝓝 q) :=
        tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ξ (hξ : ξ < ξ_q) ↦
          (hconst_lt ξ hξ).symm)
      exact tendsto_nhds_unique hlim1 hlim2
    have hconst : ∀ ξ ∈ Iic ξ_q, φ ξ = q := fun ξ hξ ↦
      hξ.eq_or_lt.elim (fun h ↦ h ▸ hφ_ξq) (hconst_lt ξ)
    have hlt_q : ∀ ξ ∈ Ioo ξ_q ξ_p, φ ξ < q := fun ξ hξ ↦
      lt_of_le_of_ne (hφ.1.1.2.1 ξ hξ.2).2 fun heq ↦ hξ.1.not_ge (le_csSup hA_bdd ⟨hξ.2, heq⟩)
    have him := image_Ioo_eq_Ioo_of_cut hξq_lt hφ.1.1.1 hφ.2.1 hφ_ξq hφ.2.2.2
      (fun ξ hξ ↦ hgt_p ξ hξ.2) hlt_q
    have hsub : Ioo ξ_q ξ_p ⊆ Iio ξ_p := fun _ h ↦ h.2
    have hK_oo : IsKirchhoffTWSol p q hpq.le f D g c (Ioo ξ_q ξ_p) φ := hφ.1.mono hsub
    have hD_ne : ∀ ξ ∈ Ioo ξ_q ξ_p, D (φ ξ) ≠ 0 := fun ξ hξ ↦
      (hD_pos (φ ξ) ⟨hgt_p ξ hξ.2, hlt_q ξ hξ⟩).ne'
    have hg_ne : ∀ ξ ∈ Ioo ξ_q ξ_p, g (φ ξ) ≠ 0 := fun ξ hξ ↦
      (hg_pos (φ ξ) ⟨(hgt_p ξ hξ.2).le, hlt_q ξ hξ⟩).ne'
    have hneg := deriv_neg_of_isKirchhoffTWSol_antitoneOn hpq isOpen_Ioo hf1 hf_deriv hD1 hg
      hK_oo (hφ.2.1.mono hsub) hD_ne hg_ne
    have hcl := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo hsub hf1 hf_deriv hD1 hg
      hφ.1 hD_ne).isClassicalTWOn isOpen_Ioo hh hD1.continuousOn hg
    obtain ⟨z, hz, hz_eq, hzp_lim, hzq_lim⟩ := exists_isFirstOrderFluxSol_of_isKirchhoffTWSol
      hpq isOpen_Ioo (isConnected_Ioo hξq_lt) hf1 hf_deriv hD1 hg Subset.rfl hh hD_pos hK_oo
      hneg him
    have hstrict := strictAntiOn_of_isConnected_deriv_neg (isConnected_Ioo hξq_lt) hcl.2.1 hneg
    have hlim_L : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 (z q)) :=
      (tendsto_comp_invFunOn_nhdsLT_Ioo_iff hξq_lt hstrict him).mp hzq_lim
    have hzq : z q = 0 := flux_eq_zero_of_constant_tail_left isOpen_Iio isConnected_Iio hξq_lt
      hf1.continuousOn hg hφ.1 (fun ξ _ hle ↦ hconst ξ hle) hlim_L
    have heq_sf : EqOn z (singularFlux p q h D g c 0) (Icc p q) :=
      eqOn_singularFlux hpq hh hD1.continuousOn hg hdg c le_rfl hz.1 hz.2 hzq
    have hlim_R : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_p)
        (𝓝 (singularFlux p q h D g c 0 p)) := by
      rw [← heq_sf (left_mem_Icc.mpr hpq.le)]
      exact (tendsto_comp_invFunOn_nhdsGT_Ioo_iff hξq_lt hstrict him).mp hzp_lim
    have hmem_oo : ∀ {ξ}, ξ ∈ Iio ξ_p → φ ξ < q → ξ ∈ Ioo ξ_q ξ_p := fun {ξ} hξ hlt ↦
      ⟨lt_of_not_ge fun hle ↦ (hconst ξ hle ▸ hlt).false, hξ⟩
    refine ⟨hgt_p, fun ξ hξ _ hlt ↦ hneg ξ (hmem_oo hξ hlt), fun ξ hξ hlt ↦ ?_, hlim_R,
      Or.inr ⟨ξ_q, hξq_lt, hconst, hlt_q, him, hzq ▸ hlim_L⟩⟩
    rw [← hz_eq ξ (hmem_oo hξ hlt), heq_sf ⟨(hgt_p ξ hξ).le, hlt.le⟩]

end FluxReduction

/-! ### 4. Global Existence and Shift Uniqueness -/

section ExistenceUniqueness

/-- **Global existence of semi-wavefronts for every speed `c ∈ ℝ`**: under `D > 0` on `(p, q)`,
`g q = 0`, and `g > 0` on `[p, q)`, there exists a decreasing semi-wavefront on `(-∞, ξ_p)` for
every real wave speed `c`. -/
public theorem exists_semiWavefrontFrom_all {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hgq : g q = 0) (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (c : ℝ) :
    ∃ (ξ_p : ℝ) (φ : ℝ → ℝ), IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hgp : 0 < g p := hg_pos p (left_mem_Ico.mpr hpq)
  let z := singularFlux p q h D g c 0
  obtain ⟨(hz : IsFirstOrderFluxSol h D g c p q z), hzq⟩ :=
    singularFlux_zero_spec hpq hf1 hf_deriv hD1 hg hD_pos hg_pos c
  let J := quadratureDomain D z p q
  have hba : BddAbove J :=
    bddAbove_quadratureDomain_of_pos_reaction hpq hh hD1 hg hD_pos hgp hz
  let ξ_p := sSup J
  have hR_eq : quadratureRightEReal D z p q = (ξ_p : EReal) :=
    quadratureRightEReal_eq_coe_sSup hpq hD1.continuousOn hz hba
  have hanti_J : AntitoneOn (profileOfFlux D z p q) J :=
    (strictAntiOn_of_isConnected_deriv_neg (isConnected_quadratureDomain hpq hD1.continuousOn hz)
      (fun ξ hξ ↦ (hasDerivAt_profileOfFlux hpq hD1.continuousOn hD_pos hz hξ).differentiableAt)
      (fun ξ hξ ↦ deriv_profileOfFlux_neg hpq hD1.continuousOn hD_pos hz hξ)).antitoneOn
  have hright_J : Tendsto (profileOfFlux D z p q) (𝓝[<] ξ_p) (𝓝 p) :=
    tendsto_profileOfFlux_nhdsLT_of_bddAbove hpq hD1.continuousOn hD_pos hz hba
  by_cases hbb : BddBelow J
  · let ξ_q := sInf J
    have hL_eq : quadratureLeftEReal D z p q = (ξ_q : EReal) :=
      quadratureLeftEReal_eq_coe_sInf hpq hD1.continuousOn hz hbb
    have hJ_eq : J = Ioo ξ_q ξ_p := by
      ext ξ
      simp only [J, mem_quadratureDomain_iff_ereal hpq hD1.continuousOn hD_pos hz,
        hL_eq, hR_eq, EReal.coe_lt_coe_iff, mem_Ioo]
    have hξq_lt : ξ_q < ξ_p := by
      have h0 : (0 : ℝ) ∈ Ioo ξ_q ξ_p := hJ_eq ▸ zero_mem_quadratureDomain hpq
      exact h0.1.trans h0.2
    let φext : ℝ → ℝ := fun ξ ↦ if ξ ≤ ξ_q then q else profileOfFlux D z p q ξ
    have hIext_eq : {ξ : ℝ | (ξ : EReal) < quadratureRightEReal D z p q} = Iio ξ_p := by
      ext ξ; simp only [mem_ofPred_eq, hR_eq, EReal.coe_lt_coe_iff, mem_Iio]
    have hK := isKirchhoffTWSol_profileOfFlux_extendLeft hpq hf_deriv hf1.continuousOn hh
      hD1.continuousOn hg hD_pos hz hzq hgq hbb
    rw [hIext_eq] at hK
    refine ⟨ξ_p, φext, hK, fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
    · dsimp only [φext]
      by_cases hx_le : x ≤ ξ_q
      · rw [ite_eq_left hx_le]
        by_cases hy_le : y ≤ ξ_q
        · rw [ite_eq_left hy_le]
        · rw [ite_eq_right hy_le]
          have hyJ : y ∈ J := hJ_eq.symm ▸ ⟨not_le.mp hy_le, hy⟩
          exact (profileOfFlux_mem_Ioo D z p q hyJ).2.le
      · have hy_gt : ξ_q < y := (not_le.mp hx_le).trans_le hxy
        rw [ite_eq_right hx_le, ite_eq_right hy_gt.not_ge]
        exact hanti_J (hJ_eq.symm ▸ ⟨not_le.mp hx_le, hx⟩) (hJ_eq.symm ▸ ⟨hy_gt, hy⟩) hxy
    · exact tendsto_const_nhds.congr' (eventually_of_mem (Iic_mem_atBot ξ_q) fun ξ (hξ : ξ ≤ ξ_q) ↦
        (ite_eq_left hξ).symm)
    · exact hright_J.congr' (eventually_of_mem (Ioo_mem_nhdsLT hξq_lt) fun ξ hξ ↦
        (ite_eq_right hξ.1.not_ge).symm)
  · have hL_eq : quadratureLeftEReal D z p q = ⊥ := quadratureLeftEReal_eq_bot hpq hbb
    have hJ_eq : J = Iio ξ_p := by
      ext ξ
      simp only [J, mem_quadratureDomain_iff_ereal hpq hD1.continuousOn hD_pos hz,
        hL_eq, hR_eq, EReal.bot_lt_coe, true_and, EReal.coe_lt_coe_iff, mem_Iio]
    have hK := isKirchhoffTWSol_profileOfFlux hpq hf_deriv hf1.continuousOn hh hD1.continuousOn hg
      hD_pos hz
    rw [show quadratureDomain D z p q = Iio ξ_p from hJ_eq] at hK
    refine ⟨ξ_p, profileOfFlux D z p q, hK, hJ_eq ▸ hanti_J, ?_, hright_J⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    let r₀ := max ((p + q) / 2) (q - ε / 2)
    have hr₀ : r₀ ∈ Ioo p q := ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
    let ξ₀ := quadratureCoord D z p q r₀
    have hξ₀_J : ξ₀ ∈ J := ⟨r₀, hr₀, rfl⟩
    have hξ₀_lt : ξ₀ ∈ Iio ξ_p := hJ_eq ▸ hξ₀_J
    refine eventually_of_mem (Iic_mem_atBot ξ₀) fun ξ (hξ : ξ ≤ ξ₀) ↦ ?_
    have hξ_J : ξ ∈ J := hJ_eq.symm ▸ show ξ ∈ Iio ξ_p from hξ.trans_lt hξ₀_lt
    have hφξ := profileOfFlux_mem_Ioo D z p q hξ_J
    have hge : r₀ ≤ profileOfFlux D z p q ξ := by
      rw [← profileOfFlux_quadratureCoord hpq hD1.continuousOn hD_pos hz hr₀]
      exact hanti_J hξ_J hξ₀_J hξ
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right ((p + q) / 2) (q - ε / 2)], by linarith [hφξ.2]⟩

/-- **Global existence of semi-wavefronts at any prescribed right endpoint `ξ_p`** and wave speed
`c ∈ ℝ`. -/
public theorem exists_semiWavefrontFrom_at {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hgq : g q = 0) (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (c ξ_p : ℝ) :
    ∃ φ : ℝ → ℝ, IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ := by
  obtain ⟨ξ₀, φ, hφ⟩ :=
    exists_semiWavefrontFrom_all hpq hf1 hf_deriv hD1 hg hD_pos hgq hg_pos c
  refine ⟨fun ξ ↦ φ (ξ + (ξ₀ - ξ_p)), ?_⟩
  simpa only [sub_sub_cancel] using hφ.comp_add_right (ξ₀ - ξ_p)

/-- **Uniqueness up to horizontal translation** for `ODE.IsPosSemiWavefrontFrom`: any two
decreasing semi-wavefronts at the same speed `c` ending at `ξ₁` and `ξ₂` satisfy
`φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁))` for all `ξ < ξ₁`. -/
public theorem semiWavefrontFrom_shift_unique {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    {c ξ₁ ξ₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (hφ₁ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ₁ φ₁)
    (hφ₂ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ₂ φ₂) :
    ∀ ξ ∈ Iio ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  let z := singularFlux p q h D g c 0
  obtain ⟨hz, -⟩ := singularFlux_zero_spec hpq hf1 hf_deriv hD1 hg hD_pos hg_pos c
  obtain ⟨hgt₁, hneg₁, hz₁, -, htail₁⟩ :=
    semiWavefrontFrom_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ₁
  obtain ⟨hgt₂, hneg₂, hz₂, -, htail₂⟩ :=
    semiWavefrontFrom_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ₂
  have hcl_Iio : ∀ {ξ_r : ℝ} {φ : ℝ → ℝ}, IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_r φ →
      (∀ ξ ∈ Iio ξ_r, p < φ ξ) → (∀ ξ ∈ Iio ξ_r, φ ξ < q) →
      IsClassicalTWOn p q h D g c (Iio ξ_r) φ := fun hφ hgt hlt ↦
    (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Iio Subset.rfl hf1 hf_deriv hD1 hg hφ.1
      fun ξ hξ ↦ (hD_pos _ ⟨hgt ξ hξ, hlt ξ hξ⟩).ne').isClassicalTWOn
      isOpen_Iio hh hD1.continuousOn hg
  have hcl_Ioo : ∀ {ξ_q ξ_r : ℝ} {φ : ℝ → ℝ}, IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_r φ →
      (∀ ξ ∈ Iio ξ_r, p < φ ξ) → (∀ ξ ∈ Ioo ξ_q ξ_r, φ ξ < q) →
      IsClassicalTWOn p q h D g c (Ioo ξ_q ξ_r) φ := fun hφ hgt hlt ↦
    (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo (fun _ h ↦ h.2) hf1 hf_deriv hD1 hg hφ.1
      fun ξ hξ ↦ (hD_pos _ ⟨hgt ξ hξ.2, hlt ξ hξ⟩).ne').isClassicalTWOn
      isOpen_Ioo hh hD1.continuousOn hg
  have hmixed : ∀ {ξ_a ξ_q ξ_b : ℝ} {φ_a φ_b : ℝ → ℝ},
      IsClassicalTWOn p q h D g c (Iio ξ_a) φ_a → (∀ ξ ∈ Iio ξ_a, deriv φ_a ξ < 0) →
      φ_a '' Iio ξ_a = Ioo p q → (∀ ξ ∈ Iio ξ_a, z (φ_a ξ) = D (φ_a ξ) * deriv φ_a ξ) →
      ξ_q < ξ_b → IsClassicalTWOn p q h D g c (Ioo ξ_q ξ_b) φ_b →
      (∀ ξ ∈ Ioo ξ_q ξ_b, deriv φ_b ξ < 0) → φ_b '' Ioo ξ_q ξ_b = Ioo p q →
      (∀ ξ ∈ Ioo ξ_q ξ_b, z (φ_b ξ) = D (φ_b ξ) * deriv φ_b ξ) → False :=
    fun hca hna hima hza hqb hcb hnb himb hzb ↦ by
      obtain ⟨-, hdom_a, -⟩ := invFunOn_eq_add_quadratureCoord hpq isOpen_Iio isConnected_Iio
        hD1.continuousOn hD_pos hca hna hima hz hza
      obtain ⟨-, hdom_b, -⟩ := invFunOn_eq_add_quadratureCoord hpq isOpen_Ioo (isConnected_Ioo hqb)
        hD1.continuousOn hD_pos hcb hnb himb hz hzb
      exact not_bddBelow_of_Iio_equiv hdom_a (bddBelow_of_Ioo_equiv hdom_b)
  rcases htail₁ with ⟨hlt₁, him₁, -⟩ | ⟨ξq₁, hξq₁, hconst₁, hlt₁, him₁, -⟩ <;>
    rcases htail₂ with ⟨hlt₂, him₂, -⟩ | ⟨ξq₂, hξq₂, hconst₂, hlt₂, him₂, -⟩
  · exact shift_eq_Iio_of_eqOn_flux hpq hD1.continuousOn hD_pos (hcl_Iio hφ₁ hgt₁ hlt₁)
      (fun ξ hξ ↦ hneg₁ ξ hξ (hgt₁ ξ hξ) (hlt₁ ξ hξ)) him₁ (hcl_Iio hφ₂ hgt₂ hlt₂)
      (fun ξ hξ ↦ hneg₂ ξ hξ (hgt₂ ξ hξ) (hlt₂ ξ hξ)) him₂ hz
      (fun ξ hξ ↦ (hz₁ ξ hξ (hlt₁ ξ hξ)).symm) (fun ξ hξ ↦ (hz₂ ξ hξ (hlt₂ ξ hξ)).symm)
  · exact (hmixed (hcl_Iio hφ₁ hgt₁ hlt₁) (fun ξ hξ ↦ hneg₁ ξ hξ (hgt₁ ξ hξ) (hlt₁ ξ hξ)) him₁
      (fun ξ hξ ↦ (hz₁ ξ hξ (hlt₁ ξ hξ)).symm) hξq₂ (hcl_Ioo hφ₂ hgt₂ hlt₂)
      (fun ξ hξ ↦ hneg₂ ξ hξ.2 (hgt₂ ξ hξ.2) (hlt₂ ξ hξ)) him₂
      (fun ξ hξ ↦ (hz₂ ξ hξ.2 (hlt₂ ξ hξ)).symm)).elim
  · exact (hmixed (hcl_Iio hφ₂ hgt₂ hlt₂) (fun ξ hξ ↦ hneg₂ ξ hξ (hgt₂ ξ hξ) (hlt₂ ξ hξ)) him₂
      (fun ξ hξ ↦ (hz₂ ξ hξ (hlt₂ ξ hξ)).symm) hξq₁ (hcl_Ioo hφ₁ hgt₁ hlt₁)
      (fun ξ hξ ↦ hneg₁ ξ hξ.2 (hgt₁ ξ hξ.2) (hlt₁ ξ hξ)) him₁
      (fun ξ hξ ↦ (hz₁ ξ hξ.2 (hlt₁ ξ hξ)).symm)).elim
  · obtain ⟨hlen, heq_oo⟩ := shift_eq_Ioo_of_eqOn_flux hpq hξq₁ hξq₂ hD1.continuousOn hD_pos
      (hcl_Ioo hφ₁ hgt₁ hlt₁) (fun ξ hξ ↦ hneg₁ ξ hξ.2 (hgt₁ ξ hξ.2) (hlt₁ ξ hξ)) him₁
      (hcl_Ioo hφ₂ hgt₂ hlt₂) (fun ξ hξ ↦ hneg₂ ξ hξ.2 (hgt₂ ξ hξ.2) (hlt₂ ξ hξ)) him₂ hz
      (fun ξ hξ ↦ (hz₁ ξ hξ.2 (hlt₁ ξ hξ)).symm) (fun ξ hξ ↦ (hz₂ ξ hξ.2 (hlt₂ ξ hξ)).symm)
    have hshift : ξq₂ - ξq₁ = ξ₂ - ξ₁ := by linarith
    intro ξ hξ
    by_cases hle : ξ ≤ ξq₁
    · rw [hconst₁ ξ hle, hconst₂ (ξ + (ξ₂ - ξ₁)) (show ξ + (ξ₂ - ξ₁) ≤ ξq₂ by linarith)]
    · rw [← hshift]; exact heq_oo ξ ⟨not_le.mp hle, hξ⟩

end ExistenceUniqueness

/-! ### 5. Critical Threshold Speed and Right-Endpoint Slope Classification -/

section ThresholdAndRightSlope

/-- **Threshold speed for `ODE.IsPosSemiWavefrontFrom`**: when `D p = 0`, `D > 0` on `(p, q)`, and
`g > 0` on `[p, q)`, there exists a critical speed `c_*` characterizing vanishing right-endpoint
flux (`(D(φ) φ')(ξ_p⁻) = 0 ↔ c_* ≤ c`), obeying the difference-quotient and characteristic-root
lower bound and the Marcelli–Papalini integral-mean upper bound. -/
public theorem exists_semiWavefrontFrom_threshold {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : D p = 0) (hg_pos : ∀ r ∈ Ico p q, 0 < g r) :
    ∃ c_star : ℝ,
      (∀ c : ℝ, singularFlux p q h D g c 0 p = 0 ↔ c_star ≤ c) ∧
      max (sSup (diffQuot f p '' Ioc p q))
        (h p + 2 * Real.sqrt (derivWithin D (Icc p q) p * g p)) ≤ c_star ∧
      c_star ≤ sSup (diffQuot f p '' Ioc p q) +
        2 * Real.sqrt (sSup ((fun φ ↦ (φ - p)⁻¹ *
          ∫ s in p..φ, D s * g s / (s - p)) '' Ioc p q)) ∧
      ∀ (c ξ_p : ℝ) (φ : ℝ → ℝ), IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ →
        (c_star ≤ c → Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_p) (𝓝 0)) ∧
        (c < c_star → ∃ ℓ < 0, Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_p) (𝓝 ℓ)) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Ico_self hr))
  have hIcc : Icc p q ∈ 𝓝[Ici p] p := Icc_mem_nhdsGE hpq
  have hDd : HasDerivWithinAt D (derivWithin D (Icc p q) p) (Ici p) p :=
    ((hD1.differentiableOn one_ne_zero p (left_mem_Icc.mpr hpq.le)).hasDerivWithinAt
      ).mono_of_mem_nhdsWithin hIcc
  have hgc : ContinuousWithinAt g (Ici p) p :=
    (hg.continuousWithinAt (left_mem_Icc.mpr hpq.le)).mono_left (nhdsWithin_le_iff.mpr hIcc)
  have hdini := Real.hasDerivWithinAt_Ioi_iff_dini.mp
    ((hasDerivWithinAt_mul_of_left_zero hDp hDd hgc).mono Ioi_subset_Ici_self)
  have hdg_top : Real.upperRightDini (fun r ↦ D r * g r) p < ⊤ := by
    rw [hdini.1]; exact EReal.coe_lt_top _
  obtain ⟨c_star, hlo, hmp, -, -, h_sf_iff, -⟩ := exists_singularFlux_threshold hpq hf_deriv hh
    hD1.continuousOn hg hdg (by rw [hDp, zero_mul]) hdg_top
  rw [hdini.2, EReal.toReal_coe] at hlo
  refine ⟨c_star, h_sf_iff, hlo, hmp, fun c ξ_p φ hφ ↦ ?_⟩
  obtain ⟨-, -, -, hlim, -⟩ :=
    semiWavefrontFrom_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
  refine ⟨fun hc_ge ↦ by rwa [(h_sf_iff c).mpr hc_ge] at hlim, fun hc_lt ↦ ?_⟩
  have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c le_rfl
  have hzsol : IsFirstOrderFluxSol h D g c p q (singularFlux p q h D g c 0) := ⟨hzs.1, hzs.2.1⟩
  have hle : singularFlux p q h D g c 0 p ≤ 0 := hzsol.nonpos hpq (left_mem_Icc.mpr hpq.le)
  have hne : singularFlux p q h D g c 0 p ≠ 0 := fun h0 ↦ hc_lt.not_ge ((h_sf_iff c).mp h0)
  exact ⟨singularFlux p q h D g c 0 p, lt_of_le_of_ne hle hne, hlim⟩

/-- **Right-endpoint slope classification at `ξ_p⁻`**: given the threshold speed `c_*` for
`D p = 0` and `g > 0` on `[p, q)`, every semi-wavefront `φ` at speed `c` has limiting slope
`g p / s_-(d, g p, h p, c)` when `c_* < c`, `g p / s_+(d, g p, h p, c_*)` when `c = c_*` and
`d = D'(p⁺) > 0`, and `-∞` when `(c = c_* ∧ d = 0) ∨ c < c_*`. -/
public theorem semiWavefrontFrom_slope_right {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    {c_star c ξ_p : ℝ} {φ : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : D p = 0) (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (hc_iff : ∀ c' : ℝ, singularFlux p q h D g c' 0 p = 0 ↔ c_star ≤ c')
    (hφ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ) :
    let d := derivWithin D (Icc p q) p
    (c_star < c → Tendsto (deriv φ) (𝓝[<] ξ_p) (𝓝 (g p / quadRootMinus d (g p) (h p) c))) ∧
      (c = c_star → 0 < d →
        Tendsto (deriv φ) (𝓝[<] ξ_p) (𝓝 (g p / quadRootPlus d (g p) (h p) c_star))) ∧
      ((c = c_star ∧ d = 0) ∨ c < c_star → Tendsto (deriv φ) (𝓝[<] ξ_p) atBot) := by
  intro d
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  have hgp : 0 < g p := hg_pos p (left_mem_Ico.mpr hpq)
  have hg_oo : ∀ r ∈ Ioo p q, 0 < g r := fun r hr ↦ hg_pos r (Ioo_subset_Ico_self hr)
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦ mul_pos (hD_pos r hr) (hg_oo r hr)
  obtain ⟨hgt, hneg_all, hflux_eq, -, htail⟩ :=
    semiWavefrontFrom_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
  have h_active : ∃ I : Set ℝ, IsOpen I ∧ IsConnected I ∧ I ⊆ Iio ξ_p ∧ BddAbove I ∧
      sSup I = ξ_p ∧ φ '' I = Ioo p q ∧ IsClassicalTWOn p q h D g c I φ ∧
      (∀ ξ ∈ I, deriv φ ξ < 0) ∧
      ∀ r ∈ Ioo p q, (D (φ (Function.invFunOn φ I r)) * deriv φ (Function.invFunOn φ I r)) /
        D (φ (Function.invFunOn φ I r)) = singularFlux p q h D g c 0 r / D r := by
    rcases htail with ⟨hlt, him, -⟩ | ⟨ξ_q, hξq, -, hlt, him, -⟩
    · refine ⟨Iio ξ_p, isOpen_Iio, isConnected_Iio, Subset.rfl, bddAbove_Iio, csSup_Iio, him,
        (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Iio Subset.rfl hf1 hf_deriv hD1 hg hφ.1
          fun ξ hξ ↦ (hD_pos _ ⟨hgt ξ hξ, hlt ξ hξ⟩).ne').isClassicalTWOn
          isOpen_Iio hh hD1.continuousOn hg,
        fun ξ hξ ↦ hneg_all ξ hξ (hgt ξ hξ) (hlt ξ hξ), fun r hr ↦ ?_⟩
      have hrim : r ∈ φ '' Iio ξ_p := by rw [him]; exact hr
      have hmem := Function.invFunOn_mem hrim
      have heq := Function.invFunOn_eq hrim
      rw [hflux_eq _ hmem (hlt _ hmem), heq]
    · have hsub : Ioo ξ_q ξ_p ⊆ Iio ξ_p := fun _ h ↦ h.2
      refine ⟨Ioo ξ_q ξ_p, isOpen_Ioo, isConnected_Ioo hξq, hsub, bddAbove_Ioo, csSup_Ioo hξq,
        him, (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo hsub hf1 hf_deriv hD1 hg hφ.1
          fun ξ hξ ↦ (hD_pos _ ⟨hgt ξ hξ.2, hlt ξ hξ⟩).ne').isClassicalTWOn
          isOpen_Ioo hh hD1.continuousOn hg,
        fun ξ hξ ↦ hneg_all ξ hξ.2 (hgt ξ hξ.2) (hlt ξ hξ), fun r hr ↦ ?_⟩
      have hrim : r ∈ φ '' Ioo ξ_q ξ_p := by rw [him]; exact hr
      have hmem := Function.invFunOn_mem hrim
      have heq := Function.invFunOn_eq hrim
      rw [hflux_eq _ (hsub hmem) (hlt _ hmem), heq]
  obtain ⟨I, hI, hIc, -, hba, hsup, him, hcl, hneg, hinv⟩ := h_active
  have hfin : ∀ {ℓ : ℝ},
      Tendsto (fun r ↦ singularFlux p q h D g c 0 r / D r) (𝓝[>] p) (𝓝 ℓ) →
      Tendsto (deriv φ) (𝓝[<] ξ_p) (𝓝 ℓ) := fun hlim ↦
    tendsto_deriv_of_isClassicalTWOn_left_finite hI hIc hcl hD_pos him hba hsup hneg
      (hlim.congr' (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦ (hinv r hr).symm))
  have hinf : Tendsto (fun r ↦ singularFlux p q h D g c 0 r / D r) (𝓝[>] p) atBot →
      Tendsto (deriv φ) (𝓝[<] ξ_p) atBot := fun hlim ↦
    tendsto_deriv_of_isClassicalTWOn_left_infinite hI hIc hcl hD_pos him hba hsup hneg
      (hlim.congr' (eventually_of_mem (Ioo_mem_nhdsGT hpq) fun r hr ↦ (hinv r hr).symm))
  refine ⟨fun hc_gt ↦ hfin (tendsto_flux_div_diffusivity_left_pos_reaction_of_gt_threshold hpq
      hf_deriv hh hD1 hg hD_pos hg_oo hDp hgp hc_iff hc_gt),
    fun hc_eq hd_pos ↦ ?_, fun hcase ↦ hinf ?_⟩
  · subst hc_eq
    exact hfin (tendsto_flux_div_diffusivity_left_pos_reaction_of_eq_threshold_pos hpq
      hf_deriv hh hD1 hg hD_pos hg_oo hDp hgp hd_pos hc_iff)
  · rcases hcase with ⟨rfl, hd0⟩ | hc_lt
    · exact tendsto_flux_div_diffusivity_left_pos_reaction_of_eq_threshold_zero hpq
        hf_deriv hh hD1 hg hD_pos hg_oo hDp hgp hd0 hc_iff
    · have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c le_rfl
      have hzsol : IsFirstOrderFluxSol h D g c p q (singularFlux p q h D g c 0) := ⟨hzs.1, hzs.2.1⟩
      have hzp_lt : singularFlux p q h D g c 0 p < 0 :=
        lt_of_le_of_ne (hzsol.nonpos hpq (left_mem_Icc.mpr hpq.le))
          fun h0 ↦ hc_lt.not_ge ((hc_iff c).mp h0)
      exact tendsto_flux_div_diffusivity_left_pos_reaction_of_lt hpq hD1.continuousOn hD_pos
        hzs.1 hDp hzp_lt

end ThresholdAndRightSlope

/-! ### 6. Left-Tail Regularity Classification at `q` -/

section LeftTailRegularity

private lemma semiWavefrontFrom_classical_and_deriv_of_tendsto_div_zero {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} {c ξ_p : ℝ} {φ : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hgq : g q = 0) (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (hφ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ)
    (hdiv_lim : Tendsto (fun r ↦ singularFlux p q h D g c 0 r / D r) (𝓝[<] q) (𝓝 0)) :
    IsClassicalTWOn p q h D g c (Iio ξ_p) φ ∧ ContinuousOn (deriv φ) (Iio ξ_p) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  obtain ⟨hgt, hneg_all, hflux_eq, -, htail⟩ :=
    semiWavefrontFrom_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
  rcases htail with ⟨hlt, -, -⟩ | ⟨ξ_q, hξq, hconst, hlt, him, -⟩
  · have hc2 := contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Iio Subset.rfl hf1 hf_deriv hD1 hg
      hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hgt ξ hξ, hlt ξ hξ⟩).ne'
    exact ⟨hc2.isClassicalTWOn isOpen_Iio hh hD1.continuousOn hg,
      (hc2.2.1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).continuousOn_deriv_of_isOpen isOpen_Iio le_rfl⟩
  · have hsub : Ioo ξ_q ξ_p ⊆ Iio ξ_p := fun _ h ↦ h.2
    have hD_ne : ∀ ξ ∈ Ioo ξ_q ξ_p, D (φ ξ) ≠ 0 := fun ξ hξ ↦
      (hD_pos _ ⟨hgt ξ hξ.2, hlt ξ hξ⟩).ne'
    have hc2 :=
      contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo hsub hf1 hf_deriv hD1 hg hφ.1 hD_ne
    have hcl_oo := hc2.isClassicalTWOn isOpen_Ioo hh hD1.continuousOn hg
    have hcφ'_oo : ContinuousOn (deriv φ) (Ioo ξ_q ξ_p) :=
      (hc2.2.1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    have hneg_oo : ∀ ξ ∈ Ioo ξ_q ξ_p, deriv φ ξ < 0 := fun ξ hξ ↦
      hneg_all ξ hξ.2 (hgt ξ hξ.2) (hlt ξ hξ)
    have hφ_lim : Tendsto φ (𝓝[>] ξ_q) (𝓝 q) := by
      rw [← hconst ξ_q le_rfl]
      exact (hφ.1.1.1.continuousAt (isOpen_Iio.mem_nhds hξq)).tendsto.mono_left nhdsWithin_le_nhds
    have hinv_lim : Tendsto (fun r ↦ (D (Function.invFunOn φ (Ioo ξ_q ξ_p) r |> φ) *
        deriv φ (Function.invFunOn φ (Ioo ξ_q ξ_p) r)) /
        D (Function.invFunOn φ (Ioo ξ_q ξ_p) r |> φ)) (𝓝[<] q) (𝓝 0) :=
      hdiv_lim.congr' (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦ by
        have hrim : r ∈ φ '' Ioo ξ_q ξ_p := by rw [him]; exact hr
        have hmem := Function.invFunOn_mem hrim
        have heq := Function.invFunOn_eq hrim
        dsimp only
        rw [hflux_eq _ (hsub hmem) (hlt _ hmem), heq])
    have hφ'_lim : Tendsto (deriv φ) (𝓝[>] ξ_q) (𝓝 0) :=
      tendsto_deriv_of_isClassicalTWOn_right_finite isOpen_Ioo (isConnected_Ioo hξq) hcl_oo hD_pos
        him bddBelow_Ioo (csInf_Ioo hξq) hneg_oo hinv_lim
    have hinter : Iio ξ_p ∩ Ioi ξ_q = Ioo ξ_q ξ_p := by
      ext ξ; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
    obtain ⟨hcl_ext, hc'_ext⟩ := isClassicalTWOn_extendLeft_of_tendsto_zero isOpen_Iio hξq hh
      hD1.continuousOn hg hgq (hinter.symm ▸ hcl_oo) (hinter.symm ▸ hcφ'_oo)
      (hinter.symm ▸ hc2.2.2) hφ_lim hφ'_lim
    let φext : ℝ → ℝ := fun ξ ↦ if ξ ≤ ξ_q then q else φ ξ
    have heq_on : EqOn φext φ (Iio ξ_p) := fun ξ _ ↦ by
      dsimp only [φext]
      by_cases hle : ξ ≤ ξ_q
      · rw [ite_eq_left hle, hconst ξ hle]
      · rw [ite_eq_right hle]
    refine ⟨isClassicalTWOn_congr_open isOpen_Iio heq_on hcl_ext, hc'_ext.congr fun ξ hξ ↦
      (Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Iio.mem_nhds hξ) heq_on)).symm⟩

/-- **Left-tail classical regularity under non-degenerate diffusivity `0 < D q`**: every
semi-wavefront on `(-∞, ξ_p)` is a classical traveling-wave solution on all of `(-∞, ξ_p)`. -/
public theorem semiWavefrontFrom_classical_of_pos_right {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    {c ξ_p : ℝ} {φ : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDq : 0 < D q) (hgq : g q = 0)
    (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (hφ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ) :
    IsClassicalTWOn p q h D g c (Iio ξ_p) φ := by
  obtain ⟨hz, hzq⟩ := singularFlux_zero_spec hpq hf1 hf_deriv hD1 hg hD_pos hg_pos c
  exact (semiWavefrontFrom_classical_and_deriv_of_tendsto_div_zero hpq hf1 hf_deriv hD1 hg hD_pos
    hgq hg_pos hφ (tendsto_flux_div_diffusivity_right_zero_of_pos hpq hD1.continuousOn hz.1 hDq
      hzq)).1

/-- Continuous differentiability (`ContinuousOn (deriv φ) (Iio ξ_p)`) under `0 < D q`. -/
public theorem semiWavefrontFrom_continuousOn_deriv_of_pos_right {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} {c ξ_p : ℝ} {φ : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDq : 0 < D q) (hgq : g q = 0)
    (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (hφ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ) :
    ContinuousOn (deriv φ) (Iio ξ_p) := by
  obtain ⟨hz, hzq⟩ := singularFlux_zero_spec hpq hf1 hf_deriv hD1 hg hD_pos hg_pos c
  exact (semiWavefrontFrom_classical_and_deriv_of_tendsto_div_zero hpq hf1 hf_deriv hD1 hg hD_pos
    hgq hg_pos hφ (tendsto_flux_div_diffusivity_right_zero_of_pos hpq hD1.continuousOn hz.1 hDq
      hzq)).2

/-- **Left-tail classical regularity under degenerate diffusivity `D q = 0`**: if either `h q < c`
or (`c = h q` and `D'(q⁻) < 0`), then every semi-wavefront on `(-∞, ξ_p)` is a classical
traveling-wave solution on all of `(-∞, ξ_p)`. -/
public theorem semiWavefrontFrom_classical_of_zero_right {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    {c ξ_p : ℝ} {φ : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDq : D q = 0) (hgq : g q = 0)
    (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (hcond : h q < c ∨ (c = h q ∧ derivWithin D (Icc p q) q < 0))
    (hφ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ) :
    IsClassicalTWOn p q h D g c (Iio ξ_p) φ := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  obtain ⟨hz, hzq⟩ := singularFlux_zero_spec hpq hf1 hf_deriv hD1 hg hD_pos hg_pos c
  have hdiv := tendsto_flux_div_diffusivity_right_zero_of_ge hpq hh hD1 hg hD_pos
    (fun r hr ↦ (hg_pos r (Ioo_subset_Ico_self hr)).le) hDq hgq hz hzq hcond
  exact (semiWavefrontFrom_classical_and_deriv_of_tendsto_div_zero hpq hf1 hf_deriv hD1 hg hD_pos
    hgq hg_pos hφ hdiv).1

/-- Continuous differentiability (`ContinuousOn (deriv φ) (Iio ξ_p)`) under `D q = 0` and
`h q < c ∨ (c = h q ∧ D'(q⁻) < 0)`. -/
public theorem semiWavefrontFrom_continuousOn_deriv_of_zero_right {p q : ℝ} (hpq : p < q)
    {f h D g : ℝ → ℝ} {c ξ_p : ℝ} {φ : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDq : D q = 0) (hgq : g q = 0)
    (hg_pos : ∀ r ∈ Ico p q, 0 < g r)
    (hcond : h q < c ∨ (c = h q ∧ derivWithin D (Icc p q) q < 0))
    (hφ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ) :
    ContinuousOn (deriv φ) (Iio ξ_p) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  obtain ⟨hz, hzq⟩ := singularFlux_zero_spec hpq hf1 hf_deriv hD1 hg hD_pos hg_pos c
  have hdiv := tendsto_flux_div_diffusivity_right_zero_of_ge hpq hh hD1 hg hD_pos
    (fun r hr ↦ (hg_pos r (Ioo_subset_Ico_self hr)).le) hDq hgq hz hzq hcond
  exact (semiWavefrontFrom_classical_and_deriv_of_tendsto_div_zero hpq hf1 hf_deriv hD1 hg hD_pos
    hgq hg_pos hφ hdiv).2

/-- **Left-tail sharp regularity under `D q = 0` and `c < h q`**: every semi-wavefront attains
`q` at a finite left contact point `ξ_q < ξ_p`, equals `q` on `(-∞, ξ_q]`, is strictly below `q`
on `(ξ_q, ξ_p)`, is globally sharp (`ODE.IsSharpAtLiteral`) at `q`, and has right-hand slope
`(h q - c) / D'(q⁻) < 0` if `D'(q⁻) < 0` or `-∞` if `D'(q⁻) = 0`. -/
public theorem semiWavefrontFrom_sharp_of_zero_right_lt {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    {c ξ_p : ℝ} {φ : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDq : D q = 0) (hgq : g q = 0)
    (hg_pos : ∀ r ∈ Ico p q, 0 < g r) (hc_lt : c < h q)
    (hφ : IsPosSemiWavefrontFrom p q hpq.le f D g c ξ_p φ) :
    ∃ ξ_q ∈ Iio ξ_p, (∀ ξ ∈ Iic ξ_q, φ ξ = q) ∧ (∀ ξ ∈ Ioo ξ_q ξ_p, φ ξ < q) ∧
      IsSharpAtLiteral p q h D g c (Iio ξ_p) φ q ∧
      (derivWithin D (Icc p q) q < 0 →
        Tendsto (deriv φ) (𝓝[>] ξ_q) (𝓝 ((h q - c) / derivWithin D (Icc p q) q)) ∧
          (h q - c) / derivWithin D (Icc p q) q < 0) ∧
      (derivWithin D (Icc p q) q = 0 → Tendsto (deriv φ) (𝓝[>] ξ_q) atBot) := by
  have hh := continuousOn_h_of_contDiffOn hpq hf1 hf_deriv
  let z := singularFlux p q h D g c 0
  obtain ⟨hz, hzq⟩ := singularFlux_zero_spec hpq hf1 hf_deriv hD1 hg hD_pos hg_pos c
  obtain ⟨hbb, hslope_neg, hslope_zero⟩ := bddBelow_quadratureDomain_and_slope_right_of_lt hpq hh
    hD1 hg hD_pos (fun r hr ↦ (hg_pos r (Ioo_subset_Ico_self hr)).le) hDq hgq hz hzq hc_lt
  obtain ⟨hgt, hneg_all, hflux_eq, -, htail⟩ :=
    semiWavefrontFrom_flux_reduction hpq hf1 hf_deriv hD1 hg hD_pos hg_pos hφ
  rcases htail with ⟨hlt, him, -⟩ | ⟨ξ_q, hξq, hconst, hlt, him, -⟩
  · exfalso
    have hcl := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Iio Subset.rfl hf1 hf_deriv hD1 hg
      hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hgt ξ hξ, hlt ξ hξ⟩).ne').isClassicalTWOn
      isOpen_Iio hh hD1.continuousOn hg
    obtain ⟨-, hdom, -⟩ := invFunOn_eq_add_quadratureCoord hpq isOpen_Iio isConnected_Iio
      hD1.continuousOn hD_pos hcl (fun ξ hξ ↦ hneg_all ξ hξ (hgt ξ hξ) (hlt ξ hξ)) him hz
      (fun ξ hξ ↦ (hflux_eq ξ hξ (hlt ξ hξ)).symm)
    exact not_bddBelow_of_Iio_equiv hdom hbb
  · have hsub : Ioo ξ_q ξ_p ⊆ Iio ξ_p := fun _ h ↦ h.2
    have hcl_oo := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo hsub hf1 hf_deriv hD1 hg
      hφ.1 fun ξ hξ ↦ (hD_pos _ ⟨hgt ξ hξ.2, hlt ξ hξ⟩).ne').isClassicalTWOn
      isOpen_Ioo hh hD1.continuousOn hg
    have hneg_oo : ∀ ξ ∈ Ioo ξ_q ξ_p, deriv φ ξ < 0 := fun ξ hξ ↦
      hneg_all ξ hξ.2 (hgt ξ hξ.2) (hlt ξ hξ)
    have hinv_eq : ∀ r ∈ Ioo p q, (D (Function.invFunOn φ (Ioo ξ_q ξ_p) r |> φ) *
        deriv φ (Function.invFunOn φ (Ioo ξ_q ξ_p) r)) /
        D (Function.invFunOn φ (Ioo ξ_q ξ_p) r |> φ) = z r / D r := fun r hr ↦ by
      have hrim : r ∈ φ '' Ioo ξ_q ξ_p := by rw [him]; exact hr
      have hmem := Function.invFunOn_mem hrim
      have heq := Function.invFunOn_eq hrim
      rw [hflux_eq _ (hsub hmem) (hlt _ hmem), heq]
    have hlim_neg : derivWithin D (Icc p q) q < 0 →
        Tendsto (deriv φ) (𝓝[>] ξ_q) (𝓝 ((h q - c) / derivWithin D (Icc p q) q)) ∧
          (h q - c) / derivWithin D (Icc p q) q < 0 := fun hd_neg ↦
      ⟨tendsto_deriv_of_isClassicalTWOn_right_finite isOpen_Ioo (isConnected_Ioo hξq) hcl_oo hD_pos
          him bddBelow_Ioo (csInf_Ioo hξq) hneg_oo
          ((hslope_neg hd_neg).congr' (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦
            (hinv_eq r hr).symm)),
        div_neg_of_pos_of_neg (sub_pos.mpr hc_lt) hd_neg⟩
    have hlim_zero : derivWithin D (Icc p q) q = 0 →
        Tendsto (deriv φ) (𝓝[>] ξ_q) atBot := fun hd0 ↦
      tendsto_deriv_of_isClassicalTWOn_right_infinite isOpen_Ioo (isConnected_Ioo hξq) hcl_oo hD_pos
        him bddBelow_Ioo (csInf_Ioo hξq) hneg_oo
        ((hslope_zero hd0).congr' (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦
          (hinv_eq r hr).symm))
    have hφ_lim : Tendsto φ (𝓝[>] ξ_q) (𝓝 q) := by
      rw [← hconst ξ_q le_rfl]
      exact (hφ.1.1.1.continuousAt (isOpen_Iio.mem_nhds hξq)).tendsto.mono_left nhdsWithin_le_nhds
    have hdiff_oo : ∃ b, ξ_q < b ∧ ∀ ξ ∈ Ioo ξ_q b, DifferentiableAt ℝ φ ξ :=
      ⟨ξ_p, hξq, fun ξ hξ ↦ hcl_oo.2.1 ξ hξ⟩
    let φext : ℝ → ℝ := fun ξ ↦ if ξ ≤ ξ_q then q else φ ξ
    have hnd_ext : ¬ DifferentiableAt ℝ φext ξ_q := by
      rcases (derivWithin_nonpos_right_of_pos_zero hpq hD1 hD_pos hDq).lt_or_eq with
        hd_neg | hd0
      · exact not_differentiableAt_extendLeft_of_tendsto_deriv_neg hdiff_oo hφ_lim
          (hlim_neg hd_neg).1 (hlim_neg hd_neg).2
      · exact not_differentiableAt_extendLeft_of_tendsto_deriv_atBot hdiff_oo hφ_lim
          (hlim_zero hd0)
    have hinter : Iio ξ_p ∩ Ioi ξ_q = Ioo ξ_q ξ_p := by
      ext ξ; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
    have hsharp_ext := isSharpAtLiteral_extendLeft_of_not_differentiableAt isOpen_Iio hξq
      (right_mem_Icc.mpr hpq.le) hgq (hinter.symm ▸ hcl_oo) hnd_ext
    have heq_on : EqOn φext φ (Iio ξ_p) := fun ξ _ ↦ by
      dsimp only [φext]
      by_cases hle : ξ ≤ ξ_q
      · rw [ite_eq_left hle, hconst ξ hle]
      · rw [ite_eq_right hle]
    exact ⟨ξ_q, hξq, hconst, hlt, isSharpAtLiteral_congr_open isOpen_Iio heq_on hsharp_ext,
      hlim_neg, hlim_zero⟩

end LeftTailRegularity

end ODE

end
