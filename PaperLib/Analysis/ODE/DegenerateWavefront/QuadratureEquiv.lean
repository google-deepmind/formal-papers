/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.EndpointSlope
public import PaperLib.Analysis.ODE.DegenerateWavefront.Threshold

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Quadrature Equivalence, Tail Extensions, and Bounded-Wavefront Threshold

Quadrature reconstruction equivalence, horizontal shift uniqueness, constant-tail flux vanishing,
left-endpoint derivative translations, classical and sharp constant-tail extensions, uniform
finite quadrature bounds under positive boundary reaction, and the `[BCM1, Prop 4.2]` finite
zero-flux traveling-wave threshold equivalence.

## Main declarations

* **Strict monotonicity off zeros**: `ODE.not_isDegenerateTWSol_of_constant_on_Ioo`,
  `ODE.deriv_neg_of_isC2ClassicalTWOn_antitoneOn`,
  `ODE.deriv_neg_of_isKirchhoffTWSol_antitoneOn`,
  `ODE.existsUnique_mem_eq_of_antitoneOn_isKirchhoffTWSol`.
* **Quadrature reconstruction and shift uniqueness**: `ODE.invFunOn_eq_add_quadratureCoord`,
  `ODE.shift_eq_of_eqOn_flux`, `ODE.shift_eq_Ioi_of_eqOn_flux`, `ODE.eqOn_Ioi_of_eqOn_flux`,
  `ODE.shift_eq_Iio_of_eqOn_flux`, `ODE.eqOn_Iio_of_eqOn_flux`, `ODE.shift_eq_Ioo_of_eqOn_flux`.
* **Tail flux vanishing and left-endpoint derivative translations**:
  `ODE.flux_left_eq_zero_of_not_bddAbove`, `ODE.flux_right_eq_zero_of_not_bddBelow`,
  `ODE.flux_eq_zero_of_constant_tail_right`, `ODE.flux_eq_zero_of_constant_tail_left`,
  `ODE.tendsto_deriv_of_isClassicalTWOn_left_finite`,
  `ODE.tendsto_deriv_of_isClassicalTWOn_left_infinite`.
* **Classical and sharp constant-tail extensions**:
  `ODE.isClassicalTWOn_extendRight_of_tendsto_zero`,
  `ODE.isClassicalTWOn_extendLeft_of_tendsto_zero`,
  `ODE.not_differentiableAt_extendRight_of_tendsto_deriv_neg`,
  `ODE.not_differentiableAt_extendRight_of_tendsto_deriv_atBot`,
  `ODE.not_differentiableAt_extendLeft_of_tendsto_deriv_neg`,
  `ODE.not_differentiableAt_extendLeft_of_tendsto_deriv_atBot`,
  `ODE.isSharpAtLiteral_extendRight_of_not_differentiableAt`,
  `ODE.isSharpAtLiteral_extendLeft_of_not_differentiableAt`.
* **Barriers, finite quadrature bounds, and `[BCM1, Prop 4.2]`**:
  `ODE.barrier_lt`, `ODE.barrier_gt`, `ODE.tendsto_atTop_of_deriv_ge_inv`,
  `ODE.tendsto_atBot_of_deriv_le_inv`, `ODE.bddAbove_quadratureDomain_of_pos_reaction`,
  `ODE.bddBelow_quadratureDomain_of_pos_reaction`, `ODE.exists_unique_boundedTW_zero_flux_iff`.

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

/-! ### 1. Strict Monotonicity off Zeros -/

section StrictMonotonicity

/-- A distributional traveling-wave solution cannot be constant at a non-equilibrium value
`v` (`g v ≠ 0`) on any nonempty open subinterval `(a, b) ⊆ I`. -/
theorem not_isDegenerateTWSol_of_constant_on_Ioo {a₀ b₀ : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {a b v : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ I)
    (hconst : ∀ ξ ∈ Ioo a b, φ ξ = v) (hgv : g v ≠ 0) :
    ¬ IsDegenerateTWSol a₀ b₀ f D g c I φ := by
  intro hsol; rw [isDegenerateTWSol_iff] at hsol
  let ψ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 6, (b - a) / 3, by linarith, by linarith⟩
  have htsupp : tsupport (ψ : ℝ → ℝ) ⊆ Ioo a b := by
    rw [ψ.tsupport_eq]; intro ξ hξ; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hξ
    change -((b - a) / 3) ≤ ξ - (a + b) / 2 ∧ ξ - (a + b) / 2 ≤ (b - a) / 3 at hξ
    exact ⟨by linarith, by linarith⟩
  have hweak := hsol.2.2.2.2 ψ (ψ.contDiff (n := (⊤ : ℕ∞))) ψ.hasCompactSupport (htsupp.trans hsub)
  have hint_eq : (fun ξ : ℝ ↦ ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ -
      g (φ ξ) * ψ ξ)) = fun ξ : ℝ ↦ (-f v + c * v) * deriv ψ ξ - g v * ψ ξ := by
    funext ξ; by_cases hξ : ξ ∈ Ioo a b
    · have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ v := eventually_of_mem (Ioo_mem_nhds hξ.1 hξ.2) hconst
      rw [hconst ξ hξ, hev.deriv_eq, deriv_const']; ring
    · have hnot : ξ ∉ tsupport (ψ : ℝ → ℝ) := fun h ↦ hξ (htsupp h)
      rw [image_eq_zero_of_notMem_tsupport hnot,
        (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]; simp
  have hcψ : Continuous (deriv ψ) := (ψ.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hint_deriv : ∫ ξ : ℝ, deriv ψ ξ = 0 := by
    have hsplit : (∫ ξ : ℝ, deriv ψ ξ) = ∫ ξ in a..b, deriv ψ ξ := by
      rw [intervalIntegral.integral_of_le hab.le]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).symm
      rw [(notMem_tsupport_iff_eventuallyEq.mp
        fun h ↦ hξ (Ioo_subset_Ioc_self (htsupp h))).deriv_eq]; simp
    rw [hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ _ ↦ ((ψ.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero ξ).hasDerivAt)
      (hcψ.intervalIntegrable a b),
      image_eq_zero_of_notMem_tsupport fun h ↦ (htsupp h).1.ne rfl,
      image_eq_zero_of_notMem_tsupport fun h ↦ (htsupp h).2.ne rfl, sub_self]
  rw [hint_eq, integral_sub ((hcψ.const_mul (-f v + c * v)).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.deriv.mul_left) ((ψ.continuous.const_mul (g v)
      ).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left),
    integral_const_mul, integral_const_mul, hint_deriv, mul_zero, zero_sub, neg_eq_zero,
    mul_eq_zero] at hweak
  exact hweak.elim hgv ψ.integral_pos.ne'

/-- An antitone `C²` classical traveling-wave solution on an open set `I` has strictly negative
derivative everywhere on `I` off the equilibrium set `{g = 0}`. -/
theorem deriv_neg_of_isC2ClassicalTWOn_antitoneOn {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hD : ContinuousOn D (Icc a₀ b₀))
    (hφ : IsC2ClassicalTWOn a₀ b₀ h D g c I φ) (hanti : AntitoneOn φ I)
    (hg_ne : ∀ ξ ∈ I, g (φ ξ) ≠ 0) : ∀ ξ ∈ I, deriv φ ξ < 0 := by
  have hc2 : ContDiffOn ℝ 2 φ I := hφ.2.1
  have hnonpos : ∀ ξ ∈ I, deriv φ ξ ≤ 0 := fun ξ hξ ↦ by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp ((hc2.differentiableOn (by decide) ξ
      hξ).differentiableAt (hI.mem_nhds hξ)).hasDerivAt).mono_left
      (nhdsWithin_mono ξ (s := Ioi ξ) (t := {ξ}ᶜ) fun _ ht ↦ ne_of_gt ht)
    refine le_of_tendsto hslope ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ hξ
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right ξ hδ)] with τ hτ
    have hτI : τ ∈ I := hball (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hτ.1], hτ.2⟩)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hξ hτI hτ.1.le))
      (sub_nonneg.mpr hτ.1.le)
  intro ξ₀ hξ₀; refine lt_of_le_of_ne (hnonpos ξ₀ hξ₀) fun hzero ↦ ?_
  have hmax : IsLocalMax (deriv φ) ξ₀ :=
    eventually_of_mem (hI.mem_nhds hξ₀) fun τ hτ ↦ (hnonpos τ hτ).trans_eq hzero.symm
  have hφ'_d := (((contDiffOn_succ_iff_deriv_of_isOpen hI).mp
    (hc2 : ContDiffOn ℝ (1 + 1) φ I)).2.2.differentiableOn one_ne_zero ξ₀ hξ₀).differentiableAt
    (hI.mem_nhds hξ₀)
  have hD_lim : Tendsto (fun τ ↦ D (φ τ)) (𝓝[≠] ξ₀) (𝓝 (D (φ ξ₀))) :=
    ((hD (φ ξ₀) (hφ.1 ξ₀ hξ₀)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ (hc2.continuousOn.continuousAt (hI.mem_nhds hξ₀)).tendsto
      (eventually_of_mem (hI.mem_nhds hξ₀) fun τ hτ ↦ hφ.1 τ hτ))).mono_left nhdsWithin_le_nhds
  have hZ_slope : Tendsto (slope (fun τ ↦ D (φ τ) * deriv φ τ) ξ₀) (𝓝[≠] ξ₀) (𝓝 0) := by
    have hmul := hD_lim.mul (hasDerivAt_iff_tendsto_slope.mp
      (hmax.hasDerivAt_eq_zero hφ'_d.hasDerivAt ▸ hφ'_d.hasDerivAt))
    rw [mul_zero] at hmul
    refine hmul.congr' (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ ≠ ξ₀) ↦ ?_)
    simp only [slope_def_field, hzero, mul_zero, sub_zero]; ring
  have hZ_d : HasDerivAt (fun τ ↦ D (φ τ) * deriv φ τ) (-g (φ ξ₀)) ξ₀ := by
    simpa only [hzero, mul_zero, zero_add] using hφ.2.2 ξ₀ hξ₀
  exact hg_ne ξ₀ hξ₀ (by
    linarith [tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope.mp hZ_d) hZ_slope])

/-- An antitone Kirchhoff traveling-wave solution on an open set `I` has strictly negative
derivative everywhere on `I` wherever `D(φ) ≠ 0` and `g(φ) ≠ 0`. -/
theorem deriv_neg_of_isKirchhoffTWSol_antitoneOn {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    {f h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I)
    (hf1 : ContDiffOn ℝ 1 f (Icc a₀ b₀))
    (hf_deriv : ∀ ρ ∈ Icc a₀ b₀, HasDerivWithinAt f (h ρ) (Icc a₀ b₀) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    (hφ : IsKirchhoffTWSol a₀ b₀ hab.le f D g c I φ) (hanti : AntitoneOn φ I)
    (hD_ne : ∀ ξ ∈ I, D (φ ξ) ≠ 0) (hg_ne : ∀ ξ ∈ I, g (φ ξ) ≠ 0) :
    ∀ ξ ∈ I, deriv φ ξ < 0 :=
  deriv_neg_of_isC2ClassicalTWOn_antitoneOn hI hD1.continuousOn
    (contDiffOn_two_of_isKirchhoffTWSol hab hI Subset.rfl hf1 hf_deriv hD1 hg hφ hD_ne)
    hanti hg_ne

/-- An antitone Kirchhoff traveling-wave solution on a connected set `I` attains any
non-equilibrium value `ℓ` (`g ℓ ≠ 0`) at most once in `I`. -/
theorem existsUnique_mem_eq_of_antitoneOn_isKirchhoffTWSol {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀}
    {f D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {ξ₀ ℓ : ℝ}
    (hIc : IsConnected I) (hφ : IsKirchhoffTWSol a₀ b₀ hab f D g c I φ)
    (hanti : AntitoneOn φ I) (hξ₀ : ξ₀ ∈ I) (hval : φ ξ₀ = ℓ) (hgℓ : g ℓ ≠ 0) :
    ∃! ξ, ξ ∈ I ∧ φ ξ = ℓ := by
  refine ⟨ξ₀, ⟨hξ₀, hval⟩, fun ξ ⟨hξ, hφξ⟩ ↦ ?_⟩
  rcases lt_trichotomy ξ ξ₀ with hlt | rfl | hgt
  · exfalso; refine not_isDegenerateTWSol_of_constant_on_Ioo hlt
      (Ioo_subset_Icc_self.trans (hIc.Icc_subset hξ hξ₀)) (fun τ hτ ↦ ?_) hgℓ hφ.1
    have hτI := hIc.Icc_subset hξ hξ₀ (Ioo_subset_Icc_self hτ)
    exact le_antisymm (hφξ ▸ hanti hξ hτI hτ.1.le) (hval ▸ hanti hτI hξ₀ hτ.2.le)
  · rfl
  · exfalso; refine not_isDegenerateTWSol_of_constant_on_Ioo hgt
      (Ioo_subset_Icc_self.trans (hIc.Icc_subset hξ₀ hξ)) (fun τ hτ ↦ ?_) hgℓ hφ.1
    have hτI := hIc.Icc_subset hξ₀ hξ (Ioo_subset_Icc_self hτ)
    exact le_antisymm (hval ▸ hanti hξ₀ hτI hτ.1.le) (hφξ ▸ hanti hτI hξ hτ.2.le)

end StrictMonotonicity

/-! ### 2. Quadrature Reconstruction and Shift Uniqueness -/

section QuadratureShift

/-- **Quadrature reconstruction equivalence**: any strictly decreasing classical traveling-wave
profile `φ` on an open connected domain `I` with image `(p, q)` and flux `z` satisfying
`z(φ ξ) = D(φ ξ) φ'(ξ)` equals a horizontal translate of `ODE.profileOfFlux D z p q` anchored
at `ξ_m := Function.invFunOn φ I ((p + q) / 2)`. -/
theorem invFunOn_eq_add_quadratureCoord {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ z : ℝ → ℝ} (hpq : p < q) (hI : IsOpen I) (hIc : IsConnected I)
    (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) (hneg : ∀ ξ ∈ I, deriv φ ξ < 0)
    (him : φ '' I = Ioo p q) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz_eq : ∀ ξ ∈ I, z (φ ξ) = D (φ ξ) * deriv φ ξ) :
    let ξ_m := Function.invFunOn φ I ((p + q) / 2)
    (∀ r ∈ Ioo p q, Function.invFunOn φ I r = ξ_m + quadratureCoord D z p q r) ∧
      (∀ ξ, ξ ∈ I ↔ ξ - ξ_m ∈ quadratureDomain D z p q) ∧
      (∀ ξ ∈ I, φ ξ = profileOfFlux D z p q (ξ - ξ_m)) := by
  intro ξ_m; have hanti := strictAntiOn_of_isConnected_deriv_neg hIc hφ.2.1 hneg
  have hmem_im : ∀ {r : ℝ}, r ∈ Ioo p q → r ∈ φ '' I := fun hr ↦ by rw [him]; exact hr
  have hd_inv : ∀ r ∈ Ioo p q, HasDerivAt (Function.invFunOn φ I) (D r / z r) r := fun r hr ↦ by
    have hd := hasDerivAt_invFunOn_of_deriv_neg hI isOpen_Ioo hφ.2.1 hneg hanti him hr
    have hmem := Function.invFunOn_mem (hmem_im hr)
    have hzr : z r = D r * deriv φ (Function.invFunOn φ I r) := by
      simpa only [Function.invFunOn_eq (hmem_im hr)] using hz_eq _ hmem
    refine hd.congr_deriv ?_
    have hD_ne : D r ≠ 0 := (hD_pos r hr).ne'; have hd_ne := (hneg _ hmem).ne
    rw [hzr]; field_simp
  let F : ℝ → ℝ := fun r ↦ Function.invFunOn φ I r - (ξ_m + quadratureCoord D z p q r)
  have hFd : ∀ s ∈ Ioo p q, HasDerivAt F 0 s := fun s hs ↦
    ((hd_inv s hs).sub ((hasDerivAt_quadratureCoord hpq hD hz hs).const_add ξ_m)).congr_deriv
      (sub_self _)
  have hF_const : ∀ r ∈ Ioo p q, F r = F ((p + q) / 2) := fun r hr ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (isConnected_Ioo hpq).isPreconnected
      (fun s hs ↦ (hFd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hFd s hs).deriv) hr ⟨by linarith, by linarith⟩
  have hinv_eq : ∀ r ∈ Ioo p q, Function.invFunOn φ I r = ξ_m + quadratureCoord D z p q r :=
    fun r hr ↦ sub_eq_zero.mp ((hF_const r hr).trans
      (by dsimp only [F, ξ_m]; rw [quadratureCoord_mid]; ring))
  have hdom : ∀ ξ, ξ ∈ I ↔ ξ - ξ_m ∈ quadratureDomain D z p q := fun ξ ↦ by
    rw [quadratureDomain_def]; constructor
    · intro hξ; have hφξ : φ ξ ∈ Ioo p q := by rw [← him]; exact ⟨ξ, hξ, rfl⟩
      have h1 := hinv_eq (φ ξ) hφξ; rw [hanti.injOn.leftInvOn_invFunOn hξ] at h1
      exact ⟨φ ξ, hφξ, by linarith⟩
    · rintro ⟨r, hr, hr_eq⟩; have hmem := Function.invFunOn_mem (hmem_im hr)
      rwa [hinv_eq r hr, hr_eq, add_sub_cancel] at hmem
  refine ⟨hinv_eq, hdom, fun ξ hξ ↦ ?_⟩
  have hφξ : φ ξ ∈ Ioo p q := by rw [← him]; exact ⟨ξ, hξ, rfl⟩
  have h1 := hinv_eq (φ ξ) hφξ; rw [hanti.injOn.leftInvOn_invFunOn hξ] at h1
  rw [show ξ - ξ_m = quadratureCoord D z p q (φ ξ) by linarith,
    profileOfFlux_quadratureCoord hpq hD hD_pos hz hφξ]

/-- **Horizontal shift equivalence from equal flux function**: two strictly decreasing classical
profiles on open connected domains `I₁, I₂` with image `(p, q)` and the same first-order flux `z`
differ by a constant horizontal shift `τ`. -/
theorem shift_eq_of_eqOn_flux {a₁ b₁ a₂ b₂ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I₁ I₂ : Set ℝ} {φ₁ φ₂ z : ℝ → ℝ} (hpq : p < q) (hI₁ : IsOpen I₁) (hIc₁ : IsConnected I₁)
    (hI₂ : IsOpen I₂) (hIc₂ : IsConnected I₂) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hφ₁ : IsClassicalTWOn a₁ b₁ h D g c I₁ φ₁)
    (hneg₁ : ∀ ξ ∈ I₁, deriv φ₁ ξ < 0) (him₁ : φ₁ '' I₁ = Ioo p q)
    (hφ₂ : IsClassicalTWOn a₂ b₂ h D g c I₂ φ₂) (hneg₂ : ∀ ξ ∈ I₂, deriv φ₂ ξ < 0)
    (him₂ : φ₂ '' I₂ = Ioo p q) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz₁ : ∀ ξ ∈ I₁, z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hz₂ : ∀ ξ ∈ I₂, z (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ) :
    ∃ τ : ℝ, (∀ ξ, ξ ∈ I₁ ↔ ξ + τ ∈ I₂) ∧ ∀ ξ ∈ I₁, φ₁ ξ = φ₂ (ξ + τ) := by
  obtain ⟨-, hdom₁, hprof₁⟩ := invFunOn_eq_add_quadratureCoord hpq hI₁ hIc₁ hD hD_pos hφ₁ hneg₁ him₁
    hz hz₁
  obtain ⟨-, hdom₂, hprof₂⟩ := invFunOn_eq_add_quadratureCoord hpq hI₂ hIc₂ hD hD_pos hφ₂ hneg₂ him₂
    hz hz₂
  let ξ₁ := Function.invFunOn φ₁ I₁ ((p + q) / 2); let ξ₂ := Function.invFunOn φ₂ I₂ ((p + q) / 2)
  refine ⟨ξ₂ - ξ₁, fun ξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [hdom₁ ξ, hdom₂ (ξ + (ξ₂ - ξ₁)), show ξ + (ξ₂ - ξ₁) - ξ₂ = ξ - ξ₁ by ring]
  · rw [hprof₁ ξ hξ, hprof₂ _ ((hdom₂ _).mpr
      (by rw [show ξ + (ξ₂ - ξ₁) - ξ₂ = ξ - ξ₁ by ring]; exact (hdom₁ ξ).mp hξ)),
      show ξ + (ξ₂ - ξ₁) - ξ₂ = ξ - ξ₁ by ring]

/-- Shift uniqueness on right half-lines `(ξ₁, +∞)` and `(ξ₂, +∞)` with equal flux `z`. -/
theorem shift_eq_Ioi_of_eqOn_flux {a₁ b₁ a₂ b₂ p q ξ₁ ξ₂ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {φ₁ φ₂ z : ℝ → ℝ} (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hφ₁ : IsClassicalTWOn a₁ b₁ h D g c (Ioi ξ₁) φ₁)
    (hneg₁ : ∀ ξ ∈ Ioi ξ₁, deriv φ₁ ξ < 0) (him₁ : φ₁ '' Ioi ξ₁ = Ioo p q)
    (hφ₂ : IsClassicalTWOn a₂ b₂ h D g c (Ioi ξ₂) φ₂)
    (hneg₂ : ∀ ξ ∈ Ioi ξ₂, deriv φ₂ ξ < 0) (him₂ : φ₂ '' Ioi ξ₂ = Ioo p q)
    (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz₁ : ∀ ξ ∈ Ioi ξ₁, z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hz₂ : ∀ ξ ∈ Ioi ξ₂, z (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ) :
    ∀ ξ ∈ Ioi ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)) := by
  obtain ⟨τ, hdom, heq⟩ := shift_eq_of_eqOn_flux hpq isOpen_Ioi isConnected_Ioi isOpen_Ioi
    isConnected_Ioi hD hD_pos hφ₁ hneg₁ him₁ hφ₂ hneg₂ him₂ hz hz₁ hz₂
  have hcs := congrArg sInf (show Ioi ξ₁ = Ioi (ξ₂ - τ) from
    Set.ext fun ξ ↦ by simpa only [mem_Ioi, sub_lt_iff_lt_add] using hdom ξ)
  rw [csInf_Ioi, csInf_Ioi] at hcs
  exact (show τ = ξ₂ - ξ₁ by linarith) ▸ heq

/-- Aligned uniqueness on a common right half-line `(ξ₀, +∞)` with equal flux `z`. -/
theorem eqOn_Ioi_of_eqOn_flux {a₁ b₁ a₂ b₂ p q ξ₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {φ₁ φ₂ z : ℝ → ℝ} (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hφ₁ : IsClassicalTWOn a₁ b₁ h D g c (Ioi ξ₀) φ₁)
    (hneg₁ : ∀ ξ ∈ Ioi ξ₀, deriv φ₁ ξ < 0) (him₁ : φ₁ '' Ioi ξ₀ = Ioo p q)
    (hφ₂ : IsClassicalTWOn a₂ b₂ h D g c (Ioi ξ₀) φ₂)
    (hneg₂ : ∀ ξ ∈ Ioi ξ₀, deriv φ₂ ξ < 0) (him₂ : φ₂ '' Ioi ξ₀ = Ioo p q)
    (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz₁ : ∀ ξ ∈ Ioi ξ₀, z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hz₂ : ∀ ξ ∈ Ioi ξ₀, z (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ) :
    EqOn φ₁ φ₂ (Ioi ξ₀) := fun ξ hξ ↦ by
  simpa only [sub_self, add_zero] using shift_eq_Ioi_of_eqOn_flux hpq hD hD_pos hφ₁ hneg₁ him₁
    hφ₂ hneg₂ him₂ hz hz₁ hz₂ ξ hξ

/-- Shift uniqueness on left half-lines `(-∞, ξ₁)` and `(-∞, ξ₂)` with equal flux `z`. -/
theorem shift_eq_Iio_of_eqOn_flux {a₁ b₁ a₂ b₂ p q ξ₁ ξ₂ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {φ₁ φ₂ z : ℝ → ℝ} (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hφ₁ : IsClassicalTWOn a₁ b₁ h D g c (Iio ξ₁) φ₁)
    (hneg₁ : ∀ ξ ∈ Iio ξ₁, deriv φ₁ ξ < 0) (him₁ : φ₁ '' Iio ξ₁ = Ioo p q)
    (hφ₂ : IsClassicalTWOn a₂ b₂ h D g c (Iio ξ₂) φ₂)
    (hneg₂ : ∀ ξ ∈ Iio ξ₂, deriv φ₂ ξ < 0) (him₂ : φ₂ '' Iio ξ₂ = Ioo p q)
    (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz₁ : ∀ ξ ∈ Iio ξ₁, z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hz₂ : ∀ ξ ∈ Iio ξ₂, z (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ) :
    ∀ ξ ∈ Iio ξ₁, φ₁ ξ = φ₂ (ξ + (ξ₂ - ξ₁)) := by
  obtain ⟨τ, hdom, heq⟩ := shift_eq_of_eqOn_flux hpq isOpen_Iio isConnected_Iio isOpen_Iio
    isConnected_Iio hD hD_pos hφ₁ hneg₁ him₁ hφ₂ hneg₂ him₂ hz hz₁ hz₂
  have hcs := congrArg sSup (show Iio ξ₁ = Iio (ξ₂ - τ) from
    Set.ext fun ξ ↦ by simpa only [mem_Iio, lt_sub_iff_add_lt] using hdom ξ)
  rw [csSup_Iio, csSup_Iio] at hcs
  exact (show τ = ξ₂ - ξ₁ by linarith) ▸ heq

/-- Aligned uniqueness on a common left half-line `(-∞, ξ₀)` with equal flux `z`. -/
theorem eqOn_Iio_of_eqOn_flux {a₁ b₁ a₂ b₂ p q ξ₀ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {φ₁ φ₂ z : ℝ → ℝ} (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hφ₁ : IsClassicalTWOn a₁ b₁ h D g c (Iio ξ₀) φ₁)
    (hneg₁ : ∀ ξ ∈ Iio ξ₀, deriv φ₁ ξ < 0) (him₁ : φ₁ '' Iio ξ₀ = Ioo p q)
    (hφ₂ : IsClassicalTWOn a₂ b₂ h D g c (Iio ξ₀) φ₂)
    (hneg₂ : ∀ ξ ∈ Iio ξ₀, deriv φ₂ ξ < 0) (him₂ : φ₂ '' Iio ξ₀ = Ioo p q)
    (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz₁ : ∀ ξ ∈ Iio ξ₀, z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hz₂ : ∀ ξ ∈ Iio ξ₀, z (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ) :
    EqOn φ₁ φ₂ (Iio ξ₀) := fun ξ hξ ↦ by
  simpa only [sub_self, add_zero] using shift_eq_Iio_of_eqOn_flux hpq hD hD_pos hφ₁ hneg₁ him₁
    hφ₂ hneg₂ him₂ hz hz₁ hz₂ ξ hξ

/-- Shift uniqueness and equal interval length on bounded open intervals `(a₁, b₁)` and
`(a₂, b₂)` with equal flux `z`. -/
theorem shift_eq_Ioo_of_eqOn_flux {u₁ v₁ u₂ v₂ p q a₁ b₁ a₂ b₂ : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {φ₁ φ₂ z : ℝ → ℝ} (hpq : p < q) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hD : ContinuousOn D (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hφ₁ : IsClassicalTWOn u₁ v₁ h D g c (Ioo a₁ b₁) φ₁)
    (hneg₁ : ∀ ξ ∈ Ioo a₁ b₁, deriv φ₁ ξ < 0) (him₁ : φ₁ '' Ioo a₁ b₁ = Ioo p q)
    (hφ₂ : IsClassicalTWOn u₂ v₂ h D g c (Ioo a₂ b₂) φ₂)
    (hneg₂ : ∀ ξ ∈ Ioo a₂ b₂, deriv φ₂ ξ < 0) (him₂ : φ₂ '' Ioo a₂ b₂ = Ioo p q)
    (hz : IsFirstOrderFluxSol h D g c p q z)
    (hz₁ : ∀ ξ ∈ Ioo a₁ b₁, z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hz₂ : ∀ ξ ∈ Ioo a₂ b₂, z (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ) :
    b₁ - a₁ = b₂ - a₂ ∧ ∀ ξ ∈ Ioo a₁ b₁, φ₁ ξ = φ₂ (ξ + (a₂ - a₁)) := by
  obtain ⟨τ, hdom, heq⟩ := shift_eq_of_eqOn_flux hpq isOpen_Ioo (isConnected_Ioo hab₁) isOpen_Ioo
    (isConnected_Ioo hab₂) hD hD_pos hφ₁ hneg₁ him₁ hφ₂ hneg₂ him₂ hz hz₁ hz₂
  have hset : Ioo a₁ b₁ = Ioo (a₂ - τ) (b₂ - τ) := by
    ext ξ; simp only [mem_Ioo]; constructor <;> intro hξ
    · have h := mem_Ioo.mp ((hdom ξ).mp hξ); exact ⟨by linarith, by linarith⟩
    · exact (hdom ξ).mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hinf := congrArg sInf hset; have hsup := congrArg sSup hset
  rw [csInf_Ioo hab₁, csInf_Ioo (by linarith : a₂ - τ < b₂ - τ)] at hinf
  rw [csSup_Ioo hab₁, csSup_Ioo (by linarith : a₂ - τ < b₂ - τ)] at hsup
  have hτ : τ = a₂ - a₁ := by linarith
  exact ⟨by linarith, hτ ▸ heq⟩

end QuadratureShift

/-! ### 3. Tail Endpoint Flux Vanishing and Left-Endpoint Derivative Translations -/

section TailFluxVanishing

/-- If the quadrature domain is unbounded above (`sup T = +∞`), then `z p = 0`. -/
theorem flux_left_eq_zero_of_not_bddAbove {h D g : ℝ → ℝ} {c p q : ℝ} {z : ℝ → ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_nn : ∀ r ∈ Ioo p q, 0 ≤ D r)
    (hz : IsFirstOrderFluxSol h D g c p q z)
    (hnba : ¬ BddAbove (quadratureDomain D z p q)) : z p = 0 := by
  refine le_antisymm (hz.nonpos hpq (left_mem_Icc.mpr hpq.le)) ?_; by_contra! hlt
  let m := (p + q) / 2; have hpm : p < m := by dsimp [m]; linarith
  have hmq : m < q := by dsimp [m]; linarith
  have hsub : Icc p m ⊆ Icc p q := Icc_subset_Icc_right hmq.le
  have hc : ContinuousOn (fun s ↦ D s / z s) (Icc p m) :=
    (hD.mono hsub).div (hz.continuousOn.mono hsub) fun s hs ↦
      (hs.1.eq_or_lt.elim (fun heq ↦ heq ▸ hlt) fun hps ↦ hz.neg ⟨hps, hs.2.trans_lt hmq⟩).ne
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine hnba ⟨max 0 M * (m - p), ?_⟩; rintro _ ⟨r, hr, rfl⟩
  rcases le_or_gt m r with hmr | hrm
  · have hle : quadratureCoord D z p q r ≤ 0 := by
      rw [quadratureCoord_def, intervalIntegral.integral_of_le hmr]
      exact integral_nonpos_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        div_nonpos_of_nonneg_of_nonpos (hD_nn s ⟨hpm.trans hs.1, hs.2.trans_lt hr.2⟩)
          (hz.neg ⟨hpm.trans hs.1, hs.2.trans_lt hr.2⟩).le)
    exact hle.trans (mul_nonneg (le_max_left 0 M) (sub_nonneg.mpr hpm.le))
  · rw [quadratureCoord_def, intervalIntegral.integral_symm r ((p + q) / 2),
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hrm.le]
    have h1 : ∫ s in Ioc r m, -(D s / z s) ≤ ∫ _ in Ioc r m, max 0 M :=
      setIntegral_mono_on
        ((hc.mono (Icc_subset_Icc_left hr.1.le)).intervalIntegrable_of_Icc hrm.le).1.neg
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦
        (neg_le_abs _).trans ((Real.norm_eq_abs _ ▸ hM s ⟨hr.1.le.trans hs.1.le, hs.2⟩).trans
          (le_max_right 0 M))
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hrm.le, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (le_max_left 0 M))

/-- If the quadrature domain is unbounded below (`inf T = -∞`), then `z q = 0`. -/
theorem flux_right_eq_zero_of_not_bddBelow {h D g : ℝ → ℝ} {c p q : ℝ} {z : ℝ → ℝ}
    (hpq : p < q) (hD : ContinuousOn D (Icc p q)) (hD_nn : ∀ r ∈ Ioo p q, 0 ≤ D r)
    (hz : IsFirstOrderFluxSol h D g c p q z)
    (hnbb : ¬ BddBelow (quadratureDomain D z p q)) : z q = 0 := by
  refine le_antisymm (hz.nonpos hpq (right_mem_Icc.mpr hpq.le)) ?_; by_contra! hlt
  let m := (p + q) / 2; have hpm : p < m := by dsimp [m]; linarith
  have hmq : m < q := by dsimp [m]; linarith
  have hsub : Icc m q ⊆ Icc p q := Icc_subset_Icc_left hpm.le
  have hc : ContinuousOn (fun s ↦ D s / z s) (Icc m q) :=
    (hD.mono hsub).div (hz.continuousOn.mono hsub) fun s hs ↦
      (hs.2.eq_or_lt.elim (fun heq ↦ heq ▸ hlt) fun hsq ↦ hz.neg ⟨hpm.trans_le hs.1, hsq⟩).ne
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine hnbb ⟨-(max 0 M * (q - m)), ?_⟩; rintro _ ⟨r, hr, rfl⟩
  rcases le_or_gt r m with hrm | hmr
  · have hge : 0 ≤ quadratureCoord D z p q r := by
      rw [quadratureCoord_def, intervalIntegral.integral_symm r ((p + q) / 2),
        ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hrm]
      exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos
          (hD_nn s ⟨hr.1.trans hs.1, hs.2.trans_lt hmq⟩)
          (hz.neg ⟨hr.1.trans hs.1, hs.2.trans_lt hmq⟩).le))
    linarith [mul_nonneg (le_max_left 0 M) (sub_nonneg.mpr hmq.le)]
  · rw [quadratureCoord_def, intervalIntegral.integral_of_le hmr.le]
    have h1 : ∫ s in Ioc m r, -(D s / z s) ≤ ∫ _ in Ioc m r, max 0 M :=
      setIntegral_mono_on
        ((hc.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hmr.le).1.neg
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦
        (neg_le_abs _).trans ((Real.norm_eq_abs _ ▸ hM s ⟨hs.1.le, hs.2.trans hr.2.le⟩).trans
          (le_max_right 0 M))
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hmr.le, integral_neg,
      mul_comm] at h1
    linarith [mul_le_mul_of_nonneg_left (by linarith [hr.2] : r - m ≤ q - m) (le_max_left 0 M)]

private lemma tendsto_flux_zero_of_constant_right {I : Set ℝ} {φ D : ℝ → ℝ} {ξ₀ v : ℝ}
    (hI : IsOpen I) (hξ : ξ₀ ∈ I) (htail : ∀ ξ ∈ I, ξ₀ ≤ ξ → φ ξ = v) :
    Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ₀) (𝓝 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ₀ hξ
  refine tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right ξ₀ hδ))
    fun τ hτ ↦ ?_)
  have hev : φ =ᶠ[𝓝 τ] fun _ ↦ v := eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun s hs ↦
    htail s (hball (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1], hs.2⟩)) hs.1.le
  dsimp only; rw [hev.deriv_eq, deriv_const', mul_zero]

private lemma tendsto_flux_zero_of_constant_left {I : Set ℝ} {φ D : ℝ → ℝ} {ξ₀ v : ℝ}
    (hI : IsOpen I) (hξ : ξ₀ ∈ I) (htail : ∀ ξ ∈ I, ξ ≤ ξ₀ → φ ξ = v) :
    Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ₀) (𝓝 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ₀ hξ
  refine tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self ξ₀ hδ))
    fun τ hτ ↦ ?_)
  have hev : φ =ᶠ[𝓝 τ] fun _ ↦ v := eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun s hs ↦
    htail s (hball (by rw [Real.ball_eq_Ioo]; exact ⟨hs.1, by linarith [hs.2]⟩)) hs.2.le
  dsimp only; rw [hev.deriv_eq, deriv_const', mul_zero]

/-- If a Kirchhoff traveling-wave solution on an open connected domain `I` has a constant right
tail `φ = p` on `I ∩ Ici ξ_p` (`ξ_p ∈ I`) and left-hand flux limit `ℓ` at `ξ_p⁻`, then
`ℓ = 0`. -/
theorem flux_eq_zero_of_constant_tail_right {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀} {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ξ_p p ℓ : ℝ} (hI : IsOpen I) (hIc : IsConnected I) (hξp : ξ_p ∈ I)
    (hfc : ContinuousOn f (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    (hφ : IsKirchhoffTWSol a₀ b₀ hab f D g c I φ) (htail : ∀ ξ ∈ I, ξ_p ≤ ξ → φ ξ = p)
    (hlim : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_p) (𝓝 ℓ)) : ℓ = 0 :=
  (isDegenerateTWSol_glue_iff hI hIc hξp hfc hg hφ.1.1 (hφ.1.mono inter_subset_left)
    (hφ.1.mono inter_subset_left) hlim (tendsto_flux_zero_of_constant_right hI hξp htail)).mp hφ.1

/-- If a Kirchhoff traveling-wave solution on an open connected domain `I` has a constant left
tail `φ = q` on `I ∩ Iic ξ_q` (`ξ_q ∈ I`) and right-hand flux limit `ℓ` at `ξ_q⁺`, then
`ℓ = 0`. -/
theorem flux_eq_zero_of_constant_tail_left {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀} {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ξ_q q ℓ : ℝ} (hI : IsOpen I) (hIc : IsConnected I) (hξq : ξ_q ∈ I)
    (hfc : ContinuousOn f (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    (hφ : IsKirchhoffTWSol a₀ b₀ hab f D g c I φ) (htail : ∀ ξ ∈ I, ξ ≤ ξ_q → φ ξ = q)
    (hlim : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_q) (𝓝 ℓ)) : ℓ = 0 :=
  ((isDegenerateTWSol_glue_iff hI hIc hξq hfc hg hφ.1.1 (hφ.1.mono inter_subset_left)
    (hφ.1.mono inter_subset_left) (tendsto_flux_zero_of_constant_left hI hξq htail) hlim).mp
    hφ.1).symm

private lemma tendsto_deriv_of_isClassicalTWOn_left_filter {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ}
    {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {ξp : ℝ} {l : Filter ℝ} (hI : IsOpen I)
    (hIc : IsConnected I) (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ)
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (him : φ '' I = Ioo p q) (hba : BddAbove I)
    (hξp : sSup I = ξp) (hφ_deriv_neg : ∀ ξ ∈ I, deriv φ ξ < 0)
    (hlim : Tendsto (fun r ↦ (D (Function.invFunOn φ I r |> φ) *
      deriv φ (Function.invFunOn φ I r)) / D (Function.invFunOn φ I r |> φ)) (𝓝[>] p) l) :
    Tendsto (deriv φ) (𝓝[<] ξp) l := by
  have hanti := strictAntiOn_of_isConnected_deriv_neg hIc hφ.2.1 hφ_deriv_neg
  have h1 := (tendsto_comp_invFunOn_nhdsGT_iff_of_bddAbove
    (F := fun ξ ↦ D (φ ξ) * deriv φ ξ / D (φ ξ)) (l := l) hI hIc hanti him hba).mp
    (by simpa only [Function.comp_def] using hlim)
  rw [hξp] at h1; obtain ⟨y, hy⟩ := hIc.nonempty
  have hy_lt_ξp : y < ξp := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hI y hy
    exact hξp ▸ (lt_add_of_pos_right y (half_pos hδ)).trans_le (le_csSup hba (hb (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith)))
  refine h1.congr' (eventually_of_mem (Ioo_mem_nhdsLT hy_lt_ξp) fun ξ hξ ↦ ?_)
  obtain ⟨x, hx, hgt⟩ := (lt_isLUB_iff (isLUB_csSup hIc.nonempty hba)).mp (hξp ▸ hξ.2)
  rw [mul_div_cancel_left₀ _ (hD_pos _ (him ▸ ⟨ξ, hIc.Icc_subset hy hx ⟨hξ.1.le, hgt.le⟩,
    rfl⟩)).ne']

/-- **Profile derivative limit at finite right endpoint `ξ_p = sup I`** when `φ(ξ_p⁻) = p`,
translating `z / D → ℓ` into `φ' → ℓ` as `ξ → ξ_p⁻`. -/
theorem tendsto_deriv_of_isClassicalTWOn_left_finite {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ξp ℓ : ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (him : φ '' I = Ioo p q) (hba : BddAbove I) (hξp : sSup I = ξp)
    (hφ_deriv_neg : ∀ ξ ∈ I, deriv φ ξ < 0)
    (hlim : Tendsto (fun r ↦ (D (Function.invFunOn φ I r |> φ) *
      deriv φ (Function.invFunOn φ I r)) / D (Function.invFunOn φ I r |> φ)) (𝓝[>] p) (𝓝 ℓ)) :
    Tendsto (deriv φ) (𝓝[<] ξp) (𝓝 ℓ) :=
  tendsto_deriv_of_isClassicalTWOn_left_filter hI hIc hφ hD_pos him hba hξp hφ_deriv_neg hlim

/-- **Profile derivative divergence at finite right endpoint `ξ_p = sup I`** when `φ(ξ_p⁻) = p`,
translating `z / D → -∞` into `φ' → -∞` as `ξ → ξ_p⁻`. -/
theorem tendsto_deriv_of_isClassicalTWOn_left_infinite {a₀ b₀ p q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ξp : ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c I φ) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (him : φ '' I = Ioo p q) (hba : BddAbove I) (hξp : sSup I = ξp)
    (hφ_deriv_neg : ∀ ξ ∈ I, deriv φ ξ < 0)
    (hlim : Tendsto (fun r ↦ (D (Function.invFunOn φ I r |> φ) *
      deriv φ (Function.invFunOn φ I r)) / D (Function.invFunOn φ I r |> φ)) (𝓝[>] p) atBot) :
    Tendsto (deriv φ) (𝓝[<] ξp) atBot :=
  tendsto_deriv_of_isClassicalTWOn_left_filter hI hIc hφ hD_pos him hba hξp hφ_deriv_neg hlim

end TailFluxVanishing

/-! ### 4. Classical and Sharp Constant-Tail Extensions -/
section TailExtensions
private lemma extendRight_eqOn_Iio (φ : ℝ → ℝ) (ξ_p p : ℝ) :
    EqOn (fun ξ ↦ if ξ < ξ_p then φ ξ else p) φ (Iio ξ_p) := fun _ h ↦ ite_eq_left h

private lemma extendRight_eventuallyEq_Iio (φ : ℝ → ℝ) {ξ_p p τ : ℝ} (hτ : τ < ξ_p) :
    (fun ξ ↦ if ξ < ξ_p then φ ξ else p) =ᶠ[𝓝 τ] φ :=
  eventually_of_mem (Iio_mem_nhds hτ) (extendRight_eqOn_Iio φ ξ_p p)

private lemma extendRight_eventuallyEq_Ioi (φ : ℝ → ℝ) {ξ_p p τ : ℝ} (hτ : ξ_p < τ) :
    (fun ξ ↦ if ξ < ξ_p then φ ξ else p) =ᶠ[𝓝 τ] fun _ ↦ p :=
  eventually_of_mem (Ioi_mem_nhds hτ) fun _ (h : ξ_p < _) ↦ ite_eq_right h.not_gt

private lemma slope_extendRight_mvt {φ : ℝ → ℝ} {a₀ ξ_p p τ : ℝ}
    (hdiff : ∀ ξ ∈ Ioo a₀ ξ_p, DifferentiableAt ℝ φ ξ) (hφ_lim : Tendsto φ (𝓝[<] ξ_p) (𝓝 p))
    (hτ : τ ∈ Ioo a₀ ξ_p) :
    ∃ s ∈ Ioo τ ξ_p, slope (fun ξ ↦ if ξ < ξ_p then φ ξ else p) ξ_p τ = deriv φ s := by
  let φext : ℝ → ℝ := fun ξ ↦ if ξ < ξ_p then φ ξ else p
  have hcont : ContinuousOn φext (Icc τ ξ_p) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hτ.2]
      have h1 : Tendsto φext (𝓝[<] s) (𝓝 p) := hφ_lim.congr'
        (eventually_of_mem self_mem_nhdsWithin fun x (hx : x < s) ↦
          (extendRight_eqOn_Iio φ s p hx).symm)
      have h2 : φext s = p := ite_eq_right (lt_irrefl s)
      rw [h2, show Iic s = insert s (Iio s) from by ext; simp [le_iff_eq_or_lt],
        nhdsWithin_insert, tendsto_sup]
      exact ⟨by simpa only [h2] using tendsto_pure_nhds φext s, h1⟩
    · exact ((hdiff s ⟨hτ.1.trans_le hs.1, hlt⟩).continuousAt.congr_of_eventuallyEq
        (extendRight_eventuallyEq_Iio φ hlt)).continuousWithinAt
  have hd_oo : ∀ s ∈ Ioo τ ξ_p, HasDerivAt φext (deriv φ s) s := fun s hs ↦
    (hdiff s ⟨hτ.1.trans hs.1, hs.2⟩).hasDerivAt.congr_of_eventuallyEq
      (extendRight_eventuallyEq_Iio φ hs.2)
  obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope φext (deriv φ) hτ.2 hcont hd_oo
  refine ⟨s, hs, ?_⟩; rw [hsl, slope_def_field]
  change (φext τ - φext ξ_p) / (τ - ξ_p) = (φext ξ_p - φext τ) / (ξ_p - τ)
  have hne : ξ_p - τ ≠ 0 := sub_ne_zero.mpr hτ.2.ne'
  have hne' : τ - ξ_p ≠ 0 := sub_ne_zero.mpr hτ.2.ne
  field_simp; ring

private lemma hasDerivAt_extendRight_at_junction {I : Set ℝ} {φ : ℝ → ℝ} {ξ_p p : ℝ}
    (hI : IsOpen I) (hξp : ξ_p ∈ I) (hdiff : ∀ ξ ∈ I ∩ Iio ξ_p, DifferentiableAt ℝ φ ξ)
    (hφ_lim : Tendsto φ (𝓝[<] ξ_p) (𝓝 p)) (hφ'_lim : Tendsto (deriv φ) (𝓝[<] ξ_p) (𝓝 0)) :
    HasDerivAt (fun ξ ↦ if ξ < ξ_p then φ ξ else p) 0 ξ_p := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ_p hξp
  have hIoo_sub : Ioo (ξ_p - δ) ξ_p ⊆ I ∩ Iio ξ_p := fun τ hτ ↦
    ⟨hball (by rw [Real.ball_eq_Ioo]; exact ⟨hτ.1, hτ.2.trans (lt_add_of_pos_right ξ_p hδ)⟩),
      hτ.2⟩
  rw [hasDerivAt_iff_tendsto_slope, show ({ξ_p}ᶜ : Set ℝ) = Iio ξ_p ∪ Ioi ξ_p from by
      ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt,
    nhdsWithin_union, tendsto_sup]
  refine ⟨?_, tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin
    fun τ (hτ : ξ_p < τ) ↦ by simp [slope_def_field, hτ.not_gt])⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨a, ha, ha_bnd⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hφ'_lim.eventually (Metric.ball_mem_nhds 0 hε))
  refine eventually_of_mem (Ioo_mem_nhdsLT (max_lt (sub_lt_self ξ_p hδ) ha)) fun τ hτ ↦ ?_
  obtain ⟨s, hs, hslope_eq⟩ := slope_extendRight_mvt
    (fun ξ hξ ↦ hdiff ξ (hIoo_sub ⟨(le_max_left _ _).trans_lt hξ.1, hξ.2⟩)) hφ_lim hτ
  rw [Real.dist_eq, sub_zero, hslope_eq]
  simpa [Real.dist_eq] using ha_bnd ⟨(le_max_right _ _).trans_lt (hτ.1.trans hs.1), hs.2⟩

/-- **Right constant-tail classical extension**: extending `φ` by `p` on `[ξ_p, +∞)` yields a
classical traveling-wave solution on `I` with continuous derivative `deriv φext` on `I` whenever
`g p = 0`, `φ(ξ_p⁻) = p`, `φ'(ξ_p⁻) = 0`, and the flux ODE holds pointwise on `I ∩ Iio ξ_p`. -/
theorem isClassicalTWOn_extendRight_of_tendsto_zero {p q ξ_p : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hξp : ξ_p ∈ I)
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hgp : g p = 0)
    (hφ : IsClassicalTWOn p q h D g c (I ∩ Iio ξ_p) φ)
    (hcφ' : ContinuousOn (deriv φ) (I ∩ Iio ξ_p))
    (hode : ∀ τ ∈ I ∩ Iio ξ_p, HasDerivAt (fun s ↦ D (φ s) * deriv φ s)
      (-((c - h (φ τ)) * deriv φ τ + g (φ τ))) τ)
    (hφ_lim : Tendsto φ (𝓝[<] ξ_p) (𝓝 p)) (hφ'_lim : Tendsto (deriv φ) (𝓝[<] ξ_p) (𝓝 0)) :
    let φext : ℝ → ℝ := fun ξ ↦ if ξ < ξ_p then φ ξ else p
    IsClassicalTWOn p q h D g c I φext ∧ ContinuousOn (deriv φext) I := by
  intro φext
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ_p hξp
  have hpq_mem : p ∈ Icc p q := by
    have h1 := hφ.1 (ξ_p - δ / 2) ⟨hball (by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩), show ξ_p - δ / 2 < ξ_p by linarith⟩
    exact ⟨le_rfl, h1.1.trans h1.2⟩
  have hrange : ∀ ξ ∈ I, φext ξ ∈ Icc p q := fun ξ hξ ↦ by
    by_cases hlt : ξ < ξ_p
    · rw [show φext ξ = φ ξ from ite_eq_left hlt]; exact hφ.1 ξ ⟨hξ, hlt⟩
    · rw [show φext ξ = p from ite_eq_right hlt]; exact hpq_mem
  have hjun := hasDerivAt_extendRight_at_junction hI hξp hφ.2.1 hφ_lim hφ'_lim
  have hdiff : ∀ ξ ∈ I, DifferentiableAt ℝ φext ξ := fun ξ hξ ↦ by
    rcases lt_trichotomy ξ ξ_p with hlt | rfl | hgt
    · exact (hφ.2.1 ξ ⟨hξ, hlt⟩).congr_of_eventuallyEq (extendRight_eventuallyEq_Iio φ hlt)
    · exact hjun.differentiableAt
    · exact (differentiableAt_const p).congr_of_eventuallyEq (extendRight_eventuallyEq_Ioi φ hgt)
  have hderiv_c : ContinuousOn (deriv φext) I := fun ξ hξ ↦ by
    rcases lt_trichotomy ξ ξ_p with hlt | rfl | hgt
    · have hev : deriv φext =ᶠ[𝓝 ξ] deriv φ :=
        eventually_of_mem (Iio_mem_nhds hlt) fun τ hτ ↦ (extendRight_eventuallyEq_Iio φ hτ).deriv_eq
      exact ((hcφ'.continuousAt ((hI.inter isOpen_Iio).mem_nhds ⟨hξ, hlt⟩)).congr_of_eventuallyEq
        hev).continuousWithinAt
    · rw [ContinuousWithinAt, hI.nhdsWithin_eq hξ, hjun.deriv]
      have h1 : Tendsto (deriv φext) (𝓝[<] ξ) (𝓝 0) := hφ'_lim.congr'
        (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ < ξ) ↦
          (extendRight_eventuallyEq_Iio φ hτ).deriv_eq.symm)
      have h2 : Tendsto (deriv φext) (𝓝[≥] ξ) (𝓝 0) := tendsto_const_nhds.congr'
        (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : ξ ≤ τ) ↦
          hτ.eq_or_lt.elim (fun h ↦ h ▸ hjun.deriv.symm) fun hlt ↦ by
            simpa only [deriv_const'] using (extendRight_eventuallyEq_Ioi φ hlt).deriv_eq.symm)
      simpa only [← nhdsLT_sup_nhdsGE] using h1.sup h2
    · have hev : deriv φext =ᶠ[𝓝 ξ] fun _ ↦ 0 :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun τ hτ ↦ by
          simpa only [deriv_const'] using (extendRight_eventuallyEq_Ioi φ hτ).deriv_eq
      exact (continuousAt_const.congr_of_eventuallyEq hev).continuousWithinAt
  have hcont_φext : ContinuousOn φext I := fun ξ hξ ↦ (hdiff ξ hξ).continuousAt.continuousWithinAt
  have hZ_d : ∀ τ ∈ I \ {ξ_p}, HasDerivAt (fun s ↦ D (φext s) * deriv φext s)
      (-((c - h (φext τ)) * deriv φext τ + g (φext τ))) τ := fun τ hτ ↦ by
    rcases lt_or_gt_of_ne hτ.2 with hlt | hgt
    · have hev : (fun s ↦ D (φext s) * deriv φext s) =ᶠ[𝓝 τ] (fun s ↦ D (φ s) * deriv φ s) :=
        eventually_of_mem (Iio_mem_nhds hlt) fun s (hs : s < ξ_p) ↦ by
          dsimp only [φext]; rw [ite_eq_left hs, (extendRight_eventuallyEq_Iio φ hs).deriv_eq]
      dsimp only [φext]; rw [ite_eq_left hlt, (extendRight_eventuallyEq_Iio φ hlt).deriv_eq]
      exact (hode τ ⟨hτ.1, hlt⟩).congr_of_eventuallyEq hev
    · have hev : (fun s ↦ D (φext s) * deriv φext s) =ᶠ[𝓝 τ] 0 :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
          dsimp only; rw [(extendRight_eventuallyEq_Ioi φ hs).deriv_eq, deriv_const', mul_zero]; rfl
      have h0 : -((c - h (φext τ)) * deriv φext τ + g (φext τ)) = 0 := by
        dsimp only [φext]; rw [ite_eq_right hgt.not_gt,
          (extendRight_eventuallyEq_Ioi φ hgt).deriv_eq, deriv_const', mul_zero, zero_add, hgp,
          neg_zero]
      rw [h0]; exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
  refine ⟨⟨hrange, hdiff, fun x y hxy hsub ↦ ?_, ?_⟩, hderiv_c⟩
  · have hxy_uIcc : uIcc x y ⊆ I := by rwa [uIcc_of_le hxy]
    have hR_c : ContinuousOn (fun τ ↦ -((c - h (φext τ)) * deriv φext τ + g (φext τ)))
        (Icc x y) :=
      ((((continuousOn_const (c := c)).sub (hh.comp (hcont_φext.mono hsub)
        fun τ hτ ↦ hrange τ (hsub hτ))).mul (hderiv_c.mono hsub)).add
        (hg.comp (hcont_φext.mono hsub) fun τ hτ ↦ hrange τ (hsub hτ))).neg
    refine ((hD.comp (hcont_φext.mono hxy_uIcc) fun τ hτ ↦ hrange τ (hxy_uIcc hτ)).mul
      (hderiv_c.mono hxy_uIcc)).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (countable_singleton ξ_p) (fun τ hτ ↦ ?_) (hR_c.intervalIntegrable_of_Icc hxy)
    rw [min_eq_left hxy, max_eq_right hxy] at hτ
    exact hZ_d τ ⟨hsub (Ioo_subset_Icc_self hτ.1), hτ.2⟩
  · rw [ae_restrict_iff' hI.measurableSet]
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ τ : ℝ, τ ≠ ξ_p)] with τ hne hτI
    exact hZ_d τ ⟨hτI, hne⟩

/-- **Left constant-tail classical extension**: extending `φ` by `q` on `(-∞, ξ_q]` yields a
classical traveling-wave solution on `I` with continuous derivative `deriv φext` on `I` whenever
`g q = 0`, `φ(ξ_q⁺) = q`, `φ'(ξ_q⁺) = 0`, and the flux ODE holds pointwise on `I ∩ Ioi ξ_q`. -/
theorem isClassicalTWOn_extendLeft_of_tendsto_zero {p q ξ_q : ℝ} {h D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hξq : ξ_q ∈ I)
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hgq : g q = 0)
    (hφ : IsClassicalTWOn p q h D g c (I ∩ Ioi ξ_q) φ)
    (hcφ' : ContinuousOn (deriv φ) (I ∩ Ioi ξ_q))
    (hode : ∀ τ ∈ I ∩ Ioi ξ_q, HasDerivAt (fun s ↦ D (φ s) * deriv φ s)
      (-((c - h (φ τ)) * deriv φ τ + g (φ τ))) τ)
    (hφ_lim : Tendsto φ (𝓝[>] ξ_q) (𝓝 q)) (hφ'_lim : Tendsto (deriv φ) (𝓝[>] ξ_q) (𝓝 0)) :
    let φext : ℝ → ℝ := fun ξ ↦ if ξ ≤ ξ_q then q else φ ξ
    IsClassicalTWOn p q h D g c I φext ∧ ContinuousOn (deriv φext) I := by
  intro φext
  let s := p + q; let J := Neg.neg ⁻¹' I
  have hJ : IsOpen J := hI.preimage continuous_neg
  have hmemJ : -ξ_q ∈ J := by simpa [J] using hξq
  have hmaps : MapsTo (fun r : ℝ ↦ s - r) (Icc p q) (Icc p q) := fun r hr ↦
    ⟨by dsimp [s]; linarith [hr.2], by dsimp [s]; linarith [hr.1]⟩
  have hh_r := hh.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hD_r := (hD.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg
  have hg_r := hg.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hpre : J ∩ Iio (-ξ_q) = Neg.neg ⁻¹' (I ∩ Ioi ξ_q) := by
    ext τ; simp only [J, mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hτ_mem : ∀ {τ}, τ ∈ J ∩ Iio (-ξ_q) → -τ ∈ I ∩ Ioi ξ_q := fun {τ} hτ ↦ by
    rw [← mem_preimage, ← hpre]; exact hτ
  have hφ_r : IsClassicalTWOn p q (reflectReaction s h) (reflectDiffusivity s D)
      (reflectReaction s g) c (J ∩ Iio (-ξ_q)) (reflectProfile s φ) := by
    rw [hpre]; exact isClassicalTWOn_reflectProfile_iff.mpr hφ
  have hderiv_r : ∀ τ ∈ J ∩ Iio (-ξ_q), deriv (reflectProfile s φ) τ = deriv φ (-τ) := fun τ hτ ↦
    ((((hφ.2.1 (-τ) (hτ_mem hτ)).hasDerivAt.comp τ (hasDerivAt_neg τ)).const_sub s).congr_deriv
      (by ring)).deriv
  have hcφ'_r : ContinuousOn (deriv (reflectProfile s φ)) (J ∩ Iio (-ξ_q)) :=
    (hcφ'.comp continuous_neg.continuousOn fun τ hτ ↦ hτ_mem hτ).congr
      fun τ hτ ↦ by dsimp only [Function.comp_def]; exact hderiv_r τ hτ
  have hode_r : ∀ τ ∈ J ∩ Iio (-ξ_q), HasDerivAt (fun t ↦ reflectDiffusivity s D
      (reflectProfile s φ t) * deriv (reflectProfile s φ) t) (-((c - reflectReaction s h
      (reflectProfile s φ τ)) * deriv (reflectProfile s φ) τ +
      reflectReaction s g (reflectProfile s φ τ))) τ := fun τ hτ ↦ by
    have hev : (fun t ↦ reflectDiffusivity s D (reflectProfile s φ t) *
        deriv (reflectProfile s φ) t) =ᶠ[𝓝 τ] fun t ↦ -(D (φ (-t)) * deriv φ (-t)) :=
      eventually_of_mem ((hJ.inter isOpen_Iio).mem_nhds hτ) fun t ht ↦ by
        simp only [reflectDiffusivity_apply, reflectProfile_apply, sub_sub_cancel, hderiv_r t ht]
        ring
    refine (((((hode (-τ) (hτ_mem hτ)).comp τ (hasDerivAt_neg τ)).neg).congr_of_eventuallyEq
      hev).congr_deriv ?_)
    simp only [reflectReaction_apply, reflectProfile_apply, sub_sub_cancel, hderiv_r τ hτ]; ring
  have hneg_lt : Tendsto Neg.neg (𝓝[<] (-ξ_q)) (𝓝[>] ξ_q) := by
    simpa only [neg_neg] using tendsto_neg_nhdsLT (a := -ξ_q)
  have hlim_r : Tendsto (reflectProfile s φ) (𝓝[<] (-ξ_q)) (𝓝 p) := by
    have h1 := (tendsto_const_nhds (x := s)).sub (hφ_lim.comp hneg_lt)
    rw [show s - q = p by dsimp [s]; ring] at h1
    exact h1.congr' (Eventually.of_forall fun _ ↦ rfl)
  have hlim'_r : Tendsto (deriv (reflectProfile s φ)) (𝓝[<] (-ξ_q)) (𝓝 0) := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hJ (-ξ_q) hmemJ
    refine (hφ'_lim.comp hneg_lt).congr' (eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self (-ξ_q) hδ))
      fun τ hτ ↦ (hderiv_r τ ⟨hb (by rw [Real.ball_eq_Ioo]; exact ⟨hτ.1, by linarith [hτ.2]⟩),
        hτ.2⟩).symm)
  obtain ⟨hψ, hψ_c⟩ := isClassicalTWOn_extendRight_of_tendsto_zero hJ hmemJ hh_r hD_r hg_r
    (by simp [hgq]) hφ_r hcφ'_r hode_r hlim_r hlim'_r
  let ψext : ℝ → ℝ := fun ξ ↦ if ξ < -ξ_q then reflectProfile s φ ξ else p
  have hrefl_eq : reflectProfile s φext = ψext := by
    ext ξ; simp only [reflectProfile_apply, φext, ψext]
    by_cases hlt : ξ < -ξ_q
    · rw [ite_eq_left hlt, ite_eq_right (not_le.mpr (by linarith))]
    · rw [ite_eq_right hlt, ite_eq_left (by linarith : -ξ ≤ ξ_q)]; dsimp [s]; ring
  refine ⟨isClassicalTWOn_reflectProfile_iff.mp (by rw [hrefl_eq]; exact hψ), ?_⟩
  have hderiv_eq : ∀ τ ∈ I, deriv φext τ = deriv ψext (-τ) := fun τ hτ ↦ by
    have hτJ : -τ ∈ J := by simpa [J] using hτ
    have hev : (fun t ↦ s - (ψext ∘ Neg.neg) t) = φext := by
      ext t; dsimp only [Function.comp_def]; rw [← hrefl_eq]; simp [reflectProfile_apply]
    have hd := (((hψ.2.1 (-τ) hτJ).hasDerivAt.comp τ (hasDerivAt_neg τ)).const_sub s).congr_deriv
      (by ring)
    rw [hev] at hd; exact hd.deriv
  exact (hψ_c.comp continuous_neg.continuousOn fun τ hτ ↦ by simpa [J] using hτ).congr
    fun τ hτ ↦ by dsimp only [Function.comp_def]; exact hderiv_eq τ hτ

private lemma not_differentiableAt_extendRight_of_deriv_le {φ : ℝ → ℝ} {ξ_p p : ℝ}
    (hdiff : ∃ a < ξ_p, ∀ ξ ∈ Ioo a ξ_p, DifferentiableAt ℝ φ ξ)
    (hφ_lim : Tendsto φ (𝓝[<] ξ_p) (𝓝 p))
    (hle : ∃ a' < ξ_p, ∃ M < 0, ∀ t ∈ Ioo a' ξ_p, deriv φ t ≤ M) :
    ¬ DifferentiableAt ℝ (fun ξ ↦ if ξ < ξ_p then φ ξ else p) ξ_p := by
  let φext : ℝ → ℝ := fun ξ ↦ if ξ < ξ_p then φ ξ else p
  intro hd
  have hd_zero : deriv φext ξ_p = 0 := tendsto_nhds_unique
    ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono ξ_p (s := Ioi ξ_p) (t := {ξ_p}ᶜ) fun _ h ↦ ne_of_gt h))
    (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : ξ_p < τ) ↦ by
      simp [slope_def_field, hτ.not_gt]))
  obtain ⟨a, ha, hdiff_a⟩ := hdiff; obtain ⟨a', ha', M, hM, hle_a'⟩ := hle
  have hslope_l : Tendsto (slope φext ξ_p) (𝓝[<] ξ_p) (𝓝 0) :=
    hd_zero ▸ (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono ξ_p (s := Iio ξ_p) (t := {ξ_p}ᶜ) fun _ h ↦ ne_of_lt h)
  have hle_slope : ∀ᶠ τ in 𝓝[<] ξ_p, slope φext ξ_p τ ≤ M := by
    refine eventually_of_mem (Ioo_mem_nhdsLT (max_lt ha ha')) fun τ hτ ↦ ?_
    obtain ⟨s, hs, hsl⟩ := slope_extendRight_mvt
      (fun ξ hξ ↦ hdiff_a ξ ⟨(le_max_left _ _).trans_lt hξ.1, hξ.2⟩) hφ_lim hτ
    rw [hsl]; exact hle_a' s ⟨(le_max_right _ _).trans_lt (hτ.1.trans hs.1), hs.2⟩
  linarith [le_of_tendsto hslope_l hle_slope]

/-- Non-differentiability of the right constant extension at `ξ_p` when `φ'(ξ_p⁻) = s < 0`. -/
theorem not_differentiableAt_extendRight_of_tendsto_deriv_neg {φ : ℝ → ℝ} {ξ_p p s : ℝ}
    (hdiff : ∃ a < ξ_p, ∀ ξ ∈ Ioo a ξ_p, DifferentiableAt ℝ φ ξ)
    (hφ_lim : Tendsto φ (𝓝[<] ξ_p) (𝓝 p))
    (hφ'_lim : Tendsto (deriv φ) (𝓝[<] ξ_p) (𝓝 s)) (hs : s < 0) :
    ¬ DifferentiableAt ℝ (fun ξ ↦ if ξ < ξ_p then φ ξ else p) ξ_p := by
  obtain ⟨a', ha', hle⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hφ'_lim.eventually (Iic_mem_nhds (show s < s / 2 by linarith)))
  exact not_differentiableAt_extendRight_of_deriv_le hdiff hφ_lim
    ⟨a', ha', s / 2, by linarith, fun t ht ↦ hle ht⟩

/-- Non-differentiability of the right constant extension at `ξ_p` when `φ'(ξ_p⁻) = -∞`. -/
theorem not_differentiableAt_extendRight_of_tendsto_deriv_atBot {φ : ℝ → ℝ} {ξ_p p : ℝ}
    (hdiff : ∃ a < ξ_p, ∀ ξ ∈ Ioo a ξ_p, DifferentiableAt ℝ φ ξ)
    (hφ_lim : Tendsto φ (𝓝[<] ξ_p) (𝓝 p))
    (hφ'_lim : Tendsto (deriv φ) (𝓝[<] ξ_p) atBot) :
    ¬ DifferentiableAt ℝ (fun ξ ↦ if ξ < ξ_p then φ ξ else p) ξ_p := by
  obtain ⟨a', ha', hle⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hφ'_lim.eventually (eventually_le_atBot (-1)))
  exact not_differentiableAt_extendRight_of_deriv_le hdiff hφ_lim
    ⟨a', ha', -1, by norm_num, fun t ht ↦ hle ht⟩

private lemma not_differentiableAt_extendLeft_of_deriv_le {φ : ℝ → ℝ} {ξ_q q : ℝ}
    (hdiff : ∃ b, ξ_q < b ∧ ∀ ξ ∈ Ioo ξ_q b, DifferentiableAt ℝ φ ξ)
    (hφ_lim : Tendsto φ (𝓝[>] ξ_q) (𝓝 q))
    (hle : ∃ b', ξ_q < b' ∧ ∃ M < 0, ∀ t ∈ Ioo ξ_q b', deriv φ t ≤ M) :
    ¬ DifferentiableAt ℝ (fun ξ ↦ if ξ ≤ ξ_q then q else φ ξ) ξ_q := by
  obtain ⟨b, hb, hdiff_b⟩ := hdiff; obtain ⟨b', hb', M, hM, hle_b'⟩ := hle
  let b₀ := min b b'; have hb₀ : ξ_q < b₀ := lt_min hb hb'
  let ψ : ℝ → ℝ := fun ξ ↦ q - φ (-ξ)
  let ψext : ℝ → ℝ := fun ξ ↦ if ξ < -ξ_q then ψ ξ else 0
  have hrefl : (fun ξ ↦ q - ((fun t ↦ if t ≤ ξ_q then q else φ t) ∘ Neg.neg) ξ) = ψext := by
    ext ξ; dsimp only [Function.comp_def, ψext, ψ]
    by_cases hlt : ξ < -ξ_q
    · rw [ite_eq_left hlt, ite_eq_right (not_le.mpr (by linarith : ξ_q < -ξ))]
    · rw [ite_eq_right hlt, ite_eq_left (by linarith : -ξ ≤ ξ_q)]; ring
  intro hd
  have hd_ψ : DifferentiableAt ℝ ψext (-ξ_q) := by
    have hd' : DifferentiableAt ℝ (fun ξ ↦ if ξ ≤ ξ_q then q else φ ξ) (-(-ξ_q)) := by
      simpa only [neg_neg] using hd
    rw [← hrefl]; exact (hd'.comp (-ξ_q) (hasDerivAt_neg (-ξ_q)).differentiableAt).const_sub q
  have hdiff_ψ : ∃ a < -ξ_q, ∀ ξ ∈ Ioo a (-ξ_q), DifferentiableAt ℝ ψ ξ :=
    ⟨-b₀, neg_lt_neg hb₀, fun ξ hξ ↦
      ((hdiff_b (-ξ) ⟨by linarith [hξ.2], (by linarith [hξ.1] : -ξ < b₀).trans_le
        (min_le_left _ _)⟩).comp ξ (hasDerivAt_neg ξ).differentiableAt).const_sub q⟩
  have hlim_ψ : Tendsto ψ (𝓝[<] (-ξ_q)) (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := q)).sub
      (hφ_lim.comp (by simpa only [neg_neg] using tendsto_neg_nhdsLT (a := -ξ_q)))
    rw [sub_self] at h1; exact h1.congr' (Eventually.of_forall fun _ ↦ rfl)
  refine not_differentiableAt_extendRight_of_deriv_le hdiff_ψ hlim_ψ
    ⟨-b₀, neg_lt_neg hb₀, M, hM, fun t ht ↦ ?_⟩ hd_ψ
  have hdt := hdiff_b (-t) ⟨by linarith [ht.2],
    (by linarith [ht.1] : -t < b₀).trans_le (min_le_left _ _)⟩
  rw [show deriv ψ t = deriv φ (-t) from
    (((hdt.hasDerivAt.comp t (hasDerivAt_neg t)).const_sub q).congr_deriv (by ring)).deriv]
  exact hle_b' (-t) ⟨by linarith [ht.2],
    (by linarith [ht.1] : -t < b₀).trans_le (min_le_right _ _)⟩

/-- Non-differentiability of the left constant extension at `ξ_q` when `φ'(ξ_q⁺) = s < 0`. -/
theorem not_differentiableAt_extendLeft_of_tendsto_deriv_neg {φ : ℝ → ℝ} {ξ_q q s : ℝ}
    (hdiff : ∃ b, ξ_q < b ∧ ∀ ξ ∈ Ioo ξ_q b, DifferentiableAt ℝ φ ξ)
    (hφ_lim : Tendsto φ (𝓝[>] ξ_q) (𝓝 q))
    (hφ'_lim : Tendsto (deriv φ) (𝓝[>] ξ_q) (𝓝 s)) (hs : s < 0) :
    ¬ DifferentiableAt ℝ (fun ξ ↦ if ξ ≤ ξ_q then q else φ ξ) ξ_q := by
  obtain ⟨b', hb', hle⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hφ'_lim.eventually (Iic_mem_nhds (show s < s / 2 by linarith)))
  exact not_differentiableAt_extendLeft_of_deriv_le hdiff hφ_lim
    ⟨b', hb', s / 2, by linarith, fun t ht ↦ hle ht⟩

/-- Non-differentiability of the left constant extension at `ξ_q` when `φ'(ξ_q⁺) = -∞`. -/
theorem not_differentiableAt_extendLeft_of_tendsto_deriv_atBot {φ : ℝ → ℝ} {ξ_q q : ℝ}
    (hdiff : ∃ b, ξ_q < b ∧ ∀ ξ ∈ Ioo ξ_q b, DifferentiableAt ℝ φ ξ)
    (hφ_lim : Tendsto φ (𝓝[>] ξ_q) (𝓝 q))
    (hφ'_lim : Tendsto (deriv φ) (𝓝[>] ξ_q) atBot) :
    ¬ DifferentiableAt ℝ (fun ξ ↦ if ξ ≤ ξ_q then q else φ ξ) ξ_q := by
  obtain ⟨b', hb', hle⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hφ'_lim.eventually (eventually_le_atBot (-1)))
  exact not_differentiableAt_extendLeft_of_deriv_le hdiff hφ_lim
    ⟨b', hb', -1, by norm_num, fun t ht ↦ hle ht⟩

private lemma isClassicalTWOn_const_on {a₀ b₀ v : ℝ} {h D g : ℝ → ℝ} {c : ℝ} {J : Set ℝ}
    (hv : v ∈ Icc a₀ b₀) (hgv : g v = 0) :
    IsClassicalTWOn a₀ b₀ h D g c J (fun _ ↦ v) := by
  refine ⟨fun _ _ ↦ hv, fun _ _ ↦ differentiableAt_const v, fun x y _ _ ↦ ?_,
    ae_of_all _ fun ξ ↦ ?_⟩
  · have h0 : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (uIcc x y) := continuousOn_const
    exact (h0.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      (fun τ _ ↦ hasDerivAt_const τ (0 : ℝ)) intervalIntegrable_const).congr
      fun _ _ ↦ by simp only [deriv_const', mul_zero]
  · simpa only [deriv_const', mul_zero, zero_add, hgv, neg_zero] using hasDerivAt_const ξ (0 : ℝ)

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

private lemma isClassicalTWOn_glue_punctured {a₀ b₀ : ℝ} {h D g : ℝ → ℝ} {c ξ₀ : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (hL : IsClassicalTWOn a₀ b₀ h D g c (I ∩ Iio ξ₀) φ)
    (hR : IsClassicalTWOn a₀ b₀ h D g c (I ∩ Ioi ξ₀) φ) :
    IsClassicalTWOn a₀ b₀ h D g c (I \ {ξ₀}) φ := by
  have hsplit : I \ {ξ₀} = (I ∩ Iio ξ₀) ∪ (I ∩ Ioi ξ₀) := by
    ext ξ; simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, mem_Iio, mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h2 with h | h <;> [exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h1, h⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by linarith⟩
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun x y hxy hsub ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne hξ.2 with hlt | hgt
    · exact hL.1 ξ ⟨hξ.1, hlt⟩
    · exact hR.1 ξ ⟨hξ.1, hgt⟩
  · rcases lt_or_gt_of_ne hξ.2 with hlt | hgt
    · exact hL.2.1 ξ ⟨hξ.1, hlt⟩
    · exact hR.2.1 ξ ⟨hξ.1, hgt⟩
  · have hnot : ξ₀ ∉ Icc x y := fun hm ↦ (hsub hm).2 rfl
    rcases lt_or_ge y ξ₀ with hy | hy
    · exact hL.2.2.1 x y hxy fun τ hτ ↦ ⟨(hsub hτ).1, hτ.2.trans_lt hy⟩
    · have hx : ξ₀ < x := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot ⟨hlt.le, hy⟩)
        fun heq ↦ hnot ⟨heq ▸ le_rfl, heq ▸ hxy⟩
      exact hR.2.2.1 x y hxy fun τ hτ ↦ ⟨(hsub hτ).1, hx.trans_le hτ.1⟩
  · rw [hsplit, ae_restrict_union_iff]; exact ⟨hL.2.2.2, hR.2.2.2⟩

/-- Sharpness (`ODE.IsSharpAtLiteral`) at `p` for a right constant-tail extension when `φext` is
not differentiable at `ξ_p`. -/
theorem isSharpAtLiteral_extendRight_of_not_differentiableAt {a₀ b₀ p ξ_p : ℝ}
    {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hξp : ξ_p ∈ I)
    (hp : p ∈ Icc a₀ b₀) (hgp : g p = 0)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c (I ∩ Iio ξ_p) φ)
    (hnd : ¬ DifferentiableAt ℝ (fun ξ ↦ if ξ < ξ_p then φ ξ else p) ξ_p) :
    IsSharpAtLiteral a₀ b₀ h D g c I (fun ξ ↦ if ξ < ξ_p then φ ξ else p) p :=
  ⟨ξ_p, hξp, by simp, hnd, isClassicalTWOn_glue_punctured
    (isClassicalTWOn_congr_open (hI.inter isOpen_Iio)
      ((extendRight_eqOn_Iio φ ξ_p p).mono inter_subset_right).symm hφ)
    (isClassicalTWOn_congr_open (hI.inter isOpen_Ioi)
      (fun _ hτ ↦ (ite_eq_right hτ.2.not_gt).symm) (isClassicalTWOn_const_on hp hgp))⟩

/-- Sharpness (`ODE.IsSharpAtLiteral`) at `q` for a left constant-tail extension when `φext` is
not differentiable at `ξ_q`. -/
theorem isSharpAtLiteral_extendLeft_of_not_differentiableAt {a₀ b₀ q ξ_q : ℝ}
    {h D g : ℝ → ℝ} {c : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hξq : ξ_q ∈ I)
    (hq : q ∈ Icc a₀ b₀) (hgq : g q = 0)
    (hφ : IsClassicalTWOn a₀ b₀ h D g c (I ∩ Ioi ξ_q) φ)
    (hnd : ¬ DifferentiableAt ℝ (fun ξ ↦ if ξ ≤ ξ_q then q else φ ξ) ξ_q) :
    IsSharpAtLiteral a₀ b₀ h D g c I (fun ξ ↦ if ξ ≤ ξ_q then q else φ ξ) q :=
  ⟨ξ_q, hξq, by simp, hnd, isClassicalTWOn_glue_punctured
    (isClassicalTWOn_congr_open (hI.inter isOpen_Iio)
      (fun _ hτ ↦ (ite_eq_left hτ.2.le).symm) (isClassicalTWOn_const_on hq hgq))
    (isClassicalTWOn_congr_open (hI.inter isOpen_Ioi)
      (fun _ hτ ↦ (ite_eq_right hτ.2.not_ge).symm) hφ)⟩

end TailExtensions

/-! ### 5. Barrier Principles, Finite Quadrature Bounds, and `[BCM1, Prop 4.2]` -/

section UniformBounds

/-- Upper-barrier trapping on `[a, b)`: if `f a < L` and `f'(x) < 0` whenever `f x = L` on
`(a, b)`, then `f < L` on `[a, b)`. -/
theorem barrier_lt {a b L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ico a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ (f x = L → d < 0)) (ha : f a < L) :
    ∀ x ∈ Ico a b, f x < L := by
  by_contra h; push Not at h; obtain ⟨x₁, hx₁, hfx₁⟩ := h
  let S : Set ℝ := Icc a x₁ ∩ f ⁻¹' Ici L; have hS_bb : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  let x₀ := sInf S
  have hx₀_S : x₀ ∈ S :=
    ((hf.mono (Icc_subset_Ico_right hx₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csInf_mem ⟨x₁, ⟨hx₁.1, le_rfl⟩, hfx₁⟩ hS_bb
  have hax₀ : a < x₀ := lt_of_le_of_ne hx₀_S.1.1 fun h' ↦ by
    have hL : L ≤ f a := h' ▸ hx₀_S.2; linarith
  have hx₀b : x₀ < b := hx₀_S.1.2.trans_lt hx₁.2
  have hlt_left : ∀ t ∈ Ico a x₀, f t < L := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact ht.2.not_ge (csInf_le hS_bb ⟨⟨ht.1, ht.2.le.trans hx₀_S.1.2⟩, hge⟩)
  have hfx₀ : f x₀ = L := le_antisymm (isClosed_Iic.mem_of_tendsto
    ((hf.continuousAt (Ico_mem_nhds hax₀ hx₀b)).tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT hax₀) fun t ht ↦ (hlt_left t ⟨ht.1.le, ht.2⟩).le))
    hx₀_S.2
  obtain ⟨d, hfd, hdn⟩ := hd x₀ ⟨hax₀, hx₀b⟩
  have hslope_pos : ∀ᶠ t in 𝓝[<] x₀, (0 : ℝ) ≤ (f t - f x₀) / (t - x₀) :=
    eventually_of_mem (Ioo_mem_nhdsLT hax₀) fun t ht ↦
      div_nonneg_of_nonpos (sub_nonpos.mpr ((hlt_left t ⟨ht.1.le, ht.2⟩).le.trans hfx₀.symm.le))
        (sub_nonpos.mpr ht.2.le)
  have hlim : Tendsto (fun t ↦ (f t - f x₀) / (t - x₀)) (𝓝[<] x₀) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hfd).mono_left
      (nhdsWithin_mono x₀ (s := Iio x₀) (t := {x₀}ᶜ) fun _ (ht : _ < x₀) ↦ ht.ne)).congr'
      (eventually_of_mem (Ioo_mem_nhdsLT hax₀) fun t _ ↦ by simp only [slope_def_field])
  exact (hdn hfx₀).not_ge (ge_of_tendsto hlim hslope_pos)

/-- Lower-barrier trapping on `[a, b)`: if `L < f a` and `0 < f'(x)` whenever `f x = L` on
`(a, b)`, then `L < f` on `[a, b)`. -/
theorem barrier_gt {a b L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ico a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ (f x = L → 0 < d)) (ha : L < f a) :
    ∀ x ∈ Ico a b, L < f x := fun x hx ↦ by
  have h := barrier_lt hf.neg (fun x hx' ↦ by
    obtain ⟨d, hfd, hdp⟩ := hd x hx'
    exact ⟨-d, hfd.neg, fun heq ↦ neg_lt_zero.mpr (hdp (by
      have h1 : (-f) x = -L := heq; dsimp at h1; linarith))⟩) (by dsimp; linarith) x hx
  have h1 : (-f) x < -L := h; dsimp at h1; linarith

/-- Logarithmic blow-up to `+∞` at `q⁻` from `C / (q - r) ≤ f'(r)` on `(r₀, q)`. -/
theorem tendsto_atTop_of_deriv_ge_inv {r₀ q C : ℝ} {f : ℝ → ℝ} (hrq : r₀ < q) (hC : 0 < C)
    (hf : ContinuousOn f (Ico r₀ q))
    (hd : ∀ r ∈ Ioo r₀ q, ∃ d, HasDerivAt f d r ∧ C / (q - r) ≤ d) :
    Tendsto f (𝓝[<] q) atTop := by
  have hbound : ∀ r ∈ Ico r₀ q, f r₀ + C * Real.log (q - r₀) - C * Real.log (q - r) ≤ f r := by
    intro r hr; rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · linarith
    · let g : ℝ → ℝ := fun t ↦ f t + C * Real.log (q - t)
      have hg_mono : MonotoneOn g (Icc r₀ r) := monotoneOn_of_deriv_nonneg (convex_Icc r₀ r)
        ((hf.mono (Icc_subset_Ico_right hr.2)).add (continuousOn_const.mul (ContinuousOn.log
          (continuous_const.sub continuous_id).continuousOn fun t ht ↦
            sub_ne_zero.mpr (ht.2.trans_lt hr.2).ne')))
        (fun t ht ↦ by
          rw [interior_Icc] at ht; obtain ⟨d, hfd, _⟩ := hd t ⟨ht.1, ht.2.trans hr.2⟩
          exact (hfd.add (((((hasDerivAt_id' t).const_sub q).log
            (sub_ne_zero.mpr (ht.2.trans hr.2).ne')).const_mul C))
            ).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht; obtain ⟨d, hfd, hle⟩ := hd t ⟨ht.1, ht.2.trans hr.2⟩
          have hgd : HasDerivAt g (d + C * (-1 / (q - t))) t :=
            hfd.add ((((hasDerivAt_id' t).const_sub q).log
              (sub_ne_zero.mpr (ht.2.trans hr.2).ne')).const_mul C)
          rw [hgd.deriv]; have h1 : C * (-1 / (q - t)) = -(C / (q - t)) := by ring
          linarith
      have hle := hg_mono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
      dsimp only [g] at hle; linarith
  have hq0_0 : Tendsto (fun r ↦ q - r) (𝓝[<] q) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ q - r) (𝓝 q) (𝓝 (q - q)) :=
      (continuousAt_const (y := q)).sub (continuousAt_id : ContinuousAt (fun r : ℝ ↦ r) q)
    rw [sub_self] at h1; exact h1.mono_left nhdsWithin_le_nhds
  have hq0 : Tendsto (fun r ↦ q - r) (𝓝[<] q) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨hq0_0, eventually_of_mem self_mem_nhdsWithin fun r (hr : r < q) ↦ sub_pos.mpr hr⟩
  exact tendsto_atTop_mono' (𝓝[<] q) (eventually_of_mem (Ico_mem_nhdsLT hrq) hbound)
    (((tendsto_const_nhds (x := f r₀ + C * Real.log (q - r₀))).add_atTop
      ((tendsto_neg_atBot_atTop.comp
        (Real.tendsto_log_nhdsGT_zero.comp hq0)).const_mul_atTop hC)).congr'
      (Eventually.of_forall fun r ↦ by dsimp only [Function.comp_def]; ring))

/-- Logarithmic blow-up to `-∞` at `q⁻` from `f'(r) ≤ -C / (q - r)` on `(r₀, q)`. -/
theorem tendsto_atBot_of_deriv_le_inv {r₀ q C : ℝ} {f : ℝ → ℝ} (hrq : r₀ < q) (hC : 0 < C)
    (hf : ContinuousOn f (Ico r₀ q))
    (hd : ∀ r ∈ Ioo r₀ q, ∃ d, HasDerivAt f d r ∧ d ≤ -C / (q - r)) :
    Tendsto f (𝓝[<] q) atBot := by
  have h := tendsto_atTop_of_deriv_ge_inv hrq hC hf.neg fun r hr ↦ by
    obtain ⟨d, hfd, hle⟩ := hd r hr
    exact ⟨-d, hfd.neg, by rw [neg_div] at hle; linarith⟩
  simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using tendsto_neg_atTop_atBot.comp h

private lemma integrableOn_div_z_of_bound {D z : ℝ → ℝ} {p q r₁ C : ℝ}
    (hD : ContinuousOn D (Icc p q)) (hz : ContinuousOn z (Icc p q)) (hr₁q : r₁ < q)
    (hz_ne : ∀ r ∈ Ioo p q, z r ≠ 0) (hbnd : ∀ r ∈ Ioo p r₁, ‖D r / z r‖ ≤ C) :
    IntegrableOn (fun s ↦ D s / z s) (Ioc p r₁) := by
  have hc_oo : ContinuousOn (fun s ↦ D s / z s) (Ioo p r₁) :=
    (hD.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hr₁q.le))).div
      (hz.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hr₁q.le)))
      fun s hs ↦ hz_ne s ⟨hs.1, hs.2.trans hr₁q⟩
  exact (IntegrableOn.of_bound measure_Ioo_lt_top (hc_oo.aestronglyMeasurable measurableSet_Ioo)
    C (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hbnd s hs)
    ).congr_set_ae Ioo_ae_eq_Ioc.symm

/-- **Finite right quadrature bound under positive left reaction (`0 < g p`)**: if `D ∈ C¹[p, q]`
with `D > 0` on `(p, q)`, `h, g ∈ C⁰[p, q]`, and `0 < g p`, then every first-order flux
solution `z` has `BddAbove (quadratureDomain D z p q)`. -/
theorem bddAbove_quadratureDomain_of_pos_reaction {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hgp : 0 < g p)
    (hz : IsFirstOrderFluxSol h D g c p q z) : BddAbove (quadratureDomain D z p q) := by
  let m := (p + q) / 2; have hpm : p < m := by dsimp [m]; linarith
  have hmq : m < q := by dsimp [m]; linarith
  have hg_tend : Tendsto g (𝓝[>] p) (𝓝 (g p)) :=
    (hg.continuousWithinAt (left_mem_Icc.mpr hpq.le)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hpq) Ioo_subset_Icc_self))
  obtain ⟨u, hpu, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hg_tend.eventually (Ici_mem_nhds (half_lt_self hgp)))
  let r₁ := (p + min m u) / 2
  have hpr₁ : p < r₁ := by dsimp [r₁]; linarith [lt_min hpm hpu]
  have hr₁m : r₁ < m := by dsimp [r₁]; linarith [min_le_left m u, lt_min hpm hpu]
  have hr₁u : r₁ < u := by dsimp [r₁]; linarith [min_le_right m u, lt_min hpm hpu]
  have hr₁_oo : r₁ ∈ Ioo p q := ⟨hpr₁, hr₁m.trans hmq⟩
  obtain ⟨M_h, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.sub continuousOn_const)
  obtain ⟨M_D, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hD.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl)
  let M := max 0 M_h + max 0 M_D + 1; have hM_pos : 0 < M := by positivity
  let ε := min (min 1 ((-z r₁) / (2 * D r₁))) (g p / (4 * M))
  have hε_pos : 0 < ε := lt_min (lt_min zero_lt_one (div_pos (neg_pos.mpr (hz.neg hr₁_oo))
    (mul_pos zero_lt_two (hD_pos r₁ hr₁_oo)))) (div_pos hgp (by positivity))
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_r₁ : ε ≤ (-z r₁) / (2 * D r₁) := (min_le_left _ _).trans (min_le_right _ _)
  have hε_M : ε ≤ g p / (4 * M) := min_le_right _ _
  let F : ℝ → ℝ := fun t ↦ z (r₁ - t) + ε * D (r₁ - t)
  have hmaps : MapsTo (fun t ↦ r₁ - t) (Ico 0 (r₁ - p)) (Icc p q) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1, hr₁m.trans hmq]⟩
  have hF_0 : F 0 < 0 := by
    dsimp only [F]; rw [sub_zero]
    have h1 : ε * D r₁ ≤ (-z r₁) / 2 := calc
      ε * D r₁ ≤ ((-z r₁) / (2 * D r₁)) * D r₁ :=
        mul_le_mul_of_nonneg_right hε_r₁ (hD_pos r₁ hr₁_oo).le
      _ = (-z r₁) / 2 := by field_simp [(hD_pos r₁ hr₁_oo).ne']
    linarith [hz.neg hr₁_oo]
  have hF_lt : ∀ t ∈ Ico 0 (r₁ - p), F t < 0 := barrier_lt
    ((hz.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps).add
      (continuousOn_const.mul
        (hD.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps)))
    (fun t ht ↦ by
      let r := r₁ - t
      have hr_oo : r ∈ Ioo p q :=
        ⟨by dsimp [r]; linarith [ht.2], by dsimp [r]; linarith [ht.1, hr₁m, hmq]⟩
      have hD_da : HasDerivAt D (derivWithin D (Icc p q) r) r := ((hD.differentiableOn one_ne_zero
        r (Ioo_subset_Icc_self hr_oo)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hr_oo.1 hr_oo.2)
      refine ⟨-(h r - c - D r * g r / z r + ε * derivWithin D (Icc p q) r),
        (((hz.hasDerivAt hr_oo).comp t ((hasDerivAt_id' t).const_sub r₁)).add
          ((hD_da.comp t ((hasDerivAt_id' t).const_sub r₁)).const_mul ε)).congr_deriv
          (by dsimp [r]; ring), fun hFt ↦ ?_⟩
      have hzr_eq : z r = -ε * D r := by dsimp [F, r] at hFt; linarith
      have hdiv_eq : -(D r * g r / z r) = g r / ε := by
        rw [hzr_eq]; field_simp [hε_pos.ne', (hD_pos r hr_oo).ne']
      have hg_lo : g p / 2 ≤ g r := hu ⟨hr_oo.1, by dsimp [r]; linarith [ht.1, hr₁u]⟩
      have hge_M : 4 * M ≤ g p / ε := (le_div_iff₀ hε_pos).mpr (calc
        4 * M * ε ≤ 4 * M * (g p / (4 * M)) := mul_le_mul_of_nonneg_left hε_M (by positivity)
        _ = g p := by field_simp)
      have hMh' : -(h r - c) ≤ max 0 M_h :=
        (neg_le_abs _).trans ((Real.norm_eq_abs _ ▸ hMh r (Ioo_subset_Icc_self hr_oo)).trans
          (le_max_right 0 M_h))
      have hMD' : -(ε * derivWithin D (Icc p q) r) ≤ max 0 M_D := by
        have h2 : |ε * derivWithin D (Icc p q) r| ≤ 1 * max 0 M_D := by
          rw [abs_mul, abs_of_pos hε_pos]
          exact mul_le_mul hε_le1 ((Real.norm_eq_abs _ ▸ hMD r (Ioo_subset_Icc_self hr_oo)).trans
            (le_max_right 0 M_D)) (abs_nonneg _) zero_le_one
        linarith [(abs_le.mp h2).1]
      have hgr_ge : 2 * M ≤ g r / ε := by
        calc 2 * M = (4 * M) / 2 := by ring
          _ ≤ (g p / ε) / 2 := div_le_div_of_nonneg_right hge_M zero_le_two
          _ = (g p / 2) / ε := by ring
          _ ≤ g r / ε := div_le_div_of_nonneg_right hg_lo hε_pos.le
      linarith [hM_pos]) hF_0
  have hbnd : ∀ s ∈ Ioo p r₁, ‖D s / z s‖ ≤ 1 / ε := fun s hs ↦ by
    have hFs := hF_lt (r₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    dsimp only [F] at hFs; rw [sub_sub_cancel] at hFs
    have hs_oo : s ∈ Ioo p q := ⟨hs.1, hs.2.trans (hr₁m.trans hmq)⟩
    have hDs := hD_pos s hs_oo; have hzs := hz.neg hs_oo
    rw [Real.norm_eq_abs, abs_of_neg (div_neg_of_pos_of_neg hDs hzs), ← div_neg,
      div_le_div_iff₀ (neg_pos.mpr hzs) hε_pos]; nlinarith
  have hint1 : IntegrableOn (fun s ↦ D s / z s) (Ioc p r₁) :=
    integrableOn_div_z_of_bound hD.continuousOn hz.continuousOn (hr₁m.trans hmq)
      (fun s hs ↦ hz.ne_zero hs) hbnd
  have hint2 : IntegrableOn (fun s ↦ D s / z s) (Ioc r₁ m) := by
    have hsub : Icc r₁ m ⊆ Ioo p q := fun s hs ↦ ⟨hpr₁.trans_le hs.1, hs.2.trans_lt hmq⟩
    exact ((hD.continuousOn.mono (hsub.trans Ioo_subset_Icc_self)).div
      (hz.continuousOn.mono (hsub.trans Ioo_subset_Icc_self))
      fun s hs ↦ hz.ne_zero (hsub hs)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact (bddAbove_quadratureDomain_iff_integrableOn hpq hD.continuousOn hD_pos hz).mpr
    (by rw [← Ioc_union_Ioc_eq_Ioc hpr₁.le hr₁m.le]; exact hint1.union hint2)

private lemma integrableOn_inv_sqrt_sub {r₁ q : ℝ} (hr₁q : r₁ < q) :
    IntegrableOn (fun s ↦ (Real.sqrt (q - s))⁻¹) (Ioc r₁ q) := by
  let b : ℕ → ℝ := fun n ↦ q - (q - r₁) / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b n ∈ Ioo r₁ q := fun n ↦
    ⟨by dsimp [b]; linarith [div_lt_self (sub_pos.mpr hr₁q) (by linarith : (1 : ℝ) < n + 2)],
      by dsimp [b]; linarith [div_pos (sub_pos.mpr hr₁q) (by positivity : (0 : ℝ) < n + 2)]⟩
  have hb_lim : Tendsto b atTop (𝓝 q) := by
    simpa only [b, sub_zero] using (tendsto_const_nhds (x := q)).sub
      ((tendsto_const_nhds (x := q - r₁)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hfi : ∀ n : ℕ, IntegrableOn (fun s ↦ (Real.sqrt (q - s))⁻¹) (Ioc r₁ (b n)) := fun n ↦ by
    have hc : ContinuousOn (fun s ↦ (Real.sqrt (q - s))⁻¹) (Icc r₁ (b n)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
        fun s hs ↦ Real.sqrt_ne_zero'.mpr (sub_pos.mpr (hs.2.trans_lt (hb_mem n).2))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm : ∀ n : ℕ, (∫ s in Ioc r₁ (b n), ‖(Real.sqrt (q - s))⁻¹‖) ≤
      2 * Real.sqrt (q - r₁) := fun n ↦ by
    rw [← intervalIntegral.integral_of_le (hb_mem n).1.le,
      intervalIntegral.integral_congr (g := fun s ↦ (Real.sqrt (q - s))⁻¹) fun _ _ ↦
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hd : ∀ s ∈ uIcc r₁ (b n),
        HasDerivAt (fun t ↦ -2 * Real.sqrt (q - t)) (Real.sqrt (q - s))⁻¹ s := fun s hs ↦ by
      rw [uIcc_of_le (hb_mem n).1.le] at hs
      have hsq : 0 < q - s := sub_pos.mpr (hs.2.trans_lt (hb_mem n).2)
      refine ((((hasDerivAt_id' s).const_sub q).sqrt hsq.ne').const_mul (-2 : ℝ)).congr_deriv ?_
      have hsq0 : Real.sqrt (q - s) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'; field_simp [hsq0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hb_mem n).1.le).mpr (hfi n))]
    linarith [Real.sqrt_nonneg (q - b n)]
  exact integrableOn_Ioc_of_intervalIntegral_norm_bounded_right hfi hb_lim
    (Eventually.of_forall hnorm)

private lemma integrableOn_div_z_right_of_bound {D z : ℝ → ℝ} {p q m r₁ δ : ℝ}
    (hpm : p < m) (hmr₁ : m ≤ r₁) (hr₁q : r₁ < q)
    (hD : ContinuousOn D (Icc p q)) (hz : ContinuousOn z (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz_neg : ∀ r ∈ Ioo p q, z r < 0)
    (hδ : 0 < δ) (hbnd : ∀ r ∈ Ioo r₁ q, z r / D r ≤ -δ) :
    IntegrableOn (fun s ↦ D s / z s) (Ioc m q) := by
  have hsub1 : Icc m r₁ ⊆ Ioo p q := fun s hs ↦ ⟨hpm.trans_le hs.1, hs.2.trans_lt hr₁q⟩
  have hint1 : IntegrableOn (fun s ↦ D s / z s) (Ioc m r₁) :=
    ((hD.mono (hsub1.trans Ioo_subset_Icc_self)).div
      (hz.mono (hsub1.trans Ioo_subset_Icc_self))
      fun s hs ↦ (hz_neg s (hsub1 hs)).ne).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub2 : Ioo r₁ q ⊆ Ioo p q := fun s hs ↦ ⟨(hpm.trans_le hmr₁).trans hs.1, hs.2⟩
  have hint2 : IntegrableOn (fun s ↦ D s / z s) (Ioo r₁ q) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top (((hD.mono (hsub2.trans
      Ioo_subset_Icc_self)).div (hz.mono (hsub2.trans Ioo_subset_Icc_self)) fun s hs ↦
      (hz_neg s (hsub2 hs)).ne).aestronglyMeasurable measurableSet_Ioo) (1 / δ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hDs := hD_pos s (hsub2 hs); have hzs := hz_neg s (hsub2 hs)
    have h1 : δ * D s ≤ -z s := by have h2 := hbnd s hs; rw [div_le_iff₀ hDs] at h2; linarith
    rw [Real.norm_eq_abs, abs_of_neg (div_neg_of_pos_of_neg hDs hzs), ← div_neg,
      div_le_div_iff₀ (neg_pos.mpr hzs) hδ]; nlinarith
  rw [← Ioc_union_Ioc_eq_Ioc hmr₁ hr₁q.le]
  exact hint1.union (hint2.congr_set_ae Ioo_ae_eq_Ioc.symm)

private lemma exists_bound_nhdsLT_of_tendsto_neg {F : ℝ → ℝ} {m q L : ℝ} (hmq : m < q)
    (hL : L < 0) (hlim : Tendsto F (𝓝[<] q) (𝓝 L)) :
    ∃ r₁ ∈ Ioo m q, ∃ δ > 0, ∀ r ∈ Ioo r₁ q, F r ≤ -δ := by
  obtain ⟨r₁', hr₁', hle⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (hlim.eventually (Iic_mem_nhds (show L < L / 2 by linarith)))
  let r₁ := (max m r₁' + q) / 2
  refine ⟨r₁, ⟨by dsimp [r₁]; linarith [le_max_left m r₁', max_lt hmq hr₁'],
    by dsimp [r₁]; linarith [max_lt hmq hr₁']⟩, -L / 2, by linarith, fun r hr ↦ ?_⟩
  have h1 : F r ≤ L / 2 := hle ⟨(le_max_right m r₁').trans
    (by dsimp [r₁] at hr; linarith [hr.1, max_lt hmq hr₁']), hr.2⟩
  linarith

/-- **Finite left quadrature bound under positive right reaction (`0 < g q`)**: if `D ∈ C¹[p, q]`
with `D > 0` on `(p, q)`, `h, g ∈ C⁰[p, q]`, and `0 < g q`, then every first-order flux
solution `z` has `BddBelow (quadratureDomain D z p q)`. -/
theorem bddBelow_quadratureDomain_of_pos_reaction {h D g z : ℝ → ℝ} {c p q : ℝ}
    (hpq : p < q) (hh : ContinuousOn h (Icc p q)) (hD : ContDiffOn ℝ 1 D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hgq : 0 < g q)
    (hz : IsFirstOrderFluxSol h D g c p q z) : BddBelow (quadratureDomain D z p q) := by
  let m := (p + q) / 2; have hpm : p < m := by dsimp [m]; linarith
  have hmq : m < q := by dsimp [m]; linarith
  refine (bddBelow_quadratureDomain_iff_integrableOn hpq hD.continuousOn hD_pos hz).mpr ?_
  have hDq_nonneg : 0 ≤ D q := ge_of_tendsto ((hD.continuousOn.continuousWithinAt
    (right_mem_Icc.mpr hpq.le)).mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self)))
    (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦ (hD_pos r hr).le)
  rcases lt_or_eq_of_le (hz.nonpos hpq (right_mem_Icc.mpr hpq.le)) with hzq_lt | hzq
  · exact ((hD.continuousOn.mono (Icc_subset_Icc_left hpm.le)).div
      (hz.continuousOn.mono (Icc_subset_Icc_left hpm.le)) fun r hr ↦ hr.2.eq_or_lt.elim
        (fun heq ↦ heq ▸ hzq_lt.ne) fun hrq ↦ hz.ne_zero ⟨hpm.trans_le hr.1, hrq⟩
      ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · rcases lt_or_eq_of_le hDq_nonneg with hDq_pos | hDq
    · let F : ℝ → ℝ := fun r ↦ 2 * z r * (h r - c) - 2 * D r * g r
      have hF_c : ContinuousOn F (Icc p q) :=
        ((continuousOn_const.mul hz.continuousOn).mul (hh.sub continuousOn_const)).sub
          ((continuousOn_const.mul hD.continuousOn).mul hg)
      let η := D q * g q; have hη : 0 < η := mul_pos hDq_pos hgq
      have hF_lim : Tendsto F (𝓝[<] q) (𝓝 (-2 * η)) :=
        (show F q = -2 * η by dsimp [F, η]; rw [hzq]; ring) ▸
        (hF_c.continuousWithinAt (right_mem_Icc.mpr hpq.le)).mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self))
      obtain ⟨r₁', hr₁', hF_le⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
        (hF_lim.eventually (Iic_mem_nhds (by linarith : -2 * η < -η)))
      let r₁ := max m r₁'
      have hmr₁ : m ≤ r₁ := le_max_left _ _; have hr₁q : r₁ < q := max_lt hmq hr₁'
      have hpr₁ : p < r₁ := hpm.trans_le hmr₁
      have hz_sq : ∀ r ∈ Ioo r₁ q, η * (q - r) ≤ z r ^ 2 := fun r hr ↦ by
        have hIcc : Icc r q ⊆ Icc p q := fun t ht ↦ ⟨(hpr₁.trans hr.1).le.trans ht.1, ht.2⟩
        have hanti : AntitoneOn (fun t ↦ z t ^ 2 + η * t) (Icc r q) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r q)
            (((hz.continuousOn.mono hIcc).pow 2).add (continuousOn_const.mul continuousOn_id))
            (f' := fun t ↦ F t + η) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
          · rw [interior_Icc] at ht
            have hd := ((hz.hasDerivAt_half_sq ⟨hpr₁.trans (hr.1.trans ht.1), ht.2⟩).const_mul
              2).add ((hasDerivAt_id' t).const_mul η)
            exact ((hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)
              ).congr_deriv (by dsimp [F]; ring)).hasDerivWithinAt
          · rw [interior_Icc] at ht
            have h1 : F t ≤ -η := hF_le ⟨(le_max_right m r₁').trans (hr.1.le.trans ht.1.le), ht.2⟩
            linarith
        have hle := hanti (left_mem_Icc.mpr hr.2.le) (right_mem_Icc.mpr hr.2.le) hr.2.le
        dsimp only at hle; rw [hzq] at hle; linarith
      obtain ⟨C_D, hCD⟩ := isCompact_Icc.exists_bound_of_continuousOn hD.continuousOn
      have hint2_oo : IntegrableOn (fun s ↦ D s / z s) (Ioo r₁ q) := by
        refine ((integrableOn_inv_sqrt_sub hr₁q).mono_set Ioo_subset_Ioc_self |>.const_mul
          (|C_D| / Real.sqrt η)).mono' (((hD.continuousOn.mono (Ioo_subset_Icc_self.trans
            (Icc_subset_Icc_left hpr₁.le))).div (hz.continuousOn.mono (Ioo_subset_Icc_self.trans
            (Icc_subset_Icc_left hpr₁.le))) fun s hs ↦ hz.ne_zero ⟨hpr₁.trans hs.1, hs.2⟩
            ).aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_oo : s ∈ Ioo p q := ⟨hpr₁.trans hs.1, hs.2⟩
        have hsq : Real.sqrt η * Real.sqrt (q - s) ≤ -z s := by
          rw [← Real.sqrt_mul hη.le, ← abs_of_neg (hz.neg hs_oo), ← Real.sqrt_sq_eq_abs (z s)]
          exact Real.sqrt_le_sqrt (hz_sq s hs)
        have h1 : |D s| ≤ |C_D| :=
          (Real.norm_eq_abs _ ▸ hCD s (Ioo_subset_Icc_self hs_oo)).trans (le_abs_self _)
        rw [Real.norm_eq_abs, abs_div]
        calc |D s| / |z s| ≤ |C_D| / (Real.sqrt η * Real.sqrt (q - s)) := by
              rw [abs_of_neg (hz.neg hs_oo)]
              exact div_le_div₀ (abs_nonneg _) h1 (mul_pos (Real.sqrt_pos.mpr hη)
                (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))) hsq
          _ = |C_D| / Real.sqrt η * (Real.sqrt (q - s))⁻¹ := by ring
      have hsub1 : Icc m r₁ ⊆ Ioo p q := fun s hs ↦ ⟨hpm.trans_le hs.1, hs.2.trans_lt hr₁q⟩
      have hint1 : IntegrableOn (fun s ↦ D s / z s) (Ioc m r₁) :=
        ((hD.continuousOn.mono (hsub1.trans Ioo_subset_Icc_self)).div
          (hz.continuousOn.mono (hsub1.trans Ioo_subset_Icc_self))
          fun s hs ↦ hz.ne_zero (hsub1 hs)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← Ioc_union_Ioc_eq_Ioc hmr₁ hr₁q.le]
      exact hint1.union (hint2_oo.congr_set_ae Ioo_ae_eq_Ioc.symm)
    · have hDq' : D q = 0 := hDq.symm
      have h_all := tendsto_flux_div_diffusivity_of_contDiffOn hpq hh hD hg hD_pos hz hDq' hgq
      have hd_le : derivWithin D (Icc p q) q ≤ 0 := by
        have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp ((hD.differentiableOn one_ne_zero q
          (right_mem_Icc.mpr hpq.le)).hasDerivWithinAt)).mono_left
          (nhdsWithin_mono q (s := Ioo p q) (t := Icc p q \ {q})
            fun r hr ↦ ⟨Ioo_subset_Icc_self hr, ne_of_lt hr.2⟩)
        rw [nhdsWithin_Ioo_eq_nhdsLT hpq] at hslope
        refine le_of_tendsto (hslope.congr' (eventually_of_mem (Ioo_mem_nhdsLT hpq)
          fun _ _ ↦ rfl)) (eventually_of_mem (Ioo_mem_nhdsLT hpq) fun r hr ↦ ?_)
        rw [slope_def_field, hDq', sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hD_pos r hr).le (sub_nonpos.mpr hr.2.le)
      have hev_le : ∃ r₁ ∈ Ioo m q, ∃ δ > 0, ∀ r ∈ Ioo r₁ q, z r / D r ≤ -δ := by
        rcases lt_or_eq_of_le hd_le with hd_neg | hd0
        · exact exists_bound_nhdsLT_of_tendsto_neg hmq (div_neg_of_pos_of_neg hgq
            (quadRootMinus_neg (Or.inr (mul_neg_of_neg_of_pos hd_neg hgq)))) (h_all.2.1 hzq hd_neg)
        · by_cases hhc : h q < c
          · exact exists_bound_nhdsLT_of_tendsto_neg hmq (div_neg_of_pos_of_neg hgq
              (quadRootMinus_neg (Or.inl hhc))) (h_all.2.2.1 hzq hd0 hhc)
          · push Not at hhc
            obtain ⟨r₁', hr₁', hle⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
              ((h_all.2.2.2 hzq hd0 hhc).eventually (eventually_le_atBot (-1)))
            let r₁ := (max m r₁' + q) / 2
            refine ⟨r₁, ⟨by dsimp [r₁]; linarith [le_max_left m r₁', max_lt hmq hr₁'],
              by dsimp [r₁]; linarith [max_lt hmq hr₁']⟩, 1, zero_lt_one, fun r hr ↦ ?_⟩
            have h1 : z r / D r ≤ -1 := hle ⟨(le_max_right m r₁').trans
              (by dsimp [r₁] at hr; linarith [hr.1, max_lt hmq hr₁']), hr.2⟩
            linarith
      obtain ⟨r₁, hr₁, δ, hδ, hbnd⟩ := hev_le
      exact integrableOn_div_z_right_of_bound hpm hr₁.1.le hr₁.2 hD.continuousOn hz.continuousOn
        hD_pos (fun r hr ↦ hz.neg hr) hδ hbnd

private lemma image_Ioo_eq_of_boundedTW {p q ξ_L ξ_R : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hpq : p < q) (hξ : ξ_L < ξ_R)
    (hφ : IsKirchhoffTWSol p q hpq.le f D g c (Ioo ξ_L ξ_R) φ)
    (hanti : AntitoneOn φ (Ioo ξ_L ξ_R)) (hleft : Tendsto φ (𝓝[>] ξ_L) (𝓝 q))
    (hright : Tendsto φ (𝓝[<] ξ_R) (𝓝 p)) (hg_pos : ∀ r ∈ Icc p q, 0 < g r) :
    φ '' Ioo ξ_L ξ_R = Ioo p q := by
  ext r; constructor
  · rintro ⟨ξ₀, hξ₀, rfl⟩; have hmem := hφ.1.2.1 ξ₀ hξ₀
    refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
    · refine not_isDegenerateTWSol_of_constant_on_Ioo hξ₀.2 (Ioo_subset_Ioo_left hξ₀.1.le)
        (fun τ hτ ↦ le_antisymm (heq ▸ hanti hξ₀ ⟨hξ₀.1.trans hτ.1, hτ.2⟩ hτ.1.le)
          (hφ.1.2.1 τ ⟨hξ₀.1.trans hτ.1, hτ.2⟩).1)
        (hg_pos p (left_mem_Icc.mpr hpq.le)).ne' hφ.1
    · refine not_isDegenerateTWSol_of_constant_on_Ioo hξ₀.1 (Ioo_subset_Ioo_right hξ₀.2.le)
        (fun τ hτ ↦ le_antisymm (hφ.1.2.1 τ ⟨hτ.1, hτ.2.trans hξ₀.2⟩).2
          (heq ▸ hanti ⟨hτ.1, hτ.2.trans hξ₀.2⟩ hξ₀ hτ.2.le))
        (hg_pos q (right_mem_Icc.mpr hpq.le)).ne' hφ.1
  · intro hr
    obtain ⟨ξ₁, hξ₁_gt, hξ₁_mem⟩ :=
      ((hleft.eventually (Ioi_mem_nhds hr.2)).and (Ioo_mem_nhdsGT hξ)).exists
    obtain ⟨ξ₂, hξ₂_lt, hξ₂_mem⟩ :=
      ((hright.eventually (Iio_mem_nhds hr.1)).and (Ioo_mem_nhdsLT hξ)).exists
    have h12 : ξ₁ ≤ ξ₂ := by by_contra! hlt; linarith [hanti hξ₂_mem hξ₁_mem hlt.le]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' h12
      (hφ.1.1.mono (Icc_subset_Ioo hξ₁_mem.1 hξ₂_mem.2)) ⟨hξ₂_lt.le, hξ₁_gt.le⟩
    exact ⟨ξ, Icc_subset_Ioo hξ₁_mem.1 hξ₂_mem.2 hξ_mem, hξ_eq⟩

private lemma quadratureDomain_eq_Ioo_of_bounded {p q : ℝ} {h D g z : ℝ → ℝ} {c : ℝ}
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

/-- **`[BCM1, Prop 4.2]` finite-interval zero-flux traveling-wave threshold**: when `D > 0` on
`(p, q)`, `D p = 0`, and `g > 0` on `[p, q]`, there exists a threshold speed `c_star` such that
an antitone finite-interval Kirchhoff traveling wave on `(ξ_L, ξ_R)` connecting `q` at `ξ_L⁺` to
`p` at `ξ_R⁻` with zero limiting fluxes at both endpoints exists if and only if `c_star ≤ c`;
every such profile satisfies `deriv φ < 0` on `(ξ_L, ξ_R)` and is unique up to horizontal
translation. -/
theorem exists_unique_boundedTW_zero_flux_iff {p q : ℝ} (hpq : p < q) {f h D g : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc p q))
    (hf_deriv : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ)
    (hD1 : ContDiffOn ℝ 1 D (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hDp : D p = 0)
    (hg_pos : ∀ r ∈ Icc p q, 0 < g r) :
    ∃ c_star : ℝ,
      (∀ c : ℝ, (∃ (ξ_L ξ_R : ℝ) (φ : ℝ → ℝ), ξ_L < ξ_R ∧
          IsKirchhoffTWSol p q hpq.le f D g c (Ioo ξ_L ξ_R) φ ∧
          AntitoneOn φ (Ioo ξ_L ξ_R) ∧
          Tendsto φ (𝓝[>] ξ_L) (𝓝 q) ∧ Tendsto φ (𝓝[<] ξ_R) (𝓝 p) ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_L) (𝓝 0) ∧
          Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_R) (𝓝 0)) ↔ c_star ≤ c) ∧
      (∀ (c ξ_L ξ_R : ℝ) (φ : ℝ → ℝ), ξ_L < ξ_R →
        IsKirchhoffTWSol p q hpq.le f D g c (Ioo ξ_L ξ_R) φ →
        AntitoneOn φ (Ioo ξ_L ξ_R) →
        Tendsto φ (𝓝[>] ξ_L) (𝓝 q) → Tendsto φ (𝓝[<] ξ_R) (𝓝 p) →
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_L) (𝓝 0) →
        Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_R) (𝓝 0) →
        ∀ ξ ∈ Ioo ξ_L ξ_R, deriv φ ξ < 0) ∧
      (∀ (c ξ_L1 ξ_R1 ξ_L2 ξ_R2 : ℝ) (φ₁ φ₂ : ℝ → ℝ),
        ξ_L1 < ξ_R1 → ξ_L2 < ξ_R2 →
        IsKirchhoffTWSol p q hpq.le f D g c (Ioo ξ_L1 ξ_R1) φ₁ →
        AntitoneOn φ₁ (Ioo ξ_L1 ξ_R1) →
        Tendsto φ₁ (𝓝[>] ξ_L1) (𝓝 q) → Tendsto φ₁ (𝓝[<] ξ_R1) (𝓝 p) →
        Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[>] ξ_L1) (𝓝 0) →
        Tendsto (fun ξ ↦ D (φ₁ ξ) * deriv φ₁ ξ) (𝓝[<] ξ_R1) (𝓝 0) →
        IsKirchhoffTWSol p q hpq.le f D g c (Ioo ξ_L2 ξ_R2) φ₂ →
        AntitoneOn φ₂ (Ioo ξ_L2 ξ_R2) →
        Tendsto φ₂ (𝓝[>] ξ_L2) (𝓝 q) → Tendsto φ₂ (𝓝[<] ξ_R2) (𝓝 p) →
        Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[>] ξ_L2) (𝓝 0) →
        Tendsto (fun ξ ↦ D (φ₂ ξ) * deriv φ₂ ξ) (𝓝[<] ξ_R2) (𝓝 0) →
        ξ_R1 - ξ_L1 = ξ_R2 - ξ_L2 ∧
          ∀ ξ ∈ Ioo ξ_L1 ξ_R1, φ₁ ξ = φ₂ (ξ + (ξ_L2 - ξ_L1))) := by
  have hh : ContinuousOn h (Icc p q) :=
    (hf1.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) le_rfl).congr fun ρ hρ ↦
      ((hf_deriv ρ hρ).derivWithin ((uniqueDiffOn_Icc hpq) ρ hρ)).symm
  have hdg : ∀ r ∈ Ioo p q, 0 < D r * g r := fun r hr ↦
    mul_pos (hD_pos r hr) (hg_pos r (Ioo_subset_Icc_self hr))
  have hIcc : Icc p q ∈ 𝓝[Ici p] p := Icc_mem_nhdsGE hpq
  have hdg_top : Real.upperRightDini (fun r ↦ D r * g r) p < ⊤ :=
    upperRightDini_mul_lt_top_of_hasDerivWithinAt_zero hDp
      (((hD1.differentiableOn one_ne_zero p (left_mem_Icc.mpr hpq.le)).hasDerivWithinAt
        ).mono_of_mem_nhdsWithin hIcc)
      ((hg.continuousWithinAt (left_mem_Icc.mpr hpq.le)).mono_left (nhdsWithin_le_iff.mpr hIcc))
  obtain ⟨c_star, -, -, -, -, h_sf_iff, -⟩ := exists_singularFlux_threshold hpq hf_deriv hh
    hD1.continuousOn hg hdg (by rw [hDp, zero_mul]) hdg_top
  have h_setup : ∀ {c ξ_L ξ_R : ℝ} {φ : ℝ → ℝ}, ξ_L < ξ_R →
      IsKirchhoffTWSol p q hpq.le f D g c (Ioo ξ_L ξ_R) φ → AntitoneOn φ (Ioo ξ_L ξ_R) →
      Tendsto φ (𝓝[>] ξ_L) (𝓝 q) → Tendsto φ (𝓝[<] ξ_R) (𝓝 p) →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ_L) (𝓝 0) →
      Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ_R) (𝓝 0) →
      (φ '' Ioo ξ_L ξ_R = Ioo p q) ∧ (∀ ξ ∈ Ioo ξ_L ξ_R, deriv φ ξ < 0) ∧
        IsClassicalTWOn p q h D g c (Ioo ξ_L ξ_R) φ ∧
        (∀ ξ ∈ Ioo ξ_L ξ_R, singularFlux p q h D g c 0 (φ ξ) = D (φ ξ) * deriv φ ξ) ∧
        singularFlux p q h D g c 0 p = 0 := by
    intro c ξ_L ξ_R φ hξ hφ hanti hleft hright hflux_L hflux_R
    have him := image_Ioo_eq_of_boundedTW hpq hξ hφ hanti hleft hright hg_pos
    have hD_ne : ∀ ξ ∈ Ioo ξ_L ξ_R, D (φ ξ) ≠ 0 := fun ξ hξ' ↦
      (hD_pos (φ ξ) (by rw [← him]; exact ⟨ξ, hξ', rfl⟩)).ne'
    have hg_ne : ∀ ξ ∈ Ioo ξ_L ξ_R, g (φ ξ) ≠ 0 := fun ξ hξ' ↦
      (hg_pos (φ ξ) (Ioo_subset_Icc_self (by rw [← him]; exact ⟨ξ, hξ', rfl⟩))).ne'
    have hneg := deriv_neg_of_isKirchhoffTWSol_antitoneOn hpq isOpen_Ioo hf1 hf_deriv hD1 hg
      hφ hanti hD_ne hg_ne
    have hcl := (contDiffOn_two_of_isKirchhoffTWSol hpq isOpen_Ioo Subset.rfl hf1 hf_deriv hD1 hg
      hφ hD_ne).isClassicalTWOn isOpen_Ioo hh hD1.continuousOn hg
    obtain ⟨z, hzsol, hz_eq, hzp_lim, hzq_lim⟩ := exists_isFirstOrderFluxSol_of_isKirchhoffTWSol
      hpq isOpen_Ioo (isConnected_Ioo hξ) hf1 hf_deriv hD1 hg Subset.rfl hh hD_pos hφ hneg him
    have hstrict := strictAntiOn_of_isConnected_deriv_neg (isConnected_Ioo hξ) hcl.2.1 hneg
    have heq_sf := eqOn_singularFlux hpq hh hD1.continuousOn hg hdg c le_rfl hzsol.1 hzsol.2
      (tendsto_nhds_unique ((tendsto_comp_invFunOn_nhdsLT_Ioo_iff hξ hstrict him).mp hzq_lim)
        hflux_L)
    refine ⟨him, hneg, hcl, fun ξ hξ' ↦ ?_, ?_⟩
    · rw [← heq_sf (Ioo_subset_Icc_self (by rw [← him]; exact ⟨ξ, hξ', rfl⟩)), hz_eq ξ hξ']
    · rw [← heq_sf (left_mem_Icc.mpr hpq.le), tendsto_nhds_unique
        ((tendsto_comp_invFunOn_nhdsGT_Ioo_iff hξ hstrict him).mp hzp_lim) hflux_R]
  refine ⟨c_star, fun c ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨ξ_L, ξ_R, φ, hξ, hφ, hanti, hleft, hright, hflux_L, hflux_R⟩
    exact (h_sf_iff c).mp (h_setup hξ hφ hanti hleft hright hflux_L hflux_R).2.2.2.2
  · intro hc; let z := singularFlux p q h D g c 0
    have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c le_rfl
    have hzsol : IsFirstOrderFluxSol h D g c p q z := ⟨hzs.1, hzs.2.1⟩
    let J := quadratureDomain D z p q; let ξ_L := sInf J; let ξ_R := sSup J
    obtain ⟨hξL_lt, h0_lt_ξR, hJ_eq⟩ := quadratureDomain_eq_Ioo_of_bounded hpq hD1.continuousOn
      hD_pos hzsol (bddBelow_quadratureDomain_of_pos_reaction hpq hh hD1 hg hD_pos
        (hg_pos q (right_mem_Icc.mpr hpq.le)) hzsol)
      (bddAbove_quadratureDomain_of_pos_reaction hpq hh hD1 hg hD_pos
        (hg_pos p (left_mem_Icc.mpr hpq.le)) hzsol)
    let φ := profileOfFlux D z p q
    have hleft := tendsto_profileOfFlux_nhdsGT_of_bddBelow hpq hD1.continuousOn hD_pos hzsol
      (bddBelow_quadratureDomain_of_pos_reaction hpq hh hD1 hg hD_pos
        (hg_pos q (right_mem_Icc.mpr hpq.le)) hzsol)
    have hright := tendsto_profileOfFlux_nhdsLT_of_bddAbove hpq hD1.continuousOn hD_pos hzsol
      (bddAbove_quadratureDomain_of_pos_reaction hpq hh hD1 hg hD_pos
        (hg_pos p (left_mem_Icc.mpr hpq.le)) hzsol)
    have hmem_J : ∀ {ξ}, ξ ∈ Ioo ξ_L ξ_R → ξ ∈ quadratureDomain D z p q :=
      fun {ξ} hξ ↦ hJ_eq ▸ hξ
    refine ⟨ξ_L, ξ_R, φ, hξL_lt.trans h0_lt_ξR, hJ_eq ▸ isKirchhoffTWSol_profileOfFlux hpq hf_deriv
      (fun ρ hρ ↦ (hf_deriv ρ hρ).continuousWithinAt) hh hD1.continuousOn hg hD_pos hzsol,
      hJ_eq ▸ (strictAntiOn_of_isConnected_deriv_neg (isConnected_quadratureDomain hpq
        hD1.continuousOn hzsol) (fun ξ hξ ↦ (hasDerivAt_profileOfFlux hpq hD1.continuousOn hD_pos
          hzsol hξ).differentiableAt) fun ξ hξ ↦ deriv_profileOfFlux_neg hpq hD1.continuousOn
        hD_pos hzsol hξ).antitoneOn, hleft, hright, ?_, ?_⟩
    · rw [← hzs.2.2]
      exact ((hzs.1.continuousWithinAt (right_mem_Icc.mpr hpq.le)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hleft, eventually_of_mem (Ioo_mem_nhdsGT hξL_lt) fun ξ hξ ↦
          Ioo_subset_Icc_self (profileOfFlux_mem_Ioo D z p q (hmem_J ⟨hξ.1, hξ.2.trans h0_lt_ξR⟩))
          ⟩)).congr' (eventually_of_mem (Ioo_mem_nhdsGT hξL_lt) fun ξ hξ ↦
            (mul_deriv_profileOfFlux_eq hpq hD1.continuousOn hD_pos hzsol
              (hmem_J ⟨hξ.1, hξ.2.trans h0_lt_ξR⟩)).symm)
    · rw [← (h_sf_iff c).mpr hc]
      exact ((hzs.1.continuousWithinAt (left_mem_Icc.mpr hpq.le)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hright, eventually_of_mem (Ioo_mem_nhdsLT h0_lt_ξR) fun ξ hξ ↦
          Ioo_subset_Icc_self (profileOfFlux_mem_Ioo D z p q (hmem_J ⟨hξL_lt.trans hξ.1, hξ.2⟩))
          ⟩)).congr' (eventually_of_mem (Ioo_mem_nhdsLT h0_lt_ξR) fun ξ hξ ↦
            (mul_deriv_profileOfFlux_eq hpq hD1.continuousOn hD_pos hzsol
              (hmem_J ⟨hξL_lt.trans hξ.1, hξ.2⟩)).symm)
  · intro c ξ_L ξ_R φ hξ hφ hanti hleft hright hflux_L hflux_R
    exact (h_setup hξ hφ hanti hleft hright hflux_L hflux_R).2.1
  · intro c ξ_L1 ξ_R1 ξ_L2 ξ_R2 φ₁ φ₂ hξ1 hξ2 hφ1 ha1 hl1 hr1 hfl1 hfr1 hφ2 ha2 hl2 hr2 hfl2 hfr2
    obtain ⟨him1, hneg1, hcl1, hz1, -⟩ := h_setup hξ1 hφ1 ha1 hl1 hr1 hfl1 hfr1
    obtain ⟨him2, hneg2, hcl2, hz2, -⟩ := h_setup hξ2 hφ2 ha2 hl2 hr2 hfl2 hfr2
    have hzs := singularFlux_spec hpq hh hD1.continuousOn hg hdg c le_rfl
    exact shift_eq_Ioo_of_eqOn_flux hpq hξ1 hξ2 hD1.continuousOn hD_pos hcl1 hneg1 him1 hcl2 hneg2
      him2 ⟨hzs.1, hzs.2.1⟩ hz1 hz2

end UniformBounds
end ODE
end
