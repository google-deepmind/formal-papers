module

public import PaperLib.Analysis.PDE.NonlocalEnergy.Kernels
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volume-Constrained Nonlocal Energy Submodules, Spaces, and Energy Form

This module defines the volume-constrained nonlocal energy submodule and space carrier on
$L^2(\widetilde{\Omega}_{\delta})$ together with its symmetric bilinear energy form:

* `NonlocalPDE.nonlocalEnergySubmodule`: the linear subspace of
  $L^2(\widetilde{\Omega}_{\delta})$ vanishing almost everywhere on the interaction collar
  $\Omega_{\delta}$ with finite nonlocal Gagliardo-type energy.
* `NonlocalPDE.NonlocalEnergySpace`: the wrapper structure over `nonlocalEnergySubmodule`
  carrying `AddCommGroup`, `Module ℝ`, `CoeFun`, `mkOfMem`, and `norm_toLp_restrict_Omega_eq`.
* `NonlocalPDE.nonlocalEnergyForm`: the symmetric nonnegative bilinear energy form
  $\mathcal{E}_{\delta, \gamma}(u, v)$ with bilinearity and integrability APIs.

## Main declarations

* `NonlocalPDE.nonlocalEnergySubmodule`, `NonlocalPDE.mem_nonlocalEnergySubmodule_iff`,
  `NonlocalPDE.integrable_nonlocalEnergy_sq`, `NonlocalPDE.mem_nonlocalEnergySubmodule_of_bdd`.
* `NonlocalPDE.NonlocalEnergySpace`, `NonlocalPDE.NonlocalEnergySpace.toLp`,
  `NonlocalPDE.NonlocalEnergySpace.ofSubtype`, `NonlocalPDE.NonlocalEnergySpace.mkOfMem`,
  `NonlocalPDE.NonlocalEnergySpace.toLp_injective`,
  `NonlocalPDE.NonlocalEnergySpace.norm_toLp_restrict_Omega_eq`.
* `NonlocalPDE.nonlocalEnergyForm`, `NonlocalPDE.nonlocalEnergyForm_comm`,
  `NonlocalPDE.nonlocalEnergyForm_self_nonneg`, `NonlocalPDE.integrable_nonlocalEnergy_mul`,
  `NonlocalPDE.nonlocalEnergyForm_add_left`, `NonlocalPDE.nonlocalEnergyForm_add_right`,
  `NonlocalPDE.nonlocalEnergyForm_smul_left`, `NonlocalPDE.nonlocalEnergyForm_smul_right`,
  `NonlocalPDE.nonlocalEnergyForm_sub_left`.

## References

* Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, John T. Foster, *A Petrov-Galerkin
  method for nonlocal convection-dominated diffusion problems*, arXiv:2107.07080 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPDE

open _root_.MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal

section EnergySubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem add_sq_le_four_max {a b : ℝ} :
    (a + b) ^ 2 ≤ if |b| ≤ |a| then 4 * a ^ 2 else 4 * b ^ 2 := by
  split_ifs with h
  · have h1 : |a + b| ≤ 2 * |a| := (abs_add_le a b).trans (by linarith)
    calc (a + b) ^ 2 = |a + b| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * |a|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 4 * a ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  · have hlt : |a| ≤ |b| := (lt_of_not_ge h).le
    have h1 : |a + b| ≤ 2 * |b| := (abs_add_le a b).trans (by linarith)
    calc (a + b) ^ 2 = |a + b| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * |b|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 4 * b ^ 2 := by rw [mul_pow, sq_abs]; norm_num

private theorem ofReal_mul_add_sq_le {K a b : ℝ} (h : (a + b) ^ 2 ≤ 4 * a ^ 2) :
    ENNReal.ofReal (K * (a + b) ^ 2) ≤ 4 * ENNReal.ofReal (K * a ^ 2) := by
  rcases le_or_gt K 0 with hK | hK
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg _))]
    exact _root_.zero_le
  · calc ENNReal.ofReal (K * (a + b) ^ 2)
        ≤ ENNReal.ofReal (4 * (K * a ^ 2)) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = 4 * ENNReal.ofReal (K * a ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private theorem lintegral_energy_add_lt_top {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ}
    {u v : Lp ℝ 2 (volume.restrict (extendedDomain Ω δ))}
    (hu : ∫⁻ z : E × E, ENNReal.ofReal
      (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
      ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) < ⊤)
    (hv : ∫⁻ z : E × E, ENNReal.ofReal
      (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (v z.2 - v z.1) ^ 2)
      ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) < ⊤) :
    ∫⁻ z : E × E, ENNReal.ofReal
      (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * ((u + v) z.2 - (u + v) z.1) ^ 2)
      ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) <
      ⊤ := by
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  let K : E × E → ℝ := fun z ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖
  let u_m : E → ℝ := (Lp.aestronglyMeasurable u).mk u
  let v_m : E → ℝ := (Lp.aestronglyMeasurable v).mk v
  have hu_ae : u =ᵐ[μ_ext] u_m := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hv_ae : v =ᵐ[μ_ext] v_m := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hu_m : Measurable u_m := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hv_m : Measurable v_m := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  let a : E × E → ℝ := fun z ↦ u_m z.2 - u_m z.1
  let b : E × E → ℝ := fun z ↦ v_m z.2 - v_m z.1
  have ha_m : Measurable a := (hu_m.comp measurable_snd).sub (hu_m.comp measurable_fst)
  have hb_m : Measurable b := (hv_m.comp measurable_snd).sub (hv_m.comp measurable_fst)
  let A : Set (E × E) := {z | |b z| ≤ |a z|}
  have hA_meas : MeasurableSet A := measurableSet_le hb_m.norm ha_m.norm
  have hae_sum :
      (fun z : E × E ↦ ENNReal.ofReal (K z * ((u + v) z.2 - (u + v) z.1) ^ 2)) =ᵐ[ν]
      fun z : E × E ↦ ENNReal.ofReal (K z * (a z + b z) ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u v),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add u v),
      Measure.quasiMeasurePreserving_fst.ae hu_ae, Measure.quasiMeasurePreserving_snd.ae hu_ae,
      Measure.quasiMeasurePreserving_fst.ae hv_ae,
      Measure.quasiMeasurePreserving_snd.ae hv_ae] with z h1 h2 hu1 hu2 hv1 hv2
    simp only [a, b, h1, h2, Pi.add_apply, hu1, hu2, hv1, hv2]; ring_nf
  have hae_u : (fun z : E × E ↦ ENNReal.ofReal (K z * (u z.2 - u z.1) ^ 2)) =ᵐ[ν]
      fun z : E × E ↦ ENNReal.ofReal (K z * (a z) ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu_ae,
      Measure.quasiMeasurePreserving_snd.ae hu_ae] with z hu1 hu2
    simp only [a, hu1, hu2]
  have hae_v : (fun z : E × E ↦ ENNReal.ofReal (K z * (v z.2 - v z.1) ^ 2)) =ᵐ[ν]
      fun z : E × E ↦ ENNReal.ofReal (K z * (b z) ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv_ae,
      Measure.quasiMeasurePreserving_snd.ae hv_ae] with z hv1 hv2
    simp only [b, hv1, hv2]
  have hlt1 : (4 : ℝ≥0∞) * ∫⁻ z : E × E, ENNReal.ofReal (K z * (a z) ^ 2) ∂ν < ⊤ := by
    rw [← lintegral_congr_ae hae_u]; exact ENNReal.mul_lt_top (by simp) hu
  have hlt2 : (4 : ℝ≥0∞) * ∫⁻ z : E × E, ENNReal.ofReal (K z * (b z) ^ 2) ∂ν < ⊤ := by
    rw [← lintegral_congr_ae hae_v]; exact ENNReal.mul_lt_top (by simp) hv
  calc ∫⁻ z : E × E, ENNReal.ofReal (K z * ((u + v) z.2 - (u + v) z.1) ^ 2) ∂ν
      = ∫⁻ z : E × E, ENNReal.ofReal (K z * (a z + b z) ^ 2) ∂ν := lintegral_congr_ae hae_sum
    _ = (∫⁻ z in A, ENNReal.ofReal (K z * (a z + b z) ^ 2) ∂ν) +
        (∫⁻ z in Aᶜ, ENNReal.ofReal (K z * (a z + b z) ^ 2) ∂ν) :=
        (lintegral_add_compl _ hA_meas).symm
    _ ≤ (∫⁻ z in A, 4 * ENNReal.ofReal (K z * (a z) ^ 2) ∂ν) +
        (∫⁻ z in Aᶜ, 4 * ENNReal.ofReal (K z * (b z) ^ 2) ∂ν) :=
        add_le_add
          (setLIntegral_mono' hA_meas fun z hz ↦ ofReal_mul_add_sq_le
            (by simpa [show |b z| ≤ |a z| from hz] using
              (add_sq_le_four_max (a := a z) (b := b z))))
          (setLIntegral_mono' hA_meas.compl fun z hz ↦ by
            have h' : (b z + a z) ^ 2 ≤ 4 * (b z) ^ 2 := by
              rw [add_comm (b z) (a z)]
              simpa [show ¬(|b z| ≤ |a z|) from hz] using
                (add_sq_le_four_max (a := a z) (b := b z))
            simpa [add_comm (b z) (a z)] using ofReal_mul_add_sq_le (K := K z) h')
    _ ≤ (∫⁻ z, 4 * ENNReal.ofReal (K z * (a z) ^ 2) ∂ν) +
        (∫⁻ z, 4 * ENNReal.ofReal (K z * (b z) ^ 2) ∂ν) :=
        add_le_add (setLIntegral_le_lintegral _ _) (setLIntegral_le_lintegral _ _)
    _ = 4 * (∫⁻ z, ENNReal.ofReal (K z * (a z) ^ 2) ∂ν) +
        4 * (∫⁻ z, ENNReal.ofReal (K z * (b z) ^ 2) ∂ν) := by
        rw [lintegral_const_mul' 4 _ (by simp), lintegral_const_mul' 4 _ (by simp)]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hlt1, hlt2⟩

/-- Submodule of $L^2(\widetilde{\Omega}_{\delta})$ consisting of functions vanishing almost
everywhere on the interaction collar $\Omega_{\delta}$ with finite nonlocal diffusive energy. -/
def nonlocalEnergySubmodule (Ω : Set E) (δ : ℝ) (γ : ℝ → ℝ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (extendedDomain Ω δ))) where
  carrier := {u : Lp ℝ 2 (volume.restrict (extendedDomain Ω δ)) |
    (u =ᵐ[volume.restrict (interactionDomain Ω δ)] 0) ∧
    (∫⁻ z : E × E, ENNReal.ofReal
      (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
      ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) < ⊤)}
  zero_mem' := by
    let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
    have h0_ext : (0 : Lp ℝ 2 μ_ext) =ᵐ[μ_ext] 0 := Lp.coeFn_zero ℝ 2 μ_ext
    refine ⟨ae_mono (Measure.restrict_mono (interactionDomain_subset_extendedDomain Ω δ) le_rfl)
      h0_ext, ?_⟩
    have hae : (fun z : E × E ↦ ENNReal.ofReal (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
        ((0 : Lp ℝ 2 μ_ext) z.2 - (0 : Lp ℝ 2 μ_ext) z.1) ^ 2)) =ᵐ[μ_ext.prod μ_ext]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0_ext,
        Measure.quasiMeasurePreserving_snd.ae h0_ext] with z h1 h2
      rw [h1, h2, Pi.zero_apply, Pi.zero_apply, sub_zero, zero_pow two_ne_zero, mul_zero,
        ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hae, lintegral_zero]
    exact ENNReal.zero_lt_top
  add_mem' {u v} hu hv := by
    let μ_int : Measure E := volume.restrict (interactionDomain Ω δ)
    have hadd_ae : (⇑(u + v)) =ᵐ[μ_int] (⇑u + ⇑v) := ae_mono
      (Measure.restrict_mono (interactionDomain_subset_extendedDomain Ω δ) le_rfl)
      (Lp.coeFn_add u v)
    refine ⟨?_, lintegral_energy_add_lt_top hu.2 hv.2⟩
    filter_upwards [hadd_ae, hu.1, hv.1] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3, Pi.zero_apply, add_zero]
  smul_mem' c {u} hu := by
    let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
    have hsmul_ext : (⇑(c • u)) =ᵐ[μ_ext] (c • ⇑u) := Lp.coeFn_smul c u
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_mono (Measure.restrict_mono
        (interactionDomain_subset_extendedDomain Ω δ) le_rfl) hsmul_ext, hu.1] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, Pi.zero_apply, smul_zero]
    · have hae : (fun z : E × E ↦ ENNReal.ofReal (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
          ((c • u) z.2 - (c • u) z.1) ^ 2)) =ᵐ[μ_ext.prod μ_ext]
          fun z : E × E ↦ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal
            (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsmul_ext,
          Measure.quasiMeasurePreserving_snd.ae hsmul_ext] with z h1 h2
        rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          ← ENNReal.ofReal_mul (sq_nonneg c)]
        congr 1; ring
      rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2

/-- Membership characterization for `nonlocalEnergySubmodule`. -/
@[simp, grind =]
theorem mem_nonlocalEnergySubmodule_iff {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ}
    {u : Lp ℝ 2 (volume.restrict (extendedDomain Ω δ))} :
    u ∈ nonlocalEnergySubmodule Ω δ γ ↔
      (u =ᵐ[volume.restrict (interactionDomain Ω δ)] 0) ∧
      (∫⁻ z : E × E, ENNReal.ofReal
        (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
        ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) <
        ⊤) := by rfl

/-- Product integrability of the nonlocal quadratic energy integrand for any element of
`nonlocalEnergySubmodule` when $\delta > 0$ and $\gamma$ is a normalized diffusive kernel. -/
theorem integrable_nonlocalEnergy_sq {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ} (hδ : 0 < δ)
    (hγ : IsNonlocalDiffKernel E γ) {u : Lp ℝ 2 (volume.restrict (extendedDomain Ω δ))}
    (hu : u ∈ nonlocalEnergySubmodule Ω δ γ) :
    Integrable
      (fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
      ((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) := by
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  have hu_ae : AEStronglyMeasurable u μ_ext := Lp.aestronglyMeasurable u
  have hdiff_ae : AEStronglyMeasurable (fun z : E × E ↦ u z.2 - u z.1) ν :=
    (hu_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hu_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hmeas : AEStronglyMeasurable
      (fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2) ν :=
    (hγ.measurable_comp_norm_sub hδ).aestronglyMeasurable.mul (hdiff_ae.pow 2)
  have hnn : 0 ≤ᵐ[ν]
      fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2 :=
    Filter.Eventually.of_forall fun z ↦
      mul_nonneg (nonlocalDiffKernelScaled_nonneg E hγ.nonneg δ ‖z.2 - z.1‖) (sq_nonneg _)
  exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr (mem_nonlocalEnergySubmodule_iff.mp hu).2⟩

/-- Sufficient condition for membership in `nonlocalEnergySubmodule`: on a bounded domain
$\Omega$, any $L^2(\widetilde{\Omega}_{\delta})$ function vanishing almost everywhere on
$\Omega_{\delta}$ belongs to the nonlocal energy space whenever $\delta > 0$ and $\gamma$ is
bounded above on $[0, 1]$. -/
theorem mem_nonlocalEnergySubmodule_of_bdd {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ} (hδ : 0 < δ)
    (hΩ : Bornology.IsBounded Ω) (M : ℝ) (hγ_bdd : ∀ r ∈ Set.Icc (0 : ℝ) 1, γ r ≤ M)
    {u : Lp ℝ 2 (volume.restrict (extendedDomain Ω δ))}
    (hu : u =ᵐ[volume.restrict (interactionDomain Ω δ)] 0) :
    u ∈ nonlocalEnergySubmodule Ω δ γ := by
  rw [mem_nonlocalEnergySubmodule_iff]
  refine ⟨hu, ?_⟩
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  have _ : IsFiniteMeasure μ_ext :=
    isFiniteMeasure_restrict.mpr (isBounded_extendedDomain hΩ δ).measure_lt_top.ne
  let C : ℝ := (1 / δ ^ (Module.finrank ℝ E + 2)) * max M 0
  have hC_nn : 0 ≤ C := mul_nonneg (one_div_nonneg.mpr (pow_nonneg hδ.le _)) (le_max_right M 0)
  have hK_le : ∀ z : E × E, nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ ≤ C := fun z ↦ by
    rw [nonlocalDiffKernelScaled_def]; split_ifs with h
    · exact mul_le_mul_of_nonneg_left
        ((hγ_bdd _ ⟨div_nonneg (norm_nonneg _) hδ.le, (div_le_one hδ).mpr h.2⟩).trans
          (le_max_left M 0))
        (one_div_nonneg.mpr (pow_nonneg hδ.le _))
    · exact hC_nn
  have hpoint : ∀ z : E × E,
      ENNReal.ofReal (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2) ≤
      ENNReal.ofReal C * ENNReal.ofReal (2 * (u z.2) ^ 2 + 2 * (u z.1) ^ 2) := fun z ↦ by
    have hsq : (u z.2 - u z.1) ^ 2 ≤ 2 * (u z.2) ^ 2 + 2 * (u z.1) ^ 2 := by
      nlinarith [sq_nonneg (u z.2 + u z.1)]
    have hprod : nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2 ≤
        C * (2 * (u z.2) ^ 2 + 2 * (u z.1) ^ 2) := by
      rcases le_or_gt (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖) 0 with hK | hK
      · exact (mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg _)).trans
          (mul_nonneg hC_nn (by positivity))
      · exact mul_le_mul (hK_le z) hsq (sq_nonneg _) hC_nn
    rw [← ENNReal.ofReal_mul hC_nn]; exact ENNReal.ofReal_le_ofReal hprod
  let f : E → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hu_m : Measurable f := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hae_m : u =ᵐ[μ_ext] f := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hf_lint : ∫⁻ x : E, ENNReal.ofReal ((f x) ^ 2) ∂μ_ext < ⊤ := by
    have h1 : ∫⁻ x : E, ENNReal.ofReal ((u x) ^ 2) ∂μ_ext < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp u).integrable_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    have hcongr : (fun x ↦ ENNReal.ofReal ((u x) ^ 2)) =ᵐ[μ_ext]
        fun x ↦ ENNReal.ofReal ((f x) ^ 2) :=
      hae_m.mono fun x hx ↦ by dsimp only; rw [hx]
    rwa [← lintegral_congr_ae hcongr]
  have hf_prod_ae : (fun z : E × E ↦ ENNReal.ofReal (2 * (u z.2) ^ 2 + 2 * (u z.1) ^ 2)) =ᵐ[ν]
      fun z : E × E ↦ 2 * ENNReal.ofReal ((f z.2) ^ 2) + 2 * ENNReal.ofReal ((f z.1) ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_m,
      Measure.quasiMeasurePreserving_snd.ae hae_m] with z h1 h2
    rw [← h1, ← h2, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hf1_m : Measurable (fun z : E × E ↦ 2 * ENNReal.ofReal ((f z.1) ^ 2)) :=
    measurable_const.mul ((hu_m.comp measurable_fst).pow_const 2).ennreal_ofReal
  have hf2_m : Measurable (fun z : E × E ↦ 2 * ENNReal.ofReal ((f z.2) ^ 2)) :=
    measurable_const.mul ((hu_m.comp measurable_snd).pow_const 2).ennreal_ofReal
  have h1_lt : ∫⁻ z : E × E, 2 * ENNReal.ofReal ((f z.1) ^ 2) ∂ν < ⊤ := by
    rw [lintegral_prod _ hf1_m.aemeasurable]
    simp only [lintegral_const]
    rw [lintegral_mul_const' _ _ (measure_lt_top μ_ext Set.univ).ne,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hf_lint) (measure_lt_top μ_ext Set.univ)
  have h2_lt : ∫⁻ z : E × E, 2 * ENNReal.ofReal ((f z.2) ^ 2) ∂ν < ⊤ := by
    rw [lintegral_prod_symm _ hf2_m.aemeasurable]
    simp only [lintegral_const]
    rw [lintegral_mul_const' _ _ (measure_lt_top μ_ext Set.univ).ne,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hf_lint) (measure_lt_top μ_ext Set.univ)
  calc ∫⁻ z : E × E, ENNReal.ofReal
        (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2) ∂ν
      ≤ ∫⁻ z : E × E,
          ENNReal.ofReal C * ENNReal.ofReal (2 * (u z.2) ^ 2 + 2 * (u z.1) ^ 2) ∂ν :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal C *
        ∫⁻ z : E × E, ENNReal.ofReal (2 * (u z.2) ^ 2 + 2 * (u z.1) ^ 2) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := by
        rw [lintegral_congr_ae hf_prod_ae, lintegral_add_left hf2_m]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h2_lt, h1_lt⟩)

end EnergySubmodule

section SpaceWrapper

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The volume-constrained nonlocal energy space $S_{\delta}(\Omega)$ associated to a domain
$\Omega \subseteq E$, horizon $\delta \in \mathbb{R}$, and radial kernel $\gamma : \mathbb{R} \to
\mathbb{R}$, modeled as the wrapper over `nonlocalEnergySubmodule Ω δ γ`. -/
@[ext]
structure NonlocalEnergySpace (Ω : Set E) (δ : ℝ) (γ : ℝ → ℝ) where mk' ::
  /-- The underlying element of the nonlocal energy submodule. -/
  toSubtype : ↥(nonlocalEnergySubmodule Ω δ γ)

variable {E}

namespace NonlocalEnergySpace

section Algebraic

variable {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ}

/-- Underlying $L^2(\widetilde{\Omega}_{\delta})$ element of $u \in S_{\delta}(\Omega)$. -/
@[expose] def toLp (u : NonlocalEnergySpace E Ω δ γ) :
    Lp ℝ 2 (volume.restrict (extendedDomain Ω δ)) :=
  u.toSubtype.val

/-- Definitional unfolding of `NonlocalEnergySpace.toLp`. -/
theorem toLp_def (u : NonlocalEnergySpace E Ω δ γ) : u.toLp = u.toSubtype.val := by rfl

/-- Evaluation of `(NonlocalEnergySpace.mk' u).toLp`. -/
@[simp, grind =]
theorem toLp_mk' (u : ↥(nonlocalEnergySubmodule Ω δ γ)) : (mk' u).toLp = u.val := by rfl

/-- Constructor from an element of `nonlocalEnergySubmodule Ω δ γ`. -/
def ofSubtype (u : ↥(nonlocalEnergySubmodule Ω δ γ)) : NonlocalEnergySpace E Ω δ γ := ⟨u⟩

/-- Evaluation of `(NonlocalEnergySpace.ofSubtype u).toLp`. -/
@[simp, grind =]
theorem toLp_ofSubtype (u : ↥(nonlocalEnergySubmodule Ω δ γ)) :
    (ofSubtype u).toLp = u.val := by rfl

/-- Definitional formula for `NonlocalEnergySpace.ofSubtype`. -/
@[simp, grind =]
theorem toSubtype_ofSubtype (u : ↥(nonlocalEnergySubmodule Ω δ γ)) :
    (ofSubtype u).toSubtype = u := by rfl

/-- Constructor from an $L^2(\widetilde{\Omega}_{\delta})$ function satisfying exterior vanishing
and finite nonlocal energy. -/
def mkOfMem {u : Lp ℝ 2 (volume.restrict (extendedDomain Ω δ))}
    (hu_int : u =ᵐ[volume.restrict (interactionDomain Ω δ)] 0)
    (hu_fin : ∫⁻ z : E × E, ENNReal.ofReal
      (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
      ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) < ⊤) :
    NonlocalEnergySpace E Ω δ γ :=
  ⟨⟨u, mem_nonlocalEnergySubmodule_iff.mpr ⟨hu_int, hu_fin⟩⟩⟩

/-- Underlying $L^2$ element of `mkOfMem`. -/
@[simp, grind =]
theorem toLp_mkOfMem {u : Lp ℝ 2 (volume.restrict (extendedDomain Ω δ))}
    (hu_int : u =ᵐ[volume.restrict (interactionDomain Ω δ)] 0)
    (hu_fin : ∫⁻ z : E × E, ENNReal.ofReal
      (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
      ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) < ⊤) :
    (mkOfMem hu_int hu_fin).toLp = u := by rfl

/-- Injectivity of the forgetful map `toLp`. -/
theorem toLp_injective : Function.Injective (toLp (E := E) (Ω := Ω) (δ := δ) (γ := γ)) :=
  fun _ _ h ↦ NonlocalEnergySpace.ext (Subtype.ext h)

/-- Function coercion on `NonlocalEnergySpace` via the underlying `Lp` element. -/
instance instCoeFunNonlocalEnergySpace : CoeFun (NonlocalEnergySpace E Ω δ γ) (fun _ ↦ E → ℝ) where
  coe u := u.toLp

/-- Evaluation of the `CoeFun` coercion on `NonlocalEnergySpace`. -/
@[simp, grind =]
theorem coe_apply (u : NonlocalEnergySpace E Ω δ γ) (x : E) : u x = u.toLp x := by rfl

section LocalOps

/-- Local `Zero` operation on `NonlocalEnergySpace E Ω δ γ`. -/
local instance instZeroNonlocalEnergySpace : Zero (NonlocalEnergySpace E Ω δ γ) where
  zero := ⟨0⟩

/-- Local `Add` operation on `NonlocalEnergySpace E Ω δ γ`. -/
local instance instAddNonlocalEnergySpace : Add (NonlocalEnergySpace E Ω δ γ) where
  add u v := ⟨u.toSubtype + v.toSubtype⟩

/-- Local `Neg` operation on `NonlocalEnergySpace E Ω δ γ`. -/
local instance instNegNonlocalEnergySpace : Neg (NonlocalEnergySpace E Ω δ γ) where
  neg u := ⟨-u.toSubtype⟩

/-- Local `Sub` operation on `NonlocalEnergySpace E Ω δ γ`. -/
local instance instSubNonlocalEnergySpace : Sub (NonlocalEnergySpace E Ω δ γ) where
  sub u v := ⟨u.toSubtype - v.toSubtype⟩

/-- Local `SMul ℝ` operation on `NonlocalEnergySpace E Ω δ γ`. -/
local instance instSMulRealNonlocalEnergySpace : SMul ℝ (NonlocalEnergySpace E Ω δ γ) where
  smul c u := ⟨c • u.toSubtype⟩

/-- Local `SMul ℕ` operation on `NonlocalEnergySpace E Ω δ γ`. -/
local instance instSMulNatNonlocalEnergySpace : SMul ℕ (NonlocalEnergySpace E Ω δ γ) where
  smul n u := ⟨n • u.toSubtype⟩

/-- Local `SMul ℤ` operation on `NonlocalEnergySpace E Ω δ γ`. -/
local instance instSMulIntNonlocalEnergySpace : SMul ℤ (NonlocalEnergySpace E Ω δ γ) where
  smul n u := ⟨n • u.toSubtype⟩

/-- Additive commutative group instance on `NonlocalEnergySpace E Ω δ γ`. -/
instance instAddCommGroup : AddCommGroup (NonlocalEnergySpace E Ω δ γ) :=
  fast_instance% toLp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space instance on `NonlocalEnergySpace E Ω δ γ`. -/
instance instModuleReal : Module ℝ (NonlocalEnergySpace E Ω δ γ) :=
  fast_instance% toLp_injective.module ℝ
    { toFun := toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

end LocalOps

/-- Compatibility of `toLp` with zero. -/
@[simp, grind =] theorem toLp_zero : (0 : NonlocalEnergySpace E Ω δ γ).toLp = 0 := by rfl

/-- Compatibility of `toLp` with addition. -/
@[simp, grind =] theorem toLp_add (u v : NonlocalEnergySpace E Ω δ γ) :
    (u + v).toLp = u.toLp + v.toLp := by rfl

/-- Compatibility of `toLp` with negation. -/
@[simp, grind =] theorem toLp_neg (u : NonlocalEnergySpace E Ω δ γ) : (-u).toLp = -u.toLp := by rfl

/-- Compatibility of `toLp` with subtraction. -/
@[simp, grind =] theorem toLp_sub (u v : NonlocalEnergySpace E Ω δ γ) :
    (u - v).toLp = u.toLp - v.toLp := by rfl

/-- Compatibility of `toLp` with real scalar multiplication. -/
@[simp, grind =] theorem toLp_smul (c : ℝ) (u : NonlocalEnergySpace E Ω δ γ) :
    (c • u).toLp = c • u.toLp := by rfl

/-- Compatibility of `toLp` with finite sums. -/
@[simp, grind =]
theorem toLp_sum {ι : Type*} (s : Finset ι) (f : ι → NonlocalEnergySpace E Ω δ γ) :
    (∑ i ∈ s, f i).toLp = ∑ i ∈ s, (f i).toLp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toLp_add, ih]

/-- Almost everywhere vanishing of $u \in S_{\delta}(\Omega)$ on the interaction collar
$\Omega_{\delta}$. -/
theorem ae_zero_interactionDomain (u : NonlocalEnergySpace E Ω δ γ) :
    u.toLp =ᵐ[volume.restrict (interactionDomain Ω δ)] 0 :=
  (mem_nonlocalEnergySubmodule_iff.mp u.toSubtype.property).1

/-- Finiteness of the extended nonlocal energy integral for $u \in S_{\delta}(\Omega)$. -/
theorem lintegral_energy_lt_top (u : NonlocalEnergySpace E Ω δ γ) :
    ∫⁻ z : E × E, ENNReal.ofReal
      (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u.toLp z.2 - u.toLp z.1) ^ 2)
      ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) < ⊤ :=
  (mem_nonlocalEnergySubmodule_iff.mp u.toSubtype.property).2

/-- Product integrability of the nonlocal quadratic energy integrand on $S_{\delta}(\Omega)$. -/
theorem integrable_energy_sq (hδ : 0 < δ) (hγ : IsNonlocalDiffKernel E γ)
    (u : NonlocalEnergySpace E Ω δ γ) :
    Integrable
      (fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u.toLp z.2 - u.toLp z.1) ^ 2)
      ((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) :=
  integrable_nonlocalEnergy_sq hδ hγ u.toSubtype.property

/-- Because $u \in S_{\delta}(\Omega)$ vanishes almost everywhere on $\Omega_{\delta}$ and
$\Omega \cap \Omega_{\delta} = \varnothing$, the $L^2(\widetilde{\Omega}_{\delta})$ norm squared
equals the integral of $u^2$ over $\Omega$. -/
theorem norm_toLp_restrict_Omega_eq (u : NonlocalEnergySpace E Ω δ γ) :
    (∫ x in Ω, (u.toLp x) ^ 2) = ‖u.toLp‖ ^ 2 := by
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let μ_Ω : Measure E := volume.restrict Ω
  let μ_int : Measure E := volume.restrict (interactionDomain Ω δ)
  let u_m : E → ℝ := (Lp.aestronglyMeasurable u.toLp).mk u.toLp
  have hu_ae : u.toLp =ᵐ[μ_ext] u_m := (Lp.aestronglyMeasurable u.toLp).ae_eq_mk
  have hu_m : Measurable u_m := (Lp.aestronglyMeasurable u.toLp).stronglyMeasurable_mk.measurable
  have hu_Ω : u.toLp =ᵐ[μ_Ω] u_m :=
    ae_mono (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl) hu_ae
  have hu_int : u_m =ᵐ[μ_int] 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono (interactionDomain_subset_extendedDomain Ω δ)
      le_rfl) hu_ae, u.ae_zero_interactionDomain] with x h1 h2
    exact h1.symm.trans h2
  let N : Set E := {x | u_m x ≠ 0}
  have hN_meas : MeasurableSet N := (measurableSet_singleton 0).preimage hu_m |>.compl
  have hvol_N_int : volume (N ∩ interactionDomain Ω δ) = 0 := by
    have hN_int : μ_int N = 0 := ae_iff.mp hu_int
    rwa [Measure.restrict_apply hN_meas] at hN_int
  have hres_eq : μ_Ω.restrict N = μ_ext.restrict N := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    simp only [μ_Ω, μ_ext, Measure.restrict_apply (hA.inter hN_meas)]
    have hsplit : A ∩ N ∩ extendedDomain Ω δ =
        (A ∩ N ∩ Ω) ∪ (A ∩ N ∩ interactionDomain Ω δ) := by
      ext x; simp [extendedDomain_def]; tauto
    have hnull : volume (A ∩ N ∩ interactionDomain Ω δ) = 0 :=
      measure_mono_null (Set.inter_subset_inter_left _ Set.inter_subset_right) hvol_N_int
    refine le_antisymm
      (measure_mono (Set.inter_subset_inter_right _ (subset_extendedDomain Ω δ))) ?_
    rw [hsplit]
    exact (measure_union_le _ _).trans (by rw [hnull, add_zero])
  have hint_ext : Integrable (fun x ↦ (u_m x) ^ 2) μ_ext :=
    (Lp.memLp u.toLp).integrable_sq.congr (hu_ae.mono fun x hx ↦ by simp [hx])
  have hint_Ω : Integrable (fun x ↦ (u_m x) ^ 2) μ_Ω :=
    hint_ext.mono_measure (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)
  have hNc_zero : ∀ x ∈ Nᶜ, (u_m x) ^ 2 = 0 := fun x hx ↦ by
    have hx0 : u_m x = 0 := by simpa [N] using hx
    simp [hx0]
  have hcongr_Ω : ∫ x, (u.toLp x) ^ 2 ∂μ_Ω = ∫ x, (u_m x) ^ 2 ∂μ_Ω :=
    integral_congr_ae (hu_Ω.mono fun x hx ↦ by simp [hx])
  have hcongr_ext : ∫ x, (u.toLp x) ^ 2 ∂μ_ext = ∫ x, (u_m x) ^ 2 ∂μ_ext :=
    integral_congr_ae (hu_ae.mono fun x hx ↦ by simp [hx])
  have hnorm_sq : ‖u.toLp‖ ^ 2 = ∫ x, (u.toLp x) ^ 2 ∂μ_ext := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  change ∫ x, (u.toLp x) ^ 2 ∂μ_Ω = ‖u.toLp‖ ^ 2
  rw [hnorm_sq, hcongr_ext, hcongr_Ω,
    ← integral_add_compl hN_meas hint_Ω, ← integral_add_compl hN_meas hint_ext, hres_eq,
    setIntegral_eq_zero_of_forall_eq_zero hNc_zero,
    setIntegral_eq_zero_of_forall_eq_zero hNc_zero]

end Algebraic

end NonlocalEnergySpace

end SpaceWrapper

section EnergyForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bilinear nonlocal energy form
$\mathcal{E}_{\delta, \gamma}(u, v) = \int_{\widetilde{\Omega}_{\delta} \times
\widetilde{\Omega}_{\delta}} \gamma^{\mathrm{diff}}_{\delta}(\|y - x\|) (u(y) - u(x))(v(y) - v(x))
\, dx \, dy$ on $S_{\delta}(\Omega)$. -/
def nonlocalEnergyForm {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ}
    (u v : NonlocalEnergySpace E Ω δ γ) : ℝ :=
  ∫ z : E × E, nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
    (u.toLp z.2 - u.toLp z.1) * (v.toLp z.2 - v.toLp z.1)
    ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ)))

/-- Definitional formula for `nonlocalEnergyForm`. -/
theorem nonlocalEnergyForm_def {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ}
    (u v : NonlocalEnergySpace E Ω δ γ) :
    nonlocalEnergyForm u v =
      ∫ z : E × E, nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
        (u.toLp z.2 - u.toLp z.1) * (v.toLp z.2 - v.toLp z.1)
        ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) := by
  rfl

/-- Symmetry $\mathcal{E}_{\delta, \gamma}(u, v) = \mathcal{E}_{\delta, \gamma}(v, u)$ of the
nonlocal energy form. -/
theorem nonlocalEnergyForm_comm {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ}
    (u v : NonlocalEnergySpace E Ω δ γ) :
    nonlocalEnergyForm u v = nonlocalEnergyForm v u := by
  rw [nonlocalEnergyForm_def, nonlocalEnergyForm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); ring

/-- Nonnegativity $\mathcal{E}_{\delta, \gamma}(u, u) \ge 0$ when $\gamma \ge 0$. -/
theorem nonlocalEnergyForm_self_nonneg {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ} (hγ : ∀ r, 0 ≤ γ r)
    (u : NonlocalEnergySpace E Ω δ γ) : 0 ≤ nonlocalEnergyForm u u := by
  rw [nonlocalEnergyForm_def]
  refine integral_nonneg fun z ↦ ?_
  rw [show nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
      (u.toLp z.2 - u.toLp z.1) * (u.toLp z.2 - u.toLp z.1) =
      nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u.toLp z.2 - u.toLp z.1) ^ 2 by ring]
  exact mul_nonneg (nonlocalDiffKernelScaled_nonneg E hγ δ _) (sq_nonneg _)

/-- Product integrability of the bilinear nonlocal energy integrand for any $u, v \in
S_{\delta}(\Omega)$ when $\delta > 0$ and $\gamma$ is a normalized diffusive kernel. -/
theorem integrable_nonlocalEnergy_mul {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ} (hδ : 0 < δ)
    (hγ : IsNonlocalDiffKernel E γ) (u v : NonlocalEnergySpace E Ω δ γ) :
    Integrable
      (fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
        (u.toLp z.2 - u.toLp z.1) * (v.toLp z.2 - v.toLp z.1))
      ((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) := by
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  have hu_ae : AEStronglyMeasurable u.toLp μ_ext := Lp.aestronglyMeasurable u.toLp
  have hv_ae : AEStronglyMeasurable v.toLp μ_ext := Lp.aestronglyMeasurable v.toLp
  have hdu : AEStronglyMeasurable (fun z : E × E ↦ u.toLp z.2 - u.toLp z.1) ν :=
    (hu_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hu_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hdv : AEStronglyMeasurable (fun z : E × E ↦ v.toLp z.2 - v.toLp z.1) ν :=
    (hv_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hv_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  refine Integrable.mono'
    (((u.integrable_energy_sq hδ hγ).add (v.integrable_energy_sq hδ hγ)).const_mul
      (1 / 2 : ℝ))
    (((hγ.measurable_comp_norm_sub hδ).aestronglyMeasurable.mul hdu).mul hdv)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hK_nn : 0 ≤ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ :=
    nonlocalDiffKernelScaled_nonneg E hγ.nonneg δ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK_nn]
  have habs : 2 * (|u.toLp z.2 - u.toLp z.1| * |v.toLp z.2 - v.toLp z.1|) ≤
      (u.toLp z.2 - u.toLp z.1) ^ 2 + (v.toLp z.2 - v.toLp z.1) ^ 2 := by
    nlinarith [sq_abs (u.toLp z.2 - u.toLp z.1), sq_abs (v.toLp z.2 - v.toLp z.1),
      sq_nonneg (|u.toLp z.2 - u.toLp z.1| - |v.toLp z.2 - v.toLp z.1|)]
  have hmul := mul_le_mul_of_nonneg_left habs hK_nn
  simp only [Pi.add_apply]; linarith

/-- Left additivity of `nonlocalEnergyForm`. -/
theorem nonlocalEnergyForm_add_left {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ} (hδ : 0 < δ)
    (hγ : IsNonlocalDiffKernel E γ) (u₁ u₂ v : NonlocalEnergySpace E Ω δ γ) :
    nonlocalEnergyForm (u₁ + u₂) v = nonlocalEnergyForm u₁ v + nonlocalEnergyForm u₂ v := by
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  have hae : (fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
      ((u₁ + u₂).toLp z.2 - (u₁ + u₂).toLp z.1) * (v.toLp z.2 - v.toLp z.1)) =ᵐ[ν]
      fun z : E × E ↦
        (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u₁.toLp z.2 - u₁.toLp z.1) *
          (v.toLp z.2 - v.toLp z.1)) +
        (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u₂.toLp z.2 - u₂.toLp z.1) *
          (v.toLp z.2 - v.toLp z.1)) := by
    have hadd := Lp.coeFn_add u₁.toLp u₂.toLp
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hadd,
      Measure.quasiMeasurePreserving_snd.ae hadd] with z hfst hsnd
    rw [NonlocalEnergySpace.toLp_add, hfst, hsnd, Pi.add_apply, Pi.add_apply]; ring
  rw [nonlocalEnergyForm_def]
  calc ∫ z : E × E, nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
        ((u₁ + u₂).toLp z.2 - (u₁ + u₂).toLp z.1) * (v.toLp z.2 - v.toLp z.1) ∂ν
      = ∫ z : E × E,
          (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u₁.toLp z.2 - u₁.toLp z.1) *
            (v.toLp z.2 - v.toLp z.1)) +
          (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u₂.toLp z.2 - u₂.toLp z.1) *
            (v.toLp z.2 - v.toLp z.1)) ∂ν := integral_congr_ae hae
    _ = nonlocalEnergyForm u₁ v + nonlocalEnergyForm u₂ v :=
        integral_add (integrable_nonlocalEnergy_mul hδ hγ u₁ v)
          (integrable_nonlocalEnergy_mul hδ hγ u₂ v)

/-- Right additivity of `nonlocalEnergyForm`. -/
theorem nonlocalEnergyForm_add_right {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ} (hδ : 0 < δ)
    (hγ : IsNonlocalDiffKernel E γ) (u v₁ v₂ : NonlocalEnergySpace E Ω δ γ) :
    nonlocalEnergyForm u (v₁ + v₂) = nonlocalEnergyForm u v₁ + nonlocalEnergyForm u v₂ := by
  rw [nonlocalEnergyForm_comm, nonlocalEnergyForm_add_left hδ hγ v₁ v₂ u,
    nonlocalEnergyForm_comm v₁ u, nonlocalEnergyForm_comm v₂ u]

/-- Left homogeneity of `nonlocalEnergyForm`. -/
theorem nonlocalEnergyForm_smul_left {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ} (c : ℝ)
    (u v : NonlocalEnergySpace E Ω δ γ) :
    nonlocalEnergyForm (c • u) v = c * nonlocalEnergyForm u v := by
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  have hsmul := Lp.coeFn_smul c u.toLp
  have hae : (fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
      ((c • u).toLp z.2 - (c • u).toLp z.1) * (v.toLp z.2 - v.toLp z.1)) =ᵐ[ν]
      fun z : E × E ↦ c * (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
        (u.toLp z.2 - u.toLp z.1) * (v.toLp z.2 - v.toLp z.1)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsmul,
      Measure.quasiMeasurePreserving_snd.ae hsmul] with z hfst hsnd
    rw [NonlocalEnergySpace.toLp_smul, hfst, hsnd, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]; ring
  rw [nonlocalEnergyForm_def, integral_congr_ae hae, integral_const_mul, ← nonlocalEnergyForm_def]

/-- Right homogeneity of `nonlocalEnergyForm`. -/
theorem nonlocalEnergyForm_smul_right {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ} (c : ℝ)
    (u v : NonlocalEnergySpace E Ω δ γ) :
    nonlocalEnergyForm u (c • v) = c * nonlocalEnergyForm u v := by
  rw [nonlocalEnergyForm_comm, nonlocalEnergyForm_smul_left, nonlocalEnergyForm_comm]

/-- Zero on the left of `nonlocalEnergyForm`. -/
@[simp, grind =]
theorem nonlocalEnergyForm_zero_left {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ}
    (v : NonlocalEnergySpace E Ω δ γ) : nonlocalEnergyForm 0 v = 0 := by
  simpa using nonlocalEnergyForm_smul_left (0 : ℝ) 0 v

/-- Zero on the right of `nonlocalEnergyForm`. -/
@[simp, grind =]
theorem nonlocalEnergyForm_zero_right {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ}
    (u : NonlocalEnergySpace E Ω δ γ) : nonlocalEnergyForm u 0 = 0 := by
  rw [nonlocalEnergyForm_comm, nonlocalEnergyForm_zero_left]

/-- Left negation of `nonlocalEnergyForm`. -/
@[simp, grind =]
theorem nonlocalEnergyForm_neg_left {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ}
    (u v : NonlocalEnergySpace E Ω δ γ) : nonlocalEnergyForm (-u) v = -nonlocalEnergyForm u v := by
  simpa using nonlocalEnergyForm_smul_left (-1 : ℝ) u v

/-- Left subtraction of `nonlocalEnergyForm`. -/
theorem nonlocalEnergyForm_sub_left {Ω : Set E} {δ : ℝ} {γ : ℝ → ℝ} (hδ : 0 < δ)
    (hγ : IsNonlocalDiffKernel E γ) (u₁ u₂ v : NonlocalEnergySpace E Ω δ γ) :
    nonlocalEnergyForm (u₁ - u₂) v = nonlocalEnergyForm u₁ v - nonlocalEnergyForm u₂ v := by
  rw [sub_eq_add_neg, nonlocalEnergyForm_add_left hδ hγ, nonlocalEnergyForm_neg_left,
    ← sub_eq_add_neg]

end EnergyForm

end NonlocalPDE

end
