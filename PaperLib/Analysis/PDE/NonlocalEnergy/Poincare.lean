module

public import PaperLib.Analysis.PDE.NonlocalEnergy.Space

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nonlocal Poincaré Inequality on Bounded Borel Domains

This module establishes the unconditional `ℝ≥0∞` and real nonlocal Poincaré inequalities for
functions in `NonlocalPDE.NonlocalEnergySpace` on a bounded Borel measurable domain
$\Omega \subseteq E$ with horizon $\delta > 0$ and normalized diffusive kernel
`IsNonlocalDiffKernel E γ`:

* `NonlocalPDE.nonlocalExtEnergy_poincare`: extended `ℝ≥0∞` Poincaré bound assuming only exterior
  almost-everywhere vanishing on $\Omega_\delta$.
* `NonlocalPDE.nonlocalEnergyPoincare`: real Poincaré bound
  $C \|u\|_{L^2(\widetilde{\Omega}_\delta)}^2 \le \mathcal{E}_{\delta,\gamma}(u, u)$.
* `NonlocalPDE.nonlocalEnergyForm_self_eq_zero_iff`: positive definiteness of
  `nonlocalEnergyForm`.

## Main declarations

* `NonlocalPDE.nonlocalExtEnergy_poincare`, `NonlocalPDE.nonlocalEnergyPoincare`,
  `NonlocalPDE.nonlocalEnergyForm_self_eq_zero_iff`.

## References

* Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, John T. Foster, *A Petrov-Galerkin
  method for nonlocal convection-dominated diffusion problems*, arXiv:2107.07080 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPDE

open _root_.MeasureTheory Set
open scoped ENNReal

section Poincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_unit_vec_poincare [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨‖x‖⁻¹ • x, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem prod_translate_null_ae {N : Set E} (hN_meas : MeasurableSet N)
    (hN_vol : volume N = 0) (c : ℝ) :
    ∀ᵐ p : E × E ∂((volume : Measure E).prod volume), p.1 + c • p.2 ∉ N := by
  rw [ae_iff]
  let S : Set (E × E) := {p : E × E | p.1 + c • p.2 ∈ N}
  have hS_meas : MeasurableSet S := hN_meas.preimage
    (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  have hS_vol : ((volume : Measure E).prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    have hconst0 : (fun v : E ↦ volume ((fun x : E ↦ (x, v)) ⁻¹' S)) = 0 := by
      ext v
      have hpre : (fun x : E ↦ (x, v)) ⁻¹' S = (fun x : E ↦ x + c • v) ⁻¹' N := by
        ext x; simp [S]
      rw [hpre, measure_preimage_add_right, hN_vol]; rfl
    rw [hconst0]; exact lintegral_zero
  simpa [S] using hS_vol

private theorem poincare_shift_term_le {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {γ : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ) (hδ : 0 < δ) {u_m : E → ℝ} (hu_m : Measurable u_m)
    {u : Lp ℝ 2 (volume.restrict (extendedDomain Ω δ))}
    (hu_ae : u =ᵐ[volume.restrict (extendedDomain Ω δ)] u_m) (B : Set E) (j : ℕ) :
    ∫⁻ p in Ω ×ˢ B,
      ({p : E × E | p.1 + (j : ℝ) • p.2 ∈ extendedDomain Ω δ ∧
          p.1 + ((j + 1 : ℕ) : ℝ) • p.2 ∈ extendedDomain Ω δ}.indicator fun p ↦
        ENNReal.ofReal (nonlocalDiffKernelScaled E γ δ ‖p.2‖ *
          (u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2)) ^ 2)) p
      ∂((volume : Measure E).prod volume) ≤
    ∫⁻ z : E × E, ENNReal.ofReal
      (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
      ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) := by
  classical
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let K_sc : ℝ → ℝ := nonlocalDiffKernelScaled E γ δ
  have hΩ_ext_meas : MeasurableSet (extendedDomain Ω δ) := measurableSet_extendedDomain hΩ_meas δ
  have hK_sc_meas : Measurable (fun s : E ↦ K_sc ‖s‖) := hγ.measurable_comp_norm hδ
  let F : E × E → ℝ≥0∞ :=
    {p : E × E | p.1 + (j : ℝ) • p.2 ∈ extendedDomain Ω δ ∧
        p.1 + ((j + 1 : ℕ) : ℝ) • p.2 ∈ extendedDomain Ω δ}.indicator fun p ↦
      ENNReal.ofReal (K_sc ‖p.2‖ *
        (u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2)) ^ 2)
  let G : E × E → ℝ≥0∞ := fun p ↦
    if p.1 ∈ extendedDomain Ω δ ∧ p.1 + p.2 ∈ extendedDomain Ω δ then
      ENNReal.ofReal (K_sc ‖p.2‖ * (u_m p.1 - u_m (p.1 + p.2)) ^ 2)
    else 0
  let T1 : E × E → E := fun p ↦ p.1 + (j : ℝ) • p.2
  let T2 : E × E → E := fun p ↦ p.1 + ((j + 1 : ℕ) : ℝ) • p.2
  have hF_meas : Measurable F := by
    have hT1 : Measurable T1 :=
      (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
    have hT2 : Measurable T2 :=
      (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
    exact ((hK_sc_meas.comp measurable_snd).mul
      (((hu_m.comp hT1).sub (hu_m.comp hT2)).pow_const 2)).ennreal_ofReal.indicator
        ((hΩ_ext_meas.preimage hT1).inter (hΩ_ext_meas.preimage hT2))
  have hG_meas : Measurable G :=
    Measurable.ite
      ((hΩ_ext_meas.preimage measurable_fst).inter
        (hΩ_ext_meas.preimage (continuous_fst.add continuous_snd).measurable))
      ((hK_sc_meas.comp measurable_snd).mul
        (((hu_m.comp measurable_fst).sub
          (hu_m.comp (continuous_fst.add continuous_snd).measurable)).pow_const 2)).ennreal_ofReal
      measurable_const
  have h3 : (fun v : E ↦ ∫⁻ x : E, F (x, v)) = fun v : E ↦ ∫⁻ x : E, G (x, v) := by
    ext v
    rw [← lintegral_add_right_eq_self (μ := (volume : Measure E))
      (fun x ↦ G (x, v)) ((j : ℝ) • v)]
    refine lintegral_congr fun x ↦ ?_
    have hadd_j : x + (j : ℝ) • v + v = x + ((j + 1 : ℕ) : ℝ) • v := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
    dsimp only [F, G]
    have hmem : (x, v) ∈ {p : E × E | p.1 + (j : ℝ) • p.2 ∈ extendedDomain Ω δ ∧
          p.1 + ((j + 1 : ℕ) : ℝ) • p.2 ∈ extendedDomain Ω δ} ↔
        x + (j : ℝ) • v ∈ extendedDomain Ω δ ∧ x + (j : ℝ) • v + v ∈ extendedDomain Ω δ := by
      simp only [Set.mem_ofPred_eq, hadd_j]
    by_cases hx_mem : x + (j : ℝ) • v ∈ extendedDomain Ω δ ∧
        x + (j : ℝ) • v + v ∈ extendedDomain Ω δ
    · rw [Set.indicator_of_mem (hmem.mpr hx_mem), ite_eq_left hx_mem]
      simp only [hadd_j]
    · rw [Set.indicator_of_notMem (fun h ↦ hx_mem (hmem.mp h)), ite_eq_right hx_mem]
  have h4 : (∫⁻ v : E, ∫⁻ x : E, G (x, v)) = ∫⁻ x : E, ∫⁻ v : E, G (x, v) :=
    lintegral_lintegral_swap (hG_meas.comp measurable_swap).aemeasurable
  have h5 : (fun x : E ↦ ∫⁻ v : E, G (x, v)) = fun x : E ↦ ∫⁻ y : E,
      if x ∈ extendedDomain Ω δ ∧ y ∈ extendedDomain Ω δ then
        ENNReal.ofReal (K_sc ‖y - x‖ * (u_m y - u_m x) ^ 2)
      else 0 := by
    ext x
    rw [← lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun y ↦ if x ∈ extendedDomain Ω δ ∧ y ∈ extendedDomain Ω δ then
        ENNReal.ofReal (K_sc ‖y - x‖ * (u_m y - u_m x) ^ 2) else 0) x]
    refine lintegral_congr fun v ↦ ?_
    dsimp only [G]
    rw [add_sub_cancel_left]
    split_ifs
    · congr 2; ring
    · rfl
  have hm_inner : Measurable (fun z : E × E ↦
      if z.1 ∈ extendedDomain Ω δ ∧ z.2 ∈ extendedDomain Ω δ then
        ENNReal.ofReal (K_sc ‖z.2 - z.1‖ * (u_m z.2 - u_m z.1) ^ 2)
      else 0) :=
    Measurable.ite
      ((hΩ_ext_meas.preimage measurable_fst).inter (hΩ_ext_meas.preimage measurable_snd))
      ((hK_sc_meas.comp (continuous_snd.sub continuous_fst).measurable).mul
        (((hu_m.comp measurable_snd).sub (hu_m.comp measurable_fst)).pow_const 2)).ennreal_ofReal
      measurable_const
  have h6 : (∫⁻ x : E, ∫⁻ y : E, if x ∈ extendedDomain Ω δ ∧ y ∈ extendedDomain Ω δ then
        ENNReal.ofReal (K_sc ‖y - x‖ * (u_m y - u_m x) ^ 2) else 0) =
      ∫⁻ z : E × E, ENNReal.ofReal (K_sc ‖z.2 - z.1‖ * (u_m z.2 - u_m z.1) ^ 2)
        ∂(μ_ext.prod μ_ext) := by
    rw [← lintegral_prod _ hm_inner.aemeasurable]
    have heq_set : (fun z : E × E ↦
        if z.1 ∈ extendedDomain Ω δ ∧ z.2 ∈ extendedDomain Ω δ then
          ENNReal.ofReal (K_sc ‖z.2 - z.1‖ * (u_m z.2 - u_m z.1) ^ 2)
        else 0) =
        (extendedDomain Ω δ ×ˢ extendedDomain Ω δ).indicator
          (fun z : E × E ↦ ENNReal.ofReal (K_sc ‖z.2 - z.1‖ * (u_m z.2 - u_m z.1) ^ 2)) := by
      ext z
      by_cases hz : z.1 ∈ extendedDomain Ω δ ∧ z.2 ∈ extendedDomain Ω δ
      · simp only [hz, ite_true, mem_prod, and_self, Set.indicator_of_mem]
      · simp only [hz, ite_false, mem_prod, Set.indicator_of_notMem, not_false_eq_true]
    rw [heq_set, lintegral_indicator (hΩ_ext_meas.prod hΩ_ext_meas)]
    dsimp only [μ_ext]
    rw [Measure.prod_restrict]
  have h7 : ∫⁻ z : E × E, ENNReal.ofReal (K_sc ‖z.2 - z.1‖ * (u_m z.2 - u_m z.1) ^ 2)
        ∂(μ_ext.prod μ_ext) =
      ∫⁻ z : E × E, ENNReal.ofReal
        (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
        ∂(μ_ext.prod μ_ext) := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu_ae,
      Measure.quasiMeasurePreserving_snd.ae hu_ae] with z hfst hsnd
    simp [K_sc, hfst, hsnd]
  calc ∫⁻ p in Ω ×ˢ B, F p ∂((volume : Measure E).prod volume)
      ≤ ∫⁻ p : E × E, F p ∂((volume : Measure E).prod volume) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ v : E, ∫⁻ x : E, F (x, v) := lintegral_prod_symm' F hF_meas
    _ = ∫⁻ v : E, ∫⁻ x : E, G (x, v) := by rw [h3]
    _ = ∫⁻ x : E, ∫⁻ v : E, G (x, v) := h4
    _ = ∫⁻ x : E, ∫⁻ y : E, if x ∈ extendedDomain Ω δ ∧ y ∈ extendedDomain Ω δ then
          ENNReal.ofReal (K_sc ‖y - x‖ * (u_m y - u_m x) ^ 2) else 0 := by rw [h5]
    _ = ∫⁻ z : E × E, ENNReal.ofReal (K_sc ‖z.2 - z.1‖ * (u_m z.2 - u_m z.1) ^ 2)
          ∂(μ_ext.prod μ_ext) := h6
    _ = ∫⁻ z : E × E, ENNReal.ofReal
          (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
          ∂(μ_ext.prod μ_ext) := h7

/-- **Extended nonlocal Poincaré inequality (`ℝ≥0∞` form)**: on a nontrivial finite-dimensional
real inner product space $E$, for any bounded Borel measurable set $\Omega$, horizon $\delta > 0$,
and normalized diffusive kernel $\gamma$, there exists a constant $C > 0$ depending only on
$(E, \Omega, \delta, \gamma)$ such that every $u \in L^2(\widetilde{\Omega}_{\delta})$ vanishing
almost everywhere on $\Omega_{\delta}$ satisfies
$C \int_{\Omega} u(x)^2 \, dx \le \int_{\widetilde{\Omega}_{\delta} \times
\widetilde{\Omega}_{\delta}} \gamma^{\mathrm{diff}}_{\delta}(\|y - x\|) (u(y) - u(x))^2 \, dx \, dy$
in $[0, \infty]$. -/
theorem nonlocalExtEnergy_poincare [Nontrivial E] {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ}
    (hγ : IsNonlocalDiffKernel E γ) :
    ∃ C > 0, ∀ u : Lp ℝ 2 (volume.restrict (extendedDomain Ω δ)),
      u =ᵐ[volume.restrict (interactionDomain Ω δ)] 0 →
      ENNReal.ofReal C * (∫⁻ x in Ω, ENNReal.ofReal ((u x) ^ 2)) ≤
        ∫⁻ z : E × E, ENNReal.ofReal
          (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2)
          ∂((volume.restrict (extendedDomain Ω δ)).prod
            (volume.restrict (extendedDomain Ω δ))) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : E)
  set R : ℝ := max R₀ 1
  have hΩ_ball : Ω ⊆ Metric.ball (0 : E) R := hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨e₀, he₀⟩ := exists_unit_vec_poincare (E := E)
  obtain ⟨r₀, hr₀_mem, hr₀_pos, _⟩ := hγ.exists_pos_ball_bound
  set r₁ : ℝ := min (r₀ * δ / 2) (δ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity [hr₀_mem.1]) (by positivity)
  set B : Set E := Metric.ball ((r₁ / 2) • e₀) (r₁ / 4)
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume ((r₁ / 2) • e₀) (by positivity)
  have hvolB_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' measure_ball_lt_top.ne
  set K : ℕ := Nat.ceil (2 * R / (r₁ / 4)) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_gt : 2 * R < (K : ℝ) * (r₁ / 4) := by
    have hlt : 2 * R / (r₁ / 4) < (K : ℝ) := by
      dsimp [K]; push_cast; linarith [Nat.le_ceil (2 * R / (r₁ / 4))]
    exact (div_lt_iff₀ (by positivity : 0 < r₁ / 4)).mp hlt
  set κ : ℝ := (1 / δ ^ (Module.finrank ℝ E + 2)) * γ r₀
  have hκ_pos : 0 < κ := mul_pos (one_div_pos.mpr (pow_pos hδ _)) hr₀_pos
  set C : ℝ := volume.real B * κ / ((K : ℝ) ^ 2)
  refine ⟨C, div_pos (mul_pos hvolB_pos hκ_pos) (pow_pos (Nat.cast_pos.mpr hK_pos) 2),
    fun u hu ↦ ?_⟩
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let μ_int : Measure E := volume.restrict (interactionDomain Ω δ)
  have hΩ_ext_meas : MeasurableSet (extendedDomain Ω δ) := measurableSet_extendedDomain hΩ_meas δ
  have hΩ_int_meas : MeasurableSet (interactionDomain Ω δ) :=
    measurableSet_interactionDomain hΩ_meas δ
  let u_m : E → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hu_ae : u =ᵐ[μ_ext] u_m := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hu_m : Measurable u_m := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hu_int_m : u_m =ᵐ[μ_int] 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono (interactionDomain_subset_extendedDomain Ω δ)
      le_rfl) hu_ae, hu] with x h1 h2
    exact h1.symm.trans h2
  let Z_rep : Set E := {y ∈ extendedDomain Ω δ | u y ≠ u_m y}
  have hZ_rep_vol : volume Z_rep = 0 := by
    have h : μ_ext {y | u y ≠ u_m y} = 0 := ae_iff.mp hu_ae
    rw [Measure.restrict_apply' hΩ_ext_meas] at h
    have hZ : Z_rep = {y | u y ≠ u_m y} ∩ extendedDomain Ω δ := by ext y; simp [Z_rep, and_comm]
    rwa [hZ]
  obtain ⟨N_rep, hZ_sub_rep, hN_rep_meas, hN_rep_vol⟩ :=
    exists_measurable_superset_of_null hZ_rep_vol
  let Z_int : Set E := {y ∈ interactionDomain Ω δ | u_m y ≠ 0}
  have hZ_int_vol : volume Z_int = 0 := by
    have h : μ_int {y | u_m y ≠ 0} = 0 := ae_iff.mp hu_int_m
    rw [Measure.restrict_apply' hΩ_int_meas] at h
    have hZ : Z_int = {y | u_m y ≠ 0} ∩ interactionDomain Ω δ := by ext y; simp [Z_int, and_comm]
    rwa [hZ]
  obtain ⟨N_int, hZ_sub_int, hN_int_meas, hN_int_vol⟩ :=
    exists_measurable_superset_of_null hZ_int_vol
  let K_sc : ℝ → ℝ := nonlocalDiffKernelScaled E γ δ
  have hK_sc_meas : Measurable (fun s : E ↦ K_sc ‖s‖) := hγ.measurable_comp_norm hδ
  let F : ℕ → E × E → ℝ≥0∞ := fun j ↦
    {p : E × E | p.1 + (j : ℝ) • p.2 ∈ extendedDomain Ω δ ∧
        p.1 + ((j + 1 : ℕ) : ℝ) • p.2 ∈ extendedDomain Ω δ}.indicator fun p ↦
      ENNReal.ofReal (K_sc ‖p.2‖ *
        (u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2)) ^ 2)
  have hF_meas : ∀ j : ℕ, Measurable (F j) := fun j ↦ by
    let T1 : E × E → E := fun p ↦ p.1 + (j : ℝ) • p.2
    let T2 : E × E → E := fun p ↦ p.1 + ((j + 1 : ℕ) : ℝ) • p.2
    have hT1 : Measurable T1 :=
      (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
    have hT2 : Measurable T2 :=
      (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
    exact ((hK_sc_meas.comp measurable_snd).mul
      (((hu_m.comp hT1).sub (hu_m.comp hT2)).pow_const 2)).ennreal_ofReal.indicator
        ((hΩ_ext_meas.preimage hT1).inter (hΩ_ext_meas.preimage hT2))
  have hae_rep_prod : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume),
      ∀ j ∈ Finset.range (K + 1), p.1 + (j : ℝ) • p.2 ∉ N_rep :=
    (ae_ball_iff (S := (Finset.range (K + 1) : Set ℕ)) (Finset.finite_toSet _).countable).mpr
      fun j _ ↦ prod_translate_null_ae hN_rep_meas hN_rep_vol (j : ℝ)
  have hae_int_prod : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume),
      ∀ j ∈ Finset.range (K + 1), p.1 + (j : ℝ) • p.2 ∉ N_int :=
    (ae_ball_iff (S := (Finset.range (K + 1) : Set ℕ)) (Finset.finite_toSet _).countable).mpr
      fun j _ ↦ prod_translate_null_ae hN_int_meas hN_int_vol (j : ℝ)
  have hpoint_ae : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume),
      p ∈ Ω ×ˢ B → ENNReal.ofReal ((u p.1) ^ 2) ≤
        ENNReal.ofReal ((K : ℝ) * κ⁻¹) * ∑ j ∈ Finset.range K, F j p := by
    filter_upwards [hae_rep_prod, hae_int_prod] with p hrep hint ⟨hxΩ, hvB⟩
    have hnorm_v_lt : ‖p.2‖ < r₁ := by
      have hv_dist : ‖p.2 - (r₁ / 2) • e₀‖ < r₁ / 4 := by
        simpa [B, Metric.mem_ball, dist_eq_norm] using hvB
      calc ‖p.2‖ = ‖(p.2 - (r₁ / 2) • e₀) + (r₁ / 2) • e₀‖ := by abel_nf
        _ ≤ ‖p.2 - (r₁ / 2) • e₀‖ + ‖(r₁ / 2) • e₀‖ := norm_add_le _ _
        _ < r₁ / 4 + r₁ / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]; linarith
        _ < r₁ := by linarith
    have hK_ge : κ ≤ K_sc ‖p.2‖ := by
      have hleδ : ‖p.2‖ ≤ δ := hnorm_v_lt.le.trans (min_le_right _ _ |>.trans (by linarith))
      rw [show K_sc ‖p.2‖ = nonlocalDiffKernelScaled E γ δ ‖p.2‖ from rfl,
        nonlocalDiffKernelScaled_apply_of_le E γ hδ hleδ]
      have hr_pos_prod : 0 ≤ r₀ * δ := mul_nonneg hr₀_mem.1.le hδ.le
      have hr_le : ‖p.2‖ / δ ≤ r₀ := (div_le_iff₀ hδ).mpr
        (hnorm_v_lt.le.trans ((min_le_left _ _).trans (by linarith)))
      exact mul_le_mul_of_nonneg_left
        (hγ.antitoneOn ⟨div_nonneg (norm_nonneg _) hδ.le, hr_le.trans hr₀_mem.2⟩
          ⟨hr₀_mem.1.le, hr₀_mem.2⟩ hr_le)
        (one_div_nonneg.mpr (pow_nonneg hδ.le _))
    have hxK_not : p.1 + (K : ℝ) • p.2 ∉ Ω := by
      intro hmem
      have hK_ball : ‖p.1 + (K : ℝ) • p.2‖ < R := by simpa [Metric.mem_ball] using hΩ_ball hmem
      have hx_ball : ‖p.1‖ < R := by simpa [Metric.mem_ball] using hΩ_ball hxΩ
      let w : E := p.2 - (r₁ / 2) • e₀
      have hw_lt : ‖w‖ < r₁ / 4 := by simpa [w, B, Metric.mem_ball, dist_eq_norm] using hvB
      have hdecomp : (K : ℝ) • ((r₁ / 2) • e₀) = (p.1 + (K : ℝ) • p.2) - p.1 - (K : ℝ) • w := by
        dsimp [w]; rw [smul_sub]; abel
      have hnorm_lhs : ‖(K : ℝ) • ((r₁ / 2) • e₀)‖ = (K : ℝ) * (r₁ / 2) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), he₀, mul_one]
      have hnorm_rhs : ‖(p.1 + (K : ℝ) • p.2) - p.1 - (K : ℝ) • w‖ ≤
          ‖p.1 + (K : ℝ) • p.2‖ + ‖p.1‖ + (K : ℝ) * ‖w‖ := by
        calc ‖(p.1 + (K : ℝ) • p.2) - p.1 - (K : ℝ) • w‖
            ≤ ‖(p.1 + (K : ℝ) • p.2) - p.1‖ + ‖(K : ℝ) • w‖ := norm_sub_le _ _
          _ ≤ ‖p.1 + (K : ℝ) • p.2‖ + ‖p.1‖ + (K : ℝ) * ‖w‖ := by
              gcongr
              · exact norm_sub_le _ _
              · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hdecomp] at hnorm_lhs
      have hkw : (K : ℝ) * ‖w‖ ≤ (K : ℝ) * (r₁ / 4) :=
        mul_le_mul_of_nonneg_left hw_lt.le (by positivity)
      linarith
    have hex_out : ∃ j ∈ Finset.Icc 1 K, p.1 + (j : ℝ) • p.2 ∉ Ω :=
      ⟨K, Finset.mem_Icc.mpr ⟨hK_pos, le_rfl⟩, hxK_not⟩
    let j₀ : ℕ := Nat.find hex_out
    have hj₀_spec := Nat.find_spec hex_out
    have hj₀_ge1 : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀_spec.1).1
    have hj₀_leK : j₀ ≤ K := (Finset.mem_Icc.mp hj₀_spec.1).2
    have hprev_in : ∀ j < j₀, p.1 + (j : ℝ) • p.2 ∈ Ω := fun j hj ↦ by
      by_cases hj0 : j = 0
      · simpa [hj0] using hxΩ
      · by_contra hnot
        exact Nat.find_min hex_out hj
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, hj.le.trans hj₀_leK⟩, hnot⟩
    have hj₀_ext : p.1 + (j₀ : ℝ) • p.2 ∈ extendedDomain Ω δ := by
      refine ball_subset_extendedDomain (hprev_in (j₀ - 1) (Nat.sub_lt hj₀_ge1 one_pos)) ?_
      rw [Metric.mem_ball, dist_eq_norm,
        show (p.1 + (j₀ : ℝ) • p.2) - (p.1 + ((j₀ - 1 : ℕ) : ℝ) • p.2) = p.2 by
          rw [Nat.cast_sub hj₀_ge1, Nat.cast_one, sub_smul, one_smul]; abel]
      exact hnorm_v_lt.trans_le ((min_le_right _ _).trans (by linarith))
    have hj₀_int : p.1 + (j₀ : ℝ) • p.2 ∈ interactionDomain Ω δ := by
      rw [extendedDomain_def] at hj₀_ext
      exact hj₀_ext.elim (fun hΩ' ↦ absurd hΩ' hj₀_spec.2) id
    have hu_j₀_zero : u_m (p.1 + (j₀ : ℝ) • p.2) = 0 := by
      by_contra hne
      exact hint j₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀_leK))
        (hZ_sub_int ⟨hj₀_int, hne⟩)
    have hu_0_eq : u p.1 = u_m (p.1 + (0 : ℕ) • p.2) := by
      by_contra hne
      exact hrep 0 (Finset.mem_range.mpr (Nat.succ_pos K))
        (hZ_sub_rep ⟨by simpa using subset_extendedDomain Ω δ hxΩ, by simpa using hne⟩)
    have htelesc : u p.1 = ∑ j ∈ Finset.range j₀,
        (u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2)) := by
      rw [hu_0_eq]
      simpa [hu_j₀_zero] using
        (Finset.sum_range_sub' (fun j : ℕ ↦ u_m (p.1 + (j : ℝ) • p.2)) j₀).symm
    have hcs : (u p.1) ^ 2 ≤ (K : ℝ) * ∑ j ∈ Finset.range j₀,
        (u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2)) ^ 2 := by
      rw [htelesc]
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range j₀)
        (f := fun j : ℕ ↦ u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2))
      rw [Finset.card_range] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj₀_leK)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hterm_le : ∀ j ∈ Finset.range j₀,
        ENNReal.ofReal ((u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2)) ^ 2) ≤
          ENNReal.ofReal κ⁻¹ * F j p := fun j hj ↦ by
      have hj_lt : j < j₀ := Finset.mem_range.mp hj
      have hj1_ext : p.1 + (j : ℝ) • p.2 ∈ extendedDomain Ω δ :=
        subset_extendedDomain Ω δ (hprev_in j hj_lt)
      have hj2_ext : p.1 + ((j + 1 : ℕ) : ℝ) • p.2 ∈ extendedDomain Ω δ := by
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj_lt) with hj1_lt | hj1_eq
        · exact subset_extendedDomain Ω δ (hprev_in (j + 1) hj1_lt)
        · rw [Nat.succ_eq_add_one] at hj1_eq; rw [hj1_eq]; exact hj₀_ext
      have hFj : F j p = ENNReal.ofReal (K_sc ‖p.2‖ *
          (u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2)) ^ 2) := by
        dsimp only [F]
        exact Set.indicator_of_mem (show p ∈ {p : E × E |
          p.1 + (j : ℝ) • p.2 ∈ extendedDomain Ω δ ∧
          p.1 + ((j + 1 : ℕ) : ℝ) • p.2 ∈ extendedDomain Ω δ} from ⟨hj1_ext, hj2_ext⟩) _
      rw [hFj, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv : 1 ≤ κ⁻¹ * K_sc ‖p.2‖ := by
        rw [inv_mul_eq_div]
        exact (one_le_div hκ_pos).mpr hK_ge
      nlinarith [sq_nonneg (u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2))]
    calc ENNReal.ofReal ((u p.1) ^ 2)
        ≤ ENNReal.ofReal ((K : ℝ) * ∑ j ∈ Finset.range j₀,
            (u_m (p.1 + (j : ℝ) • p.2) - u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2)) ^ 2) :=
          ENNReal.ofReal_le_ofReal hcs
      _ = ENNReal.ofReal (K : ℝ) * ∑ j ∈ Finset.range j₀,
            ENNReal.ofReal ((u_m (p.1 + (j : ℝ) • p.2) -
              u_m (p.1 + ((j + 1 : ℕ) : ℝ) • p.2)) ^ 2) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg K),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      _ ≤ ENNReal.ofReal (K : ℝ) * ∑ j ∈ Finset.range j₀, (ENNReal.ofReal κ⁻¹ * F j p) := by
          gcongr with j hj; exact hterm_le j hj
      _ = ENNReal.ofReal ((K : ℝ) * κ⁻¹) * ∑ j ∈ Finset.range j₀, F j p := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
      _ ≤ ENNReal.ofReal ((K : ℝ) * κ⁻¹) * ∑ j ∈ Finset.range K, F j p := by gcongr
  have hLHS : volume B * (∫⁻ x in Ω, ENNReal.ofReal ((u x) ^ 2)) =
      ∫⁻ p in Ω ×ˢ B, ENNReal.ofReal ((u p.1) ^ 2) ∂((volume : Measure E).prod volume) := by
    have hae_Ω : (fun x ↦ ENNReal.ofReal ((u x) ^ 2)) =ᵐ[volume.restrict Ω]
        fun x ↦ ENNReal.ofReal ((u_m x) ^ 2) :=
      Filter.Eventually.mono
        (ae_mono (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl) hu_ae)
        fun x hx ↦ by dsimp only; rw [hx]
    have hmeas_u : AEMeasurable (fun x ↦ ENNReal.ofReal ((u x) ^ 2)) (volume.restrict Ω) :=
      ((hu_m.pow_const 2).ennreal_ofReal).aemeasurable.congr hae_Ω.symm
    have hmeas_p : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal ((u p.1) ^ 2))
        (((volume : Measure E).prod volume).restrict (Ω ×ˢ B)) := by
      rw [← Measure.prod_restrict]
      exact hmeas_u.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    rw [setLIntegral_prod_symm (fun p : E × E ↦ ENNReal.ofReal ((u p.1) ^ 2)) hmeas_p]
    simp only [setLIntegral_const, mul_comm _ (volume B)]
  set E_u : ℝ≥0∞ := ∫⁻ z : E × E, ENNReal.ofReal
    (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u z.2 - u z.1) ^ 2) ∂(μ_ext.prod μ_ext)
  have hcomb : volume B * (∫⁻ x in Ω, ENNReal.ofReal ((u x) ^ 2)) ≤
      ENNReal.ofReal ((K : ℝ) ^ 2 * κ⁻¹) * E_u := by
    have hmono := setLIntegral_mono_ae' (hΩ_meas.prod Metric.isOpen_ball.measurableSet) hpoint_ae
    rw [← hLHS] at hmono
    have hsum_lint : ∫⁻ p in Ω ×ˢ B, ENNReal.ofReal ((K : ℝ) * κ⁻¹) * ∑ j ∈ Finset.range K, F j p
        ∂((volume : Measure E).prod volume) =
        ENNReal.ofReal ((K : ℝ) * κ⁻¹) * ∑ j ∈ Finset.range K,
          ∫⁻ p in Ω ×ˢ B, F j p ∂((volume : Measure E).prod volume) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum _ (fun j _ ↦ hF_meas j)]
    calc volume B * (∫⁻ x in Ω, ENNReal.ofReal ((u x) ^ 2))
        ≤ ENNReal.ofReal ((K : ℝ) * κ⁻¹) * ∑ j ∈ Finset.range K,
            ∫⁻ p in Ω ×ˢ B, F j p ∂((volume : Measure E).prod volume) := hsum_lint ▸ hmono
      _ ≤ ENNReal.ofReal ((K : ℝ) * κ⁻¹) * ∑ _j ∈ Finset.range K, E_u := by
          gcongr with j _
          exact poincare_shift_term_le hΩ_meas hγ hδ hu_m hu_ae B j
      _ = ENNReal.ofReal ((K : ℝ) ^ 2 * κ⁻¹) * E_u := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hB_eq : volume B = ENNReal.ofReal (volume.real B) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hC_factor : ENNReal.ofReal C = ENNReal.ofReal (κ / (K : ℝ) ^ 2) * volume B := by
    rw [hB_eq, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [C]; ring
  calc ENNReal.ofReal C * (∫⁻ x in Ω, ENNReal.ofReal ((u x) ^ 2))
      = ENNReal.ofReal (κ / (K : ℝ) ^ 2) * (volume B * ∫⁻ x in Ω, ENNReal.ofReal ((u x) ^ 2)) := by
        rw [hC_factor, mul_assoc]
    _ ≤ ENNReal.ofReal (κ / (K : ℝ) ^ 2) * (ENNReal.ofReal ((K : ℝ) ^ 2 * κ⁻¹) * E_u) := by
        gcongr
    _ = E_u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have h1 : (κ / (K : ℝ) ^ 2) * ((K : ℝ) ^ 2 * κ⁻¹) = 1 := by
          field_simp [hκ_pos.ne', (Nat.cast_pos.mpr hK_pos).ne']
        rw [h1, ENNReal.ofReal_one, one_mul]

/-- **Real nonlocal Poincaré inequality**: on a nontrivial finite-dimensional real inner product
space $E$, for any bounded Borel measurable set $\Omega$, horizon $\delta > 0$, and normalized
diffusive kernel $\gamma$, there exists a constant $C > 0$ depending only on
$(E, \Omega, \delta, \gamma)$ such that $C \|u\|_{L^2(\widetilde{\Omega}_{\delta})}^2 \le
\mathcal{E}_{\delta, \gamma}(u, u)$ for every $u \in S_{\delta}(\Omega)$. -/
theorem nonlocalEnergyPoincare [Nontrivial E] {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ}
    (hγ : IsNonlocalDiffKernel E γ) :
    ∃ C > 0, ∀ u : NonlocalEnergySpace E Ω δ γ, C * ‖u.toLp‖ ^ 2 ≤ nonlocalEnergyForm u u := by
  obtain ⟨C, hC_pos, hC⟩ := nonlocalExtEnergy_poincare hΩ_meas hΩ_bdd hδ hγ
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have h1 := hC u.toLp u.ae_zero_interactionDomain
  have hL : ∫⁻ x in Ω, ENNReal.ofReal ((u.toLp x) ^ 2) = ENNReal.ofReal (‖u.toLp‖ ^ 2) := by
    have hint_Ω : Integrable (fun x ↦ (u.toLp x) ^ 2) (volume.restrict Ω) :=
      (Lp.memLp u.toLp).integrable_sq.mono_measure
        (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ω
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      u.norm_toLp_restrict_Omega_eq]
  have hR : ∫⁻ z : E × E, ENNReal.ofReal
      (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (u.toLp z.2 - u.toLp z.1) ^ 2)
      ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) =
      ENNReal.ofReal (nonlocalEnergyForm u u) := by
    have hnn : 0 ≤ᵐ[(volume.restrict (extendedDomain Ω δ)).prod
        (volume.restrict (extendedDomain Ω δ))]
        fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ *
          (u.toLp z.2 - u.toLp z.1) ^ 2 :=
      Filter.Eventually.of_forall fun z ↦
        mul_nonneg (nonlocalDiffKernelScaled_nonneg E hγ.nonneg δ _) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (u.integrable_energy_sq hδ hγ) hnn,
      nonlocalEnergyForm_def]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); ring
  rw [hL, hR, ← ENNReal.ofReal_mul hC_pos.le] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (nonlocalEnergyForm_self_nonneg hγ.nonneg u)).mp h1

/-- Positive definiteness of `nonlocalEnergyForm` on $S_{\delta}(\Omega)$ for bounded Borel
measurable $\Omega$, $\delta > 0$, and normalized diffusive $\gamma$. -/
theorem nonlocalEnergyForm_self_eq_zero_iff [Nontrivial E] {Ω : Set E}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ} (hδ : 0 < δ)
    {γ : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ) {u : NonlocalEnergySpace E Ω δ γ} :
    nonlocalEnergyForm u u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ nonlocalEnergyForm_zero_left 0⟩
  obtain ⟨C, hC_pos, hC⟩ := nonlocalEnergyPoincare hΩ_meas hΩ_bdd hδ hγ
  have hmul0 : C * ‖u.toLp‖ ^ 2 = 0 :=
    le_antisymm (h0 ▸ hC u) (mul_nonneg hC_pos.le (sq_nonneg _))
  rcases mul_eq_zero.mp hmul0 with hC0 | hnorm0
  · exact absurd hC0 hC_pos.ne'
  · exact NonlocalEnergySpace.toLp_injective ((norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)).trans
      NonlocalEnergySpace.toLp_zero.symm)

end Poincare

end NonlocalPDE

end
