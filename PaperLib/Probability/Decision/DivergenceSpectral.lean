/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DivergenceOrliczDuality
public import PaperLib.Probability.Decision.SpectralRiskMeasure

import PaperLib.Data.EReal.Lattice
import PaperLib.Probability.Copula.Measure
import PaperLib.Probability.Coupling.ProductRearrangement
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Quantile

/-!
# Kusuoka and Spectral Representation for $f$-Divergence Risks

This module establishes the spectral (Kusuoka-type) representation of $f$-divergence induced risk
measures on arbitrary probability spaces $(\Omega, P)$:

* `ProbabilityTheory.spectralBall` and `ProbabilityTheory.fDivRisk_eq_iSup_spectralRiskMeasure`:
  exact Dommel--Pichler spectral representation
  $\rho_{P,\phi,\delta}(X) = \sup_{\sigma \in \mathcal{S}_{\phi,\delta}} \rho_\sigma(P_X)$
  for every $X \in L^\psi(P)$ via monotone quantile pushforwards and Fréchet--Hoeffding product
  rearrangement.
* `ProbabilityTheory.cvarSpectrum_mem_spectralBall` and
  `ProbabilityTheory.rvExpectedShortfall_le_fDivRisk_of_spectralBall`: membership of
  `cvarSpectrum α` in `spectralBall φ δ` and the resulting $\mathrm{CVaR}$ domination inequality.

## Main declarations

* `ProbabilityTheory.spectralBall`
* `ProbabilityTheory.fDivRisk_eq_iSup_spectralRiskMeasure`
* `ProbabilityTheory.cvarSpectrum_mem_spectralBall`
* `ProbabilityTheory.rvExpectedShortfall_le_fDivRisk_of_spectralBall`

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section SpectralRepresentation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Spectral ambiguity ball $\mathcal{S}_{\phi,\delta}$ of risk spectra $\sigma$ on $[0, 1)$
satisfying $\phi(\sigma(u)) < \infty$ a.e. on $(0, 1)$ and
$\int_0^1 \phi(\sigma(u))\,du \le \delta$. -/
@[expose] def spectralBall (φ : ℝ → EReal) (δ : ℝ) : Set (ℝ → ℝ) :=
  {σ : ℝ → ℝ | IsRiskSpectrum σ ∧
    (∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), φ (σ u) ≠ ⊤) ∧
    IntegrableOn (fun u ↦ (φ (σ u)).toReal) (Set.Ioo (0 : ℝ) 1) ∧
    ∫ u in Set.Ioo (0 : ℝ) 1, (φ (σ u)).toReal ≤ δ}

/-- Definitional equality for `ProbabilityTheory.spectralBall`. -/
lemma spectralBall_def (φ : ℝ → EReal) (δ : ℝ) :
    spectralBall φ δ = {σ : ℝ → ℝ | IsRiskSpectrum σ ∧
      (∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), φ (σ u) ≠ ⊤) ∧
      IntegrableOn (fun u ↦ (φ (σ u)).toReal) (Set.Ioo (0 : ℝ) 1) ∧
      ∫ u in Set.Ioo (0 : ℝ) 1, (φ (σ u)).toReal ≤ δ} := rfl

/-- Equivalence characterization for `ProbabilityTheory.spectralBall`. -/
@[simp, grind =]
lemma mem_spectralBall_iff {φ : ℝ → EReal} {δ : ℝ} {σ : ℝ → ℝ} :
    σ ∈ spectralBall φ δ ↔ IsRiskSpectrum σ ∧
      (∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), φ (σ u) ≠ ⊤) ∧
      IntegrableOn (fun u ↦ (φ (σ u)).toReal) (Set.Ioo (0 : ℝ) 1) ∧
      ∫ u in Set.Ioo (0 : ℝ) 1, (φ (σ u)).toReal ≤ δ := by rfl

private lemma spectralBall_subset_fDivDensityBall {φ : ℝ → EReal} {δ : ℝ} {σ : ℝ → ℝ}
    (hσ : σ ∈ spectralBall φ δ) :
    σ ∈ fDivDensityBall (volume.restrict (Set.Ioo (0 : ℝ) 1)) φ δ :=
  mem_fDivDensityBall_iff.mpr
    ⟨hσ.1.integrableOn, (ae_restrict_mem measurableSet_Ioo).mono fun _ hu ↦
      hσ.1.nonneg_of_mem_Ioo hu, hσ.1.setIntegral_eq_one, hσ.2.1, hσ.2.2.1, hσ.2.2.2⟩

private lemma quantile_memDivOrlicz {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → EReal}
    {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) :
    MemDivOrlicz (volume.restrict (Set.Ioo (0 : ℝ) 1)) φ (P.map X).quantile := by
  rw [memDivOrlicz_iff] at hX ⊢
  rcases hX with ⟨hmX, t, ht, hfin, hint⟩
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  have hmap_q : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (P.map X).quantile = P.map X :=
    (P.map X).map_quantile_volume_Ioo
  have hS_meas : MeasurableSet {x : ℝ | divConjugate φ (t * |x|) = ⊤} :=
    ((lowerSemicontinuous_divConjugate φ).measurable.comp
      (measurable_const.mul continuous_abs.measurable)) (measurableSet_singleton ⊤)
  have hfin_q : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      divConjugate φ (t * |(P.map X).quantile u|) ≠ ⊤ := by
    rw [ae_iff]
    simp only [not_not]
    rw [show {u : ℝ | divConjugate φ (t * |(P.map X).quantile u|) = ⊤} =
        (P.map X).quantile ⁻¹' {x : ℝ | divConjugate φ (t * |x|) = ⊤} by ext; simp,
      ← Measure.map_apply (Measure.measurable_quantile _) hS_meas, hmap_q,
      Measure.map_apply_of_aemeasurable hmX.aemeasurable hS_meas,
      show X ⁻¹' {x : ℝ | divConjugate φ (t * |x|) = ⊤} =
        {ω | ¬ divConjugate φ (t * |X ω|) ≠ ⊤} by ext; simp]
    exact ae_iff.mp hfin
  have hg_meas : Measurable (fun x : ℝ ↦ (divConjugate φ (t * |x|)).toReal) :=
    ((lowerSemicontinuous_divConjugate φ).measurable.ereal_toReal.comp
      (measurable_const.mul continuous_abs.measurable))
  have hint_map : Integrable (fun x : ℝ ↦ (divConjugate φ (t * |x|)).toReal) (P.map X) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hmX.aemeasurable).mpr hint
  have hint_q : Integrable (fun u ↦ (divConjugate φ (t * |(P.map X).quantile u|)).toReal)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable
      (Measure.measurable_quantile _).aemeasurable).mp (hmap_q.symm ▸ hint_map)
  exact ⟨(Measure.measurable_quantile _).aestronglyMeasurable, t, ht, hfin_q, hint_q⟩

private lemma spectralRiskMeasure_le_fDivRisk_of_mem {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0) (δ : ℝ)
    {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) {σ : ℝ → ℝ} (hσ : σ ∈ spectralBall φ δ) :
    ((spectralRiskMeasure σ (P.map X) : ℝ) : EReal) ≤ fDivRisk P φ δ X := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure U := by
    change IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [← unitUniformMeasure_eq_Ioo]; infer_instance
  have hweak := integral_mul_le_fDivRisk_of_mem_fDivDensityBall hbot h1 δ
    (quantile_memDivOrlicz hX) (spectralBall_subset_fDivDensityBall hσ)
  have hcongr : ∫ u, (P.map X).quantile u * σ u ∂U = spectralRiskMeasure σ (P.map X) := by
    rw [spectralRiskMeasure_apply]
    exact integral_congr_ae (ae_of_all _ fun u ↦ mul_comm _ _)
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aestronglyMeasurable.aemeasurable).mpr inferInstance
  have hrisk_eq : fDivRisk U φ δ (P.map X).quantile = fDivRisk P φ δ X := by
    have h1' := fDivRisk_comp_measurable (P := U) (π := (P.map X).quantile)
      (Measure.measurable_quantile _).aemeasurable φ δ (c := id) aestronglyMeasurable_id
    have h2' := fDivRisk_comp_measurable (P := P) (π := X) hX.aestronglyMeasurable.aemeasurable
      φ δ (c := id) aestronglyMeasurable_id
    rw [(P.map X).map_quantile_volume_Ioo] at h1'
    exact h1'.symm.trans h2'
  rwa [hcongr, hrisk_eq] at hweak

private lemma pushforward_quantile_mem_spectralBall {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hlsc : LowerSemicontinuous φ) {δ : ℝ} {Z Z₀ : Ω → ℝ}
    (hZ₀_meas : Measurable Z₀) (hZ₀_nn : ∀ ω, 0 ≤ Z₀ ω) (hZ_ae : Z =ᵐ[P] Z₀)
    (hZ : Z ∈ fDivDensityBall P φ δ) :
    (P.map Z₀).quantile ∈ spectralBall φ δ := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure (P.map Z₀) :=
    (Measure.isProbabilityMeasure_map_iff hZ₀_meas.aemeasurable).mpr inferInstance
  rw [mem_fDivDensityBall_iff] at hZ
  rcases hZ with ⟨hZ_int, _, hZ_one, hφZ_top, hφZ_int, hφZ_le⟩
  let σ : ℝ → ℝ := (P.map Z₀).quantile
  have hZ₀_one : ∫ ω, Z₀ ω ∂P = 1 := (integral_congr_ae hZ_ae.symm).trans hZ_one
  have hmap_nn : ∀ᵐ z ∂(P.map Z₀), z ∈ Set.Ici (0 : ℝ) :=
    (ae_map_iff hZ₀_meas.aemeasurable measurableSet_Ici).mpr (ae_of_all _ hZ₀_nn)
  have hσ_nn : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ σ t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [σ, Measure.quantile_of_nonpos]
    · exact ordConnected_Ici.quantile_mem hmap_nn ht_pos ht.2
  have hσ_mono : MonotoneOn σ (Set.Ico (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hle
    rcases ht₁.1.eq_or_lt with rfl | ht₁_pos
    · rw [show σ 0 = 0 from Measure.quantile_of_nonpos _ le_rfl]
      exact hσ_nn t₂ ht₂
    · exact (P.map Z₀).monotoneOn_quantile ⟨ht₁_pos, ht₁.2⟩ ⟨ht₁_pos.trans_le hle, ht₂.2⟩ hle
  have hσ_int1 : ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1 := by
    have hint_id : ∫ z : ℝ, z ∂(P.map Z₀) = ∫ ω, Z₀ ω ∂P :=
      integral_map hZ₀_meas.aemeasurable
        (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (fun x : ℝ ↦ x) (P.map Z₀))
    rw [Measure.setIntegral_quantile_eq_integral, hint_id]
    exact hZ₀_one
  have hmap_σ : U.map σ = P.map Z₀ := (P.map Z₀).map_quantile_volume_Ioo
  have hS_meas : MeasurableSet {z : ℝ | φ z = ⊤} :=
    hlsc.measurable (measurableSet_singleton ⊤)
  have hφ_top : ∀ᵐ u ∂U, φ (σ u) ≠ ⊤ := by
    rw [ae_iff]
    simp only [not_not]
    rw [show {u : ℝ | φ (σ u) = ⊤} = σ ⁻¹' {z : ℝ | φ z = ⊤} by ext; simp,
      ← Measure.map_apply (Measure.measurable_quantile _) hS_meas, hmap_σ,
      Measure.map_apply hZ₀_meas hS_meas]
    have hsub : {ω | φ (Z₀ ω) = ⊤} =ᵐ[P] {ω | ¬ φ (Z ω) ≠ ⊤} :=
      hZ_ae.mono fun _ hω ↦ by simp [hω]
    exact (measure_congr hsub).trans (ae_iff.mp hφZ_top)
  have hφ_meas : Measurable (fun z : ℝ ↦ (φ z).toReal) := hlsc.measurable.ereal_toReal
  have hφ_Z₀_int : Integrable (fun ω ↦ (φ (Z₀ ω)).toReal) P :=
    hφZ_int.congr (hZ_ae.mono fun _ hω ↦ congrArg (fun z ↦ (φ z).toReal) hω)
  have hφ_map_int : Integrable (fun z ↦ (φ z).toReal) (P.map Z₀) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable hZ₀_meas.aemeasurable).mpr hφ_Z₀_int
  have hφ_σ_int : IntegrableOn (fun u ↦ (φ (σ u)).toReal) (Set.Ioo (0 : ℝ) 1) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable
      (Measure.measurable_quantile _).aemeasurable).mp (hmap_σ.symm ▸ hφ_map_int)
  have hφ_σ_le : ∫ u in Set.Ioo (0 : ℝ) 1, (φ (σ u)).toReal ≤ δ := by
    have heq1 : ∫ u in Set.Ioo (0 : ℝ) 1, (φ (σ u)).toReal =
        ∫ z, (φ z).toReal ∂(U.map σ) :=
      (integral_map (Measure.measurable_quantile _).aemeasurable
        hφ_meas.aestronglyMeasurable).symm
    have heq2 : ∫ z, (φ z).toReal ∂(P.map Z₀) = ∫ ω, (φ (Z₀ ω)).toReal ∂P :=
      integral_map hZ₀_meas.aemeasurable hφ_meas.aestronglyMeasurable
    rw [heq1, hmap_σ, heq2,
      integral_congr_ae (hZ_ae.symm.mono fun _ hω ↦ congrArg (fun z ↦ (φ z).toReal) hω)]
    exact hφZ_le
  exact ⟨isRiskSpectrum_iff.mpr ⟨hσ_nn, hσ_mono, hσ_int1⟩, hφ_top, hφ_σ_int, hφ_σ_le⟩

private lemma trunc_abs_le (n : ℕ) (x : ℝ) : |max (-(n : ℝ)) (min (n : ℝ) x)| ≤ |x| := by
  rcases le_total x (-(n : ℝ)) with hlo | hlo
  · rw [min_eq_right (hlo.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])), max_eq_left hlo,
      abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      abs_of_nonpos (hlo.trans (by linarith [Nat.cast_nonneg (α := ℝ) n]))]
    linarith
  · rcases le_total x (n : ℝ) with hhi | hhi
    · rw [min_eq_right hhi, max_eq_right hlo]
    · rw [min_eq_left hhi, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg ((Nat.cast_nonneg (α := ℝ) n).trans hhi)]
      exact hhi

private lemma integral_trunc_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ Z₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hZ₀_meas : Measurable Z₀)
    (hZ₀_nn : ∀ ω, 0 ≤ Z₀ ω) (hσ_nn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (P.map Z₀).quantile u)
    (n : ℕ) :
    ∫ ω, max (-(n : ℝ)) (min (n : ℝ) (X₀ ω)) * min (n : ℝ) (Z₀ ω) ∂P ≤
      ∫ u in Set.Ioo (0 : ℝ) 1,
        max (-(n : ℝ)) (min (n : ℝ) ((P.map X₀).quantile u)) *
          min (n : ℝ) ((P.map Z₀).quantile u) := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let f_n : ℝ → ℝ := fun x ↦ max (-(n : ℝ)) (min (n : ℝ) x)
  let h_n : ℝ → ℝ := fun x ↦ f_n x + (n : ℝ)
  let g_n : ℝ → ℝ := fun z ↦ min (n : ℝ) z
  let X_n : Ω → ℝ := fun ω ↦ f_n (X₀ ω)
  let Z_n : Ω → ℝ := fun ω ↦ g_n (Z₀ ω)
  have hf_meas : Measurable f_n := measurable_const.max (measurable_const.min measurable_id)
  have hg_meas : Measurable g_n := measurable_const.min measurable_id
  have hX_n_meas : Measurable X_n := hf_meas.comp hX₀_meas
  have hZ_n_meas : Measurable Z_n := hg_meas.comp hZ₀_meas
  have hh_meas : Measurable (fun ω ↦ h_n (X₀ ω)) := hX_n_meas.add measurable_const
  have h_mono : Monotone h_n := fun _ _ hxy ↦
    add_le_add (max_le_max le_rfl (min_le_min le_rfl hxy)) le_rfl
  have g_mono : Monotone g_n := fun _ _ hxy ↦ min_le_min le_rfl hxy
  let π_n : Measure (ℝ × ℝ) := P.map fun ω ↦ (h_n (X₀ ω), Z_n ω)
  have hπ_cpl : TauCeti.IsCoupling π_n (P.map fun ω ↦ h_n (X₀ ω)) (P.map Z_n) :=
    ⟨Measure.fst_map_prodMk hh_meas hZ_n_meas, Measure.snd_map_prodMk hh_meas hZ_n_meas⟩
  have : IsProbabilityMeasure (P.map X₀) :=
    (Measure.isProbabilityMeasure_map_iff hX₀_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z₀) :=
    (Measure.isProbabilityMeasure_map_iff hZ₀_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map fun ω ↦ h_n (X₀ ω)) :=
    (Measure.isProbabilityMeasure_map_iff hh_meas.aemeasurable).mpr inferInstance
  have hneg_le : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrearr := integral_mul_le_integral_quantile_mul_of_ae_mem_Icc (a := 2 * (n : ℝ))
    (b := (n : ℝ)) hπ_cpl
    ((ae_map_iff hh_meas.aemeasurable measurableSet_Icc).mpr (ae_of_all _ fun ω ↦
      ⟨by linarith [le_max_left (-(n : ℝ)) (min (n : ℝ) (X₀ ω))],
       by linarith [max_le hneg_le (min_le_left (n : ℝ) (X₀ ω))]⟩))
    ((ae_map_iff hZ_n_meas.aemeasurable measurableSet_Icc).mpr (ae_of_all _ fun ω ↦
      ⟨le_min (Nat.cast_nonneg n) (hZ₀_nn ω), min_le_left _ _⟩))
  have hX_n_le : ∀ ω, |X_n ω| ≤ (n : ℝ) := fun ω ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hZ_n_le : ∀ ω, |Z_n ω| ≤ (n : ℝ) := fun ω ↦ abs_le.mpr
    ⟨by linarith [le_min (Nat.cast_nonneg (α := ℝ) n) (hZ₀_nn ω)], min_le_left _ _⟩
  have hlhs : ∫ p, p.1 * p.2 ∂π_n = ∫ ω, X_n ω * Z_n ω ∂P + (n : ℝ) * ∫ ω, Z_n ω ∂P := by
    rw [integral_map (hh_meas.prodMk hZ_n_meas).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    have hXZ_n_int : Integrable (fun ω ↦ X_n ω * Z_n ω) P :=
      Integrable.of_bound (hX_n_meas.mul hZ_n_meas).aestronglyMeasurable ((n : ℝ) * n)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hX_n_le ω) (hZ_n_le ω) (abs_nonneg _) (Nat.cast_nonneg n))
    have hnZ_n_int : Integrable (fun ω ↦ (n : ℝ) * Z_n ω) P :=
      Integrable.of_bound (measurable_const.mul hZ_n_meas).aestronglyMeasurable ((n : ℝ) * n)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          exact mul_le_mul_of_nonneg_left (hZ_n_le ω) (Nat.cast_nonneg n))
    simp_rw [h_n, add_mul]
    rw [integral_add hXZ_n_int hnZ_n_int, integral_const_mul]
  have hq1 : (P.map fun ω ↦ h_n (X₀ ω)).quantile =ᵐ[unitUniformMeasure]
      fun u ↦ h_n ((P.map X₀).quantile u) := by
    rw [show (P.map fun ω ↦ h_n (X₀ ω)) = (P.map X₀).map h_n from
      (Measure.map_map h_mono.measurable hX₀_meas).symm]
    exact quantile_map_ae_of_monotone h_mono
  have hq2 : (P.map Z_n).quantile =ᵐ[unitUniformMeasure] fun u ↦ g_n ((P.map Z₀).quantile u) := by
    rw [show P.map Z_n = (P.map Z₀).map g_n from
      (Measure.map_map hg_meas hZ₀_meas).symm]
    exact quantile_map_ae_of_monotone g_mono
  have : IsProbabilityMeasure U := by
    change IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [← unitUniformMeasure_eq_Ioo]; infer_instance
  have hf_q_le : ∀ u, |f_n ((P.map X₀).quantile u)| ≤ (n : ℝ) := fun u ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hg_q_le : ∀ᵐ u ∂U, |g_n ((P.map Z₀).quantile u)| ≤ (n : ℝ) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ abs_le.mpr
      ⟨by linarith [le_min (Nat.cast_nonneg (α := ℝ) n) (hσ_nn u hu)], min_le_left _ _⟩
  have hf_q_int : Integrable
      (fun u ↦ f_n ((P.map X₀).quantile u) * g_n ((P.map Z₀).quantile u)) U :=
    Integrable.of_bound ((hf_meas.comp (Measure.measurable_quantile _)).mul
      (hg_meas.comp (Measure.measurable_quantile _))).aestronglyMeasurable ((n : ℝ) * n)
      (hg_q_le.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_q_le u) hu (abs_nonneg _) (Nat.cast_nonneg n))
  have hn_q_int : Integrable (fun u ↦ (n : ℝ) * g_n ((P.map Z₀).quantile u)) U :=
    Integrable.of_bound (measurable_const.mul
      (hg_meas.comp (Measure.measurable_quantile _))).aestronglyMeasurable ((n : ℝ) * n)
      (hg_q_le.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))
  have hZ_eq_int : ∫ u in Set.Ioo (0 : ℝ) 1, g_n ((P.map Z₀).quantile u) = ∫ ω, Z_n ω ∂P := by
    have h1' : ∫ u in Set.Ioo (0 : ℝ) 1, g_n ((P.map Z₀).quantile u) =
        ∫ z, g_n z ∂(U.map (P.map Z₀).quantile) :=
      (integral_map (Measure.measurable_quantile _).aemeasurable
        hg_meas.aestronglyMeasurable).symm
    rw [h1', (P.map Z₀).map_quantile_volume_Ioo]
    exact integral_map hZ₀_meas.aemeasurable hg_meas.aestronglyMeasurable
  have hrhs : ∫ u in (0 : ℝ)..1,
      (P.map fun ω ↦ h_n (X₀ ω)).quantile u * (P.map Z_n).quantile u =
      (∫ u in Set.Ioo (0 : ℝ) 1, f_n ((P.map X₀).quantile u) * g_n ((P.map Z₀).quantile u)) +
        (n : ℝ) * ∫ ω, Z_n ω ∂P := by
    rw [← integral_unitUniformMeasure]
    have hae_prod : (fun u ↦ (P.map fun ω ↦ h_n (X₀ ω)).quantile u * (P.map Z_n).quantile u)
        =ᵐ[unitUniformMeasure]
        fun u ↦ (f_n ((P.map X₀).quantile u) + (n : ℝ)) * g_n ((P.map Z₀).quantile u) := by
      filter_upwards [hq1, hq2] with u h1' h2'
      rw [h1', h2']
    rw [integral_congr_ae hae_prod, unitUniformMeasure_eq_Ioo]
    simp_rw [add_mul]
    rw [integral_add hf_q_int hn_q_int, integral_const_mul, hZ_eq_int]
  linarith [hrearr, hlhs, hrhs]

private lemma integral_mul_le_spectralRiskMeasure_quantile {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0) {δ : ℝ}
    {X X₀ Z Z₀ : Ω → ℝ} (hX : MemDivOrlicz P φ X) (hZ : Z ∈ fDivDensityBall P φ δ)
    (hX₀_meas : Measurable X₀) (hX_ae : X =ᵐ[P] X₀)
    (hZ₀_meas : Measurable Z₀) (hZ₀_nn : ∀ ω, 0 ≤ Z₀ ω) (hZ_ae : Z =ᵐ[P] Z₀)
    (hσ_ball : (P.map Z₀).quantile ∈ spectralBall φ δ) :
    ∫ ω, X ω * Z ω ∂P ≤ spectralRiskMeasure (P.map Z₀).quantile (P.map X) := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure U := by
    change IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [← unitUniformMeasure_eq_Ioo]; infer_instance
  have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P :=
    integrable_mul_of_memDivOrlicz_of_mem_fDivDensityBall hbot h1 hX hZ
  have hX₀Z₀_int : Integrable (fun ω ↦ X₀ ω * Z₀ ω) P :=
    hXZ_int.congr (hX_ae.mp (hZ_ae.mono fun _ hZω hXω ↦ by dsimp only; rw [hXω, hZω]))
  have hint_eq : ∫ ω, X ω * Z ω ∂P = ∫ ω, X₀ ω * Z₀ ω ∂P :=
    integral_congr_ae (hX_ae.mp (hZ_ae.mono fun _ hZω hXω ↦ by dsimp only; rw [hXω, hZω]))
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ∫ ω, max (-(n : ℝ)) (min (n : ℝ) (X₀ ω)) * min (n : ℝ) (Z₀ ω) ∂P)
      atTop (𝓝 (∫ ω, X₀ ω * Z₀ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |X₀ ω * Z₀ ω|) (fun n ↦ ?_)
      hX₀Z₀_int.abs (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · exact ((measurable_const.max (measurable_const.min hX₀_meas)).mul
        (measurable_const.min hZ₀_meas)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1' := trunc_abs_le n (X₀ ω)
      have h2' : |min (n : ℝ) (Z₀ ω)| ≤ |Z₀ ω| := by
        rw [abs_of_nonneg (le_min (Nat.cast_nonneg n) (hZ₀_nn ω)), abs_of_nonneg (hZ₀_nn ω)]
        exact min_le_right _ _
      exact mul_le_mul h1' h2' (abs_nonneg _) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (Nat.ceil |X₀ ω|) (Nat.ceil (Z₀ ω)))] with n hn
      have hx : |X₀ ω| ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
      have hz : Z₀ ω ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      rcases abs_le.mp hx with ⟨hlo, hhi⟩
      rw [min_eq_right hhi, max_eq_right hlo, min_eq_right hz]
  have hq_int : Integrable
      (fun u ↦ (P.map X₀).quantile u * (P.map Z₀).quantile u) U :=
    integrable_mul_of_memDivOrlicz_of_mem_fDivDensityBall hbot h1
      (quantile_memDivOrlicz (hX.congr_ae hX_ae)) (spectralBall_subset_fDivDensityBall hσ_ball)
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
      max (-(n : ℝ)) (min (n : ℝ) ((P.map X₀).quantile u)) *
        min (n : ℝ) ((P.map Z₀).quantile u))
      atTop (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, (P.map X₀).quantile u * (P.map Z₀).quantile u)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun u ↦ |(P.map X₀).quantile u * (P.map Z₀).quantile u|) (fun n ↦ ?_) hq_int.abs
      (fun n ↦ ?_) ?_
    · exact ((measurable_const.max (measurable_const.min (Measure.measurable_quantile _))).mul
        (measurable_const.min (Measure.measurable_quantile _))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hnn := hσ_ball.1.nonneg_of_mem_Ioo hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1' := trunc_abs_le n ((P.map X₀).quantile u)
      have h2' : |min (n : ℝ) ((P.map Z₀).quantile u)| ≤ |(P.map Z₀).quantile u| := by
        rw [abs_of_nonneg (le_min (Nat.cast_nonneg n) hnn), abs_of_nonneg hnn]
        exact min_le_right _ _
      exact mul_le_mul h1' h2' (abs_nonneg _) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (Nat.ceil |(P.map X₀).quantile u|)
        (Nat.ceil ((P.map Z₀).quantile u)))] with n hn
      have hx : |(P.map X₀).quantile u| ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
      have hz : (P.map Z₀).quantile u ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      rcases abs_le.mp hx with ⟨hlo, hhi⟩
      rw [min_eq_right hhi, max_eq_right hlo, min_eq_right hz]
  have hle_trunc := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Eventually.of_forall (integral_trunc_step_le hX₀_meas hZ₀_meas hZ₀_nn
      (fun _ hu ↦ hσ_ball.1.nonneg_of_mem_Ioo hu)))
  have hrhs_eq : ∫ u in Set.Ioo (0 : ℝ) 1, (P.map X₀).quantile u * (P.map Z₀).quantile u =
      spectralRiskMeasure (P.map Z₀).quantile (P.map X) := by
    rw [spectralRiskMeasure_apply, Measure.map_congr hX_ae]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
  linarith [hint_eq, hle_trunc, hrhs_eq]

/-- **Spectral (Kusuoka) representation of `fDivRisk`**: for every `X ∈ MemDivOrlicz P φ`,
`δ ≥ 0`, and `(∃ z₁ < 1, φ z₁ ≠ ⊤) ∨ (∀ z > 1, φ z = ⊤)`,
`fDivRisk P φ δ X = ⨆ σ ∈ spectralBall φ δ, spectralRiskMeasure σ (P.map X)`. -/
theorem fDivRisk_eq_iSup_spectralRiskMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0)
    (hor : (∃ z₁ < 1, φ z₁ ≠ ⊤) ∨ (∀ z > 1, φ z = ⊤))
    {δ : ℝ} (hδ : 0 ≤ δ) {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) :
    fDivRisk P φ δ X =
      ⨆ σ ∈ spectralBall φ δ, ((spectralRiskMeasure σ (P.map X) : ℝ) : EReal) := by
  refine le_antisymm ?_
    (iSup₂_le fun σ hσ ↦ spectralRiskMeasure_le_fDivRisk_of_mem hbot h1 δ hX hσ)
  by_cases hgt : ∀ z > 1, φ z = ⊤
  · rw [fDivRisk_eq_integral_of_forall_gt_one_eq_top hconv hlsc hbot hneg h1 hgt hδ
      (hX.integrable h1)]
    have h1_ball : (fun _ : ℝ ↦ (1 : ℝ)) ∈ spectralBall φ δ :=
      ⟨isRiskSpectrum_const_one, ae_of_all _ fun _ ↦ by simp [h1],
        by simp [h1], by simp [h1, hδ]⟩
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aestronglyMeasurable.aemeasurable).mpr inferInstance
    have hid : ∫ ω, X ω ∂P = spectralRiskMeasure (fun _ ↦ 1) (P.map X) := by
      have hint_id : ∫ x : ℝ, x ∂(P.map X) = ∫ ω, X ω ∂P :=
        integral_map hX.aestronglyMeasurable.aemeasurable
          (continuous_id.aestronglyMeasurable :
            AEStronglyMeasurable (fun x : ℝ ↦ x) (P.map X))
      rw [spectralRiskMeasure_const_one, hint_id]
    rw [hid]
    exact le_iSup₂_of_le (fun _ : ℝ ↦ (1 : ℝ)) h1_ball le_rfl
  · rw [fDivRisk_eq_iSup_density_of_memDivOrlicz hconv hlsc hbot hneg h1 hor hδ hX]
    refine iSup₂_le fun Z hZ ↦ ?_
    have hZm := (mem_fDivDensityBall_iff).mp hZ
    let X₀ : Ω → ℝ := hX.aestronglyMeasurable.mk X
    have hX₀_meas : Measurable X₀ := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hX_ae : X =ᵐ[P] X₀ := hX.aestronglyMeasurable.ae_eq_mk
    let Z₀ : Ω → ℝ := fun ω ↦ max 0 (hZm.1.aestronglyMeasurable.mk Z ω)
    have hZ₀_meas : Measurable Z₀ :=
      measurable_const.max hZm.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hZ₀_nn : ∀ ω, 0 ≤ Z₀ ω := fun ω ↦ le_max_left _ _
    have hZ_ae : Z =ᵐ[P] Z₀ := by
      filter_upwards [hZm.2.1, hZm.1.aestronglyMeasurable.ae_eq_mk] with ω hnn heq
      dsimp only [Z₀]; rw [← heq, max_eq_right hnn]
    have hσ_ball := pushforward_quantile_mem_spectralBall hlsc hZ₀_meas hZ₀_nn hZ_ae hZ
    have hle := integral_mul_le_spectralRiskMeasure_quantile hbot h1 hX hZ hX₀_meas hX_ae
      hZ₀_meas hZ₀_nn hZ_ae hσ_ball
    exact (EReal.coe_le_coe_iff.mpr hle).trans (le_iSup₂_of_le (P.map Z₀).quantile hσ_ball le_rfl)

/-- Membership of the $\mathrm{CVaR}$ spectrum `cvarSpectrum α` (`α ∈ Ioo 0 1`) in
`spectralBall φ δ` under the dual feasibility condition
`α * φ 0 + (1 - α) * φ (1 - α)⁻¹ ≤ δ`. -/
theorem cvarSpectrum_mem_spectralBall {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥)
    {α δ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hcond : ((α : EReal) * φ 0 + ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹) ≤ (δ : EReal)) :
    cvarSpectrum α ∈ spectralBall φ δ := by
  have hα_pos : 0 < α := hα.1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hφ0_top : φ 0 ≠ ⊤ := fun htop ↦ by
    have hm_nbot : ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹ ≠ ⊥ := by
      induction hval : φ (1 - α)⁻¹ with
      | bot => exact absurd hval (hbot _)
      | top => rw [EReal.coe_mul_top_of_pos h1α_pos]; simp
      | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    rw [htop, EReal.coe_mul_top_of_pos hα_pos, EReal.top_add_of_ne_bot hm_nbot] at hcond
    exact EReal.coe_ne_top δ (top_le_iff.mp hcond)
  have hφ1_top : φ (1 - α)⁻¹ ≠ ⊤ := fun htop ↦ by
    have hm_nbot : (α : EReal) * φ 0 ≠ ⊥ := by
      induction hval : φ 0 with
      | bot => exact absurd hval (hbot _)
      | top => rw [EReal.coe_mul_top_of_pos hα_pos]; simp
      | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    rw [htop, EReal.coe_mul_top_of_pos h1α_pos, EReal.add_top_of_ne_bot hm_nbot] at hcond
    exact EReal.coe_ne_top δ (top_le_iff.mp hcond)
  have hne_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), u ≠ α :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hval_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      cvarSpectrum α u = if u < α then 0 else (1 - α)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_ae] with u hu hne
    rw [cvarSpectrum_apply]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, hlt.not_ge]
    · simp [hgt.not_gt, hgt.le, hu.2.le]
  have hind_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (φ (cvarSpectrum α u)).toReal =
        Set.indicator (Set.Ioo (0 : ℝ) α) (fun _ ↦ (φ 0).toReal) u +
        Set.indicator (Set.Ioo α 1) (fun _ ↦ (φ (1 - α)⁻¹).toReal) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_ae, hval_ae] with u hu hne hcv
    rw [hcv]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem1 : u ∈ Set.Ioo (0 : ℝ) α := ⟨hu.1, hlt⟩
      have hnot2 : u ∉ Set.Ioo α 1 := fun h ↦ hlt.not_ge h.1.le
      simp [hlt, Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnot2]
    · have hmem2 : u ∈ Set.Ioo α 1 := ⟨hgt, hu.2⟩
      simp [hgt.not_gt, Set.indicator_of_mem hmem2]
  have hi1 : IntegrableOn (Set.indicator (Set.Ioo (0 : ℝ) α) (fun _ ↦ (φ 0).toReal))
      (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_const (hs := by simp)).indicator measurableSet_Ioo
  have hi2 : IntegrableOn (Set.indicator (Set.Ioo α 1) (fun _ ↦ (φ (1 - α)⁻¹).toReal))
      (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_const (hs := by simp)).indicator measurableSet_Ioo
  have hi_sum : IntegrableOn (fun u ↦ (φ (cvarSpectrum α u)).toReal) (Set.Ioo (0 : ℝ) 1) :=
    (hi1.add hi2).congr_fun_ae (hind_ae.mono fun _ hu ↦ hu.symm)
  have hint_eq : ∫ u in Set.Ioo (0 : ℝ) 1, (φ (cvarSpectrum α u)).toReal =
      α * (φ 0).toReal + (1 - α) * (φ (1 - α)⁻¹).toReal := by
    rw [integral_congr_ae hind_ae, integral_add hi1 hi2,
      setIntegral_indicator measurableSet_Ioo, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo le_rfl hα.2.le),
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo hα.1.le le_rfl),
      setIntegral_const, setIntegral_const, Measure.real, Measure.real, Real.volume_Ioo,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hα_pos.le,
      ENNReal.toReal_ofReal h1α_pos.le, smul_eq_mul, smul_eq_mul]
  have ha₀ : φ 0 = ((φ 0).toReal : EReal) := (EReal.coe_toReal hφ0_top (hbot 0)).symm
  have ha₁ : φ (1 - α)⁻¹ = ((φ (1 - α)⁻¹).toReal : EReal) :=
    (EReal.coe_toReal hφ1_top (hbot _)).symm
  rw [ha₀, ha₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcond
  refine ⟨isRiskSpectrum_cvarSpectrum ⟨hα_pos.le, hα.2⟩, ?_, hi_sum, hint_eq ▸ hcond⟩
  filter_upwards [hval_ae] with u hu
  rw [hu]
  split_ifs <;> assumption

/-- **$\mathrm{CVaR}$ domination from spectral representation**: for every `X ∈ MemDivOrlicz P φ`
and `α ∈ Ioo 0 1` satisfying `α * φ 0 + (1 - α) * φ (1 - α)⁻¹ ≤ δ`,
`rvExpectedShortfall P α X ≤ fDivRisk P φ δ X`. -/
theorem rvExpectedShortfall_le_fDivRisk_of_spectralBall {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0) {α δ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hcond : ((α : EReal) * φ 0 + ((1 - α : ℝ) : EReal) * φ (1 - α)⁻¹) ≤ (δ : EReal))
    {X : Ω → ℝ} (hX : MemDivOrlicz P φ X) :
    ((rvExpectedShortfall P α X : ℝ) : EReal) ≤ fDivRisk P φ δ X := by
  rw [rvExpectedShortfall_apply,
    ← spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall ⟨hα.1.le, hα.2⟩]
  exact spectralRiskMeasure_le_fDivRisk_of_mem hbot h1 δ hX
    (cvarSpectrum_mem_spectralBall hbot hα hcond)

end SpectralRepresentation

end ProbabilityTheory
