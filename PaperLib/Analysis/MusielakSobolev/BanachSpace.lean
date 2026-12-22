/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.MusielakFunction
public import Mathlib.MeasureTheory.Function.AEEqFun

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quotient Musielak--Orlicz Banach Spaces, Hölder Inequality, and Modular--Norm Equivalence

Musielak--Orlicz modulars `genMusielakModular`, Bochner modular integrals `musielakIntegral`,
extended/real Luxemburg norms `eMusielakLuxemburgNorm` / `musielakLuxemburgNorm`, the quotient
Banach space `MusielakOrliczSpace E Φ μ` over `X →ₘ[μ] E` with unconditional Riesz--Fischer
completeness, Hölder inequality against `genComplement Φ`, modular--norm comparisons under uniform
scaling `(ℓ, m)`, and the variable-exponent power lemma.

## Main declarations

* Modulars & norms: `genMusielakModular`, `musielakIntegral`, `eMusielakLuxemburgNorm`,
  `musielakLuxemburgNorm`, `eMusielakLuxemburgNorm_le_coe_iff`, `eMusielakLuxemburgNorm_le_one_iff`,
  `genMusielakModular_div_eMusielakLuxemburgNorm_le_one`,
  `eMusielakLuxemburgNorm_eq_zero_iff_ae_eq_zero`, `eMusielakLuxemburgNorm_add_le`,
  `eMusielakLuxemburgNorm_const_smul`, `eMusielakLuxemburgNorm_lt_top_of_genMusielakModular_lt_top`.
* Quotient Banach space: `MemGenMusielakOrlicz`, `MemGenMusielakOrlicz.of_integrable`,
  `MemGenMusielakOrlicz.of_bdd_support`, `MusielakOrliczSpace`,
  `MemGenMusielakOrlicz.toMusielakOrliczSpace`, `MusielakOrliczSpace.instNormedAddCommGroup`,
  `MusielakOrliczSpace.instNormedSpace`, `MusielakOrliczSpace.instCompleteSpace`,
  `fact_isGenNFunction_genComplement`, `MusielakOrliczSpace.norm_le_musielakIntegral_add_one`,
  `MusielakOrliczSpace.indicatorConstOfBdd`,
  `MusielakOrliczSpace.tendsto_norm_indicatorConstOfBdd_of_tendsto_measure`.
* Hölder, scaling, power lemma, witnesses: `MusielakOrliczSpace.integrable_inner`,
  `MusielakOrliczSpace.abs_integral_inner_le`, `MusielakOrliczSpace.integral_norm_mul_le`,
  `MusielakOrliczSpace.integrable_mul`, `MusielakOrliczSpace.abs_integral_mul_le`,
  `memGenMusielakOrlicz_iff_genMusielakModular_lt_top`, `integrable_of_memGenMusielakOrlicz`,
  `MusielakOrliczSpace.musielakIntegral_div_norm_eq_one`,
  `MusielakOrliczSpace.norm_le_one_iff_musielakIntegral_le_one`,
  `MusielakOrliczSpace.simonenkoLower_norm_le_musielakIntegral`,
  `MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm`,
  `MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero`,
  `MusielakOrliczSpace.bddAbove_range_norm_iff_bddAbove_range_musielakIntegral`,
  `rpow_memGenMusielakOrlicz`, `norm_rpow_le_add`, `nontrivial_musielakOrliczSpace_real`,
  `not_memGenMusielakOrlicz_const_one_volume`.

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory
private lemma genMono {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    (x : X) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Φ x a ≤ Φ x b :=
  (hΦ.isNFunction x).strictMonoOn_Ici.monotoneOn ha (ha.trans hab) hab

private lemma genOfRealMono {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) (x : X) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal (Φ x a) ≤ ENNReal.ofReal (Φ x b) :=
  ENNReal.ofReal_le_ofReal (genMono hΦ x ha hab)

/-! ### 1. Extended Musielak modulars, Bochner modular integrals, and Luxemburg norms -/
section ModularAndNorm
variable {X 𝕜 E E₁ E₂ : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- The extended *Musielak modular* `ρ_Φ(f; μ) = ∫⁻ x, ENNReal.ofReal (Φ x ‖f x‖) ∂μ`. -/
def genMusielakModular (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Φ x ‖f x‖) ∂μ

theorem genMusielakModular_def (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) :
    genMusielakModular Φ f μ = ∫⁻ x, ENNReal.ofReal (Φ x ‖f x‖) ∂μ := rfl

@[simp, grind =] theorem genMusielakModular_zero_of_map_zero {Φ : X → ℝ → ℝ} (hΦ0 : ∀ x, Φ x 0 = 0)
    (μ : Measure X) : genMusielakModular Φ (0 : X → E) μ = 0 := by
  simp [genMusielakModular_def, hΦ0]

theorem genMusielakModular_zero {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) (μ : Measure X) :
    genMusielakModular Φ (0 : X → E) μ = 0 :=
  genMusielakModular_zero_of_map_zero (fun x ↦ (hΦ.isNFunction x).map_zero) μ

@[simp] theorem genMusielakModular_zero_measure (Φ : X → ℝ → ℝ) (f : X → E) :
    genMusielakModular Φ f (0 : Measure X) = 0 := by simp [genMusielakModular_def]

@[simp] theorem genMusielakModular_neg (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) :
    genMusielakModular Φ (-f) μ = genMusielakModular Φ f μ := by simp [genMusielakModular_def]

theorem genMusielakModular_congr_norm_ae {Φ : X → ℝ → ℝ} {f : X → E₁} {g : X → E₂} {μ : Measure X}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) : genMusielakModular Φ f μ = genMusielakModular Φ g μ :=
  lintegral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])

theorem genMusielakModular_congr_ae {Φ : X → ℝ → ℝ} {f g : X → E} {μ : Measure X}
    (hfg : f =ᵐ[μ] g) : genMusielakModular Φ f μ = genMusielakModular Φ g μ :=
  genMusielakModular_congr_norm_ae (hfg.mono fun _ hx ↦ by rw [hx])

theorem genMusielakModular_mono_ae {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) {f : X → E₁} {g : X → E₂}
    {μ : Measure X} (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    genMusielakModular Φ f μ ≤ genMusielakModular Φ g μ :=
  lintegral_mono_ae (hfg.mono fun x hx ↦ genOfRealMono hΦ x (norm_nonneg _) hx)

/-- The real-valued Bochner *Musielak modular integral* `J_Φ(f; μ) = ∫ x, Φ x ‖f x‖ ∂μ`. -/
def musielakIntegral (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) : ℝ := ∫ x, Φ x ‖f x‖ ∂μ

theorem musielakIntegral_def (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) :
    musielakIntegral Φ f μ = ∫ x, Φ x ‖f x‖ ∂μ := rfl

theorem musielakIntegral_nonneg {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) (f : X → E)
    (μ : Measure X) : 0 ≤ musielakIntegral Φ f μ :=
  integral_nonneg fun x ↦ (hΦ.isNFunction x).nonneg _

@[simp] theorem musielakIntegral_neg (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) :
    musielakIntegral Φ (-f) μ = musielakIntegral Φ f μ := by simp [musielakIntegral_def]

theorem musielakIntegral_congr_norm_ae {Φ : X → ℝ → ℝ} {f : X → E₁} {g : X → E₂} {μ : Measure X}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) : musielakIntegral Φ f μ = musielakIntegral Φ g μ :=
  integral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])

theorem musielakIntegral_congr_ae {Φ : X → ℝ → ℝ} {f g : X → E} {μ : Measure X}
    (hfg : f =ᵐ[μ] g) : musielakIntegral Φ f μ = musielakIntegral Φ g μ :=
  musielakIntegral_congr_norm_ae (hfg.mono fun _ hx ↦ by rw [hx])

theorem ofReal_musielakIntegral_eq_genMusielakModular {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {f : X → E} {μ : Measure X} (hf : Integrable (fun x ↦ Φ x ‖f x‖) μ) :
    ENNReal.ofReal (musielakIntegral Φ f μ) = genMusielakModular Φ f μ :=
  ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun x ↦ (hΦ.isNFunction x).nonneg _)

/-- The extended *Musielak Luxemburg seminorm*. -/
def eMusielakLuxemburgNorm (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : 0 < r) (_ : ∫⁻ x, ENNReal.ofReal (Φ x (‖f x‖ / (r : ℝ))) ∂μ ≤ 1), (r : ℝ≥0∞)

theorem eMusielakLuxemburgNorm_def (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) :
    eMusielakLuxemburgNorm Φ f μ = ⨅ (r : ℝ≥0) (_ : 0 < r)
      (_ : ∫⁻ x, ENNReal.ofReal (Φ x (‖f x‖ / (r : ℝ))) ∂μ ≤ 1), (r : ℝ≥0∞) := rfl

theorem eMusielakLuxemburgNorm_eq_iInf_smul [NormedSpace ℝ E] (Φ : X → ℝ → ℝ) (f : X → E)
    (μ : Measure X) : eMusielakLuxemburgNorm Φ f μ = ⨅ (r : ℝ≥0) (_ : 0 < r)
      (_ : genMusielakModular Φ (fun x ↦ (r : ℝ)⁻¹ • f x) μ ≤ 1), (r : ℝ≥0∞) := by
  rw [eMusielakLuxemburgNorm_def]; refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
  rw [show (∫⁻ x, ENNReal.ofReal (Φ x (‖f x‖ / (r : ℝ))) ∂μ) =
    genMusielakModular Φ (fun x ↦ (r : ℝ)⁻¹ • f x) μ from lintegral_congr fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 r.coe_nonneg), inv_mul_eq_div]]

/-- The real-valued *Musielak Luxemburg norm* `(eMusielakLuxemburgNorm Φ f μ).toReal`. -/
def musielakLuxemburgNorm (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) : ℝ :=
  (eMusielakLuxemburgNorm Φ f μ).toReal

theorem musielakLuxemburgNorm_def (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) :
    musielakLuxemburgNorm Φ f μ = (eMusielakLuxemburgNorm Φ f μ).toReal := rfl

theorem musielakLuxemburgNorm_nonneg (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) :
    0 ≤ musielakLuxemburgNorm Φ f μ := ENNReal.toReal_nonneg

@[simp, grind =] theorem eMusielakLuxemburgNorm_zero_of_map_zero {Φ : X → ℝ → ℝ}
    (hΦ0 : ∀ x, Φ x 0 = 0) (μ : Measure X) : eMusielakLuxemburgNorm Φ (0 : X → E) μ = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ by
    rw [zero_add, eMusielakLuxemburgNorm_def]
    exact iInf₂_le_of_le r hr (iInf_le _ (by simp [hΦ0]))

theorem eMusielakLuxemburgNorm_zero {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) (μ : Measure X) :
    eMusielakLuxemburgNorm Φ (0 : X → E) μ = 0 :=
  eMusielakLuxemburgNorm_zero_of_map_zero (fun x ↦ (hΦ.isNFunction x).map_zero) μ

@[simp] theorem eMusielakLuxemburgNorm_zero_measure (Φ : X → ℝ → ℝ) (f : X → E) :
    eMusielakLuxemburgNorm Φ f (0 : Measure X) = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ by
    rw [zero_add, eMusielakLuxemburgNorm_def]; exact iInf₂_le_of_le r hr (iInf_le _ (by simp))

@[simp, grind =] theorem eMusielakLuxemburgNorm_neg (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) :
    eMusielakLuxemburgNorm Φ (-f) μ = eMusielakLuxemburgNorm Φ f μ := by
  simp [eMusielakLuxemburgNorm_def]

theorem eMusielakLuxemburgNorm_congr_norm_ae {Φ : X → ℝ → ℝ} {f : X → E₁} {g : X → E₂}
    {μ : Measure X} (hfg : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) :
    eMusielakLuxemburgNorm Φ f μ = eMusielakLuxemburgNorm Φ g μ := by
  simp_rw [eMusielakLuxemburgNorm_def, fun r : ℝ≥0 ↦ show
    ∫⁻ x, ENNReal.ofReal (Φ x (‖f x‖ / (r : ℝ))) ∂μ =
      ∫⁻ x, ENNReal.ofReal (Φ x (‖g x‖ / (r : ℝ))) ∂μ from
    lintegral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])]

theorem eMusielakLuxemburgNorm_congr_ae {Φ : X → ℝ → ℝ} {f g : X → E} {μ : Measure X}
    (hfg : f =ᵐ[μ] g) : eMusielakLuxemburgNorm Φ f μ = eMusielakLuxemburgNorm Φ g μ :=
  eMusielakLuxemburgNorm_congr_norm_ae (hfg.mono fun _ hx ↦ by rw [hx])

theorem eMusielakLuxemburgNorm_mono_ae {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {f : X → E₁} {g : X → E₂} {μ : Measure X} (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    eMusielakLuxemburgNorm Φ f μ ≤ eMusielakLuxemburgNorm Φ g μ :=
  le_iInf₂ fun r hr ↦ le_iInf fun hg ↦ iInf₂_le_of_le r hr <| iInf_le _ <|
    (lintegral_mono_ae (hfg.mono fun x hx ↦ genOfRealMono hΦ x
      (div_nonneg (norm_nonneg _) r.coe_nonneg)
      (div_le_div_of_nonneg_right hx r.coe_nonneg))).trans hg

/-- **Threshold attainment**: `eMusielakLuxemburgNorm Φ f μ ≤ c ↔ ∫⁻ x, Φ x (‖f x‖ / c) ≤ 1`. -/
theorem eMusielakLuxemburgNorm_le_coe_iff {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {f : X → E} {μ : Measure X} (hf : AEStronglyMeasurable f μ) {c : ℝ≥0} (hc : 0 < c) :
    eMusielakLuxemburgNorm Φ f μ ≤ (c : ℝ≥0∞) ↔
      ∫⁻ x, ENNReal.ofReal (Φ x (‖f x‖ / (c : ℝ))) ∂μ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hint ↦ iInf₂_le_of_le c hc (iInf_le _ hint)⟩
  set cSeq : ℕ → ℝ≥0 := fun n ↦ c * (1 + ((n : ℝ≥0) + 1)⁻¹)
  have hc_lt : ∀ n, c < cSeq n := fun n ↦
    lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1 (inv_pos.2 (by positivity)))
  have hseq_le : ∀ n, ∫⁻ x, ENNReal.ofReal (Φ x (‖f x‖ / (cSeq n : ℝ))) ∂μ ≤ 1 := fun n ↦ by
    obtain ⟨d, hd0, hd_int, hdc⟩ := by
      simpa only [eMusielakLuxemburgNorm_def, iInf_lt_iff, exists_prop] using
        hle.trans_lt (ENNReal.coe_lt_coe.2 (hc_lt n))
    exact (lintegral_mono fun x ↦ genOfRealMono hΦ x
      (div_nonneg (norm_nonneg _) (cSeq n).coe_nonneg)
      (div_le_div_of_nonneg_left (norm_nonneg _) (NNReal.coe_pos.2 hd0)
        (NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 hdc.le)))).trans hd_int
  have hmono : ∀ x, Monotone (fun n ↦ ENNReal.ofReal (Φ x (‖f x‖ / (cSeq n : ℝ)))) :=
    fun x m n hmn ↦ genOfRealMono hΦ x (div_nonneg (norm_nonneg _) (cSeq m).coe_nonneg) <|
      div_le_div_of_nonneg_left (norm_nonneg _) (NNReal.coe_pos.2 (hc.trans (hc_lt n))) <|
        NNReal.coe_le_coe.2 <| mul_le_mul_of_nonneg_left (add_le_add_right
          (inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hmn) 1)) 1) zero_le
  have hsup : ∀ x, (⨆ n, ENNReal.ofReal (Φ x (‖f x‖ / (cSeq n : ℝ)))) =
      ENNReal.ofReal (Φ x (‖f x‖ / (c : ℝ))) := fun x ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ (c : ℝ) * (1 + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((c : ℝ) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have htend_c : Tendsto (fun n ↦ (cSeq n : ℝ)) atTop (𝓝 (c : ℝ)) := by simpa [cSeq] using h1
    refine tendsto_nhds_unique (tendsto_atTop_ciSup (hmono x)
      ⟨ENNReal.ofReal (Φ x (‖f x‖ / (c : ℝ))), ?_⟩)
      (((ENNReal.continuous_ofReal.comp (hΦ.isNFunction x).continuous).tendsto _).comp
        (tendsto_const_nhds.div htend_c (NNReal.coe_pos.2 hc).ne'))
    rintro _ ⟨n, rfl⟩; exact genOfRealMono hΦ x (div_nonneg (norm_nonneg _) (cSeq n).coe_nonneg)
      (div_le_div_of_nonneg_left (norm_nonneg _) (NNReal.coe_pos.2 hc)
        (NNReal.coe_le_coe.2 (hc_lt n).le))
  have hae_meas : ∀ n,
      AEMeasurable (fun x ↦ ENNReal.ofReal (Φ x (‖f x‖ / (cSeq n : ℝ)))) μ := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hΦ.aestronglyMeasurable_comp (hf.norm.mul_const (cSeq n : ℝ)⁻¹)).aemeasurable
  have hmct := lintegral_iSup' hae_meas (Eventually.of_forall hmono)
  simp_rw [hsup] at hmct; exact hmct ▸ iSup_le hseq_le

/-- **Unit-ball characterization**:
`eMusielakLuxemburgNorm Φ f μ ≤ 1 ↔ genMusielakModular Φ f μ ≤ 1`. -/
theorem eMusielakLuxemburgNorm_le_one_iff {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {f : X → E} {μ : Measure X} (hf : AEStronglyMeasurable f μ) :
    eMusielakLuxemburgNorm Φ f μ ≤ 1 ↔ genMusielakModular Φ f μ ≤ 1 := by
  simpa [genMusielakModular_def] using eMusielakLuxemburgNorm_le_coe_iff hΦ hf zero_lt_one

/-- **Modular attainment at the Luxemburg norm** when `0 < eMusielakLuxemburgNorm Φ f μ < ∞`. -/
theorem genMusielakModular_div_eMusielakLuxemburgNorm_le_one {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) {f : X → E} {μ : Measure X} (hf : AEStronglyMeasurable f μ)
    (h0 : eMusielakLuxemburgNorm Φ f μ ≠ 0) (htop : eMusielakLuxemburgNorm Φ f μ ≠ ∞) :
    genMusielakModular Φ (fun x ↦ ‖f x‖ / (eMusielakLuxemburgNorm Φ f μ).toReal) μ ≤ 1 := by
  rw [genMusielakModular_def]; refine ((eMusielakLuxemburgNorm_le_coe_iff hΦ hf
    (ENNReal.toNNReal_pos h0 htop)).1 (ENNReal.coe_toNNReal htop).symm.le).trans_eq'
      (lintegral_congr fun x ↦ ?_)
  rw [ENNReal.coe_toNNReal_eq_toReal,
    Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)]

/-- **Nullity characterization**: `eMusielakLuxemburgNorm Φ f μ = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ = 0`. -/
theorem eMusielakLuxemburgNorm_eq_zero_iff {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {f : X → E} {μ : Measure X} (hf : AEStronglyMeasurable f μ) :
    eMusielakLuxemburgNorm Φ f μ = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ = 0 := by
  constructor
  · intro h0
    let a : ℕ → X → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (Φ x (((n : ℝ) + 1) * ‖f x‖))
    have ha_meas : ∀ n, AEMeasurable (a n) μ := fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (hΦ.aestronglyMeasurable_comp (hf.norm.const_mul _)).aemeasurable
    have ha_mono : ∀ x, Monotone (fun n ↦ a n x) := fun x m n hmn ↦ genOfRealMono hΦ x
      (mul_nonneg (by positivity) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1) (norm_nonneg _))
    have ha_int : ∀ n, ∫⁻ x, a n x ∂μ ≤ 1 := fun n ↦ ((eMusielakLuxemburgNorm_le_coe_iff hΦ hf
      (inv_pos.2 (add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one))).1
      (h0 ▸ zero_le)).trans_eq' (lintegral_congr fun x ↦ by simp [a, div_eq_mul_inv, mul_comm])
    have hsup_lt : ∫⁻ x, (⨆ n, a n x) ∂μ < ∞ :=
      (lintegral_iSup' ha_meas (Eventually.of_forall ha_mono)).symm ▸
        (iSup_le ha_int).trans_lt ENNReal.one_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.iSup ha_meas) hsup_lt.ne] with x hx
    by_contra hx0; have hx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    lift ⨆ n, a n x to ℝ≥0 using hx.ne with B hB
    obtain ⟨n, hn⟩ := (((hΦ.isNFunction x).tendsto_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        hx_pos)).eventually_gt_atTop (B : ℝ)).exists
    exact (((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt B.coe_nonneg hn)).2 hn).trans_le
      (by rw [ENNReal.ofReal_coe_nnreal]; exact hB ▸ le_iSup (fun m ↦ a m x) n)).false
  · intro hae; refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
    rw [zero_add, eMusielakLuxemburgNorm_le_coe_iff hΦ hf hr]
    have hae0 : (fun x ↦ ENNReal.ofReal (Φ x (‖f x‖ / (r : ℝ)))) =ᵐ[μ] fun _ ↦ 0 :=
      hae.mono fun x hx ↦ by simp [hx, (hΦ.isNFunction x).map_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero]; exact zero_le_one

/-- On a normed group `F`, `eMusielakLuxemburgNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0`. -/
theorem eMusielakLuxemburgNorm_eq_zero_iff_ae_eq_zero {F : Type*} [NormedAddCommGroup F]
    {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) {f : X → F} {μ : Measure X}
    (hf : AEStronglyMeasurable f μ) : eMusielakLuxemburgNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [eMusielakLuxemburgNorm_eq_zero_iff hΦ hf]; simp [norm_eq_zero, Filter.EventuallyEq]

/-- **Triangle inequality for the extended Musielak Luxemburg seminorm.** -/
theorem eMusielakLuxemburgNorm_add_le {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {f g : X → E} {μ : Measure X} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eMusielakLuxemburgNorm Φ (f + g) μ ≤
      eMusielakLuxemburgNorm Φ f μ + eMusielakLuxemburgNorm Φ g μ := by
  have hzero : ∀ {u v : X → E}, AEStronglyMeasurable u μ → eMusielakLuxemburgNorm Φ u μ = 0 →
      eMusielakLuxemburgNorm Φ (u + v) μ = eMusielakLuxemburgNorm Φ v μ := by
    intro u v hu hu0; refine eMusielakLuxemburgNorm_congr_norm_ae ?_
    filter_upwards [(eMusielakLuxemburgNorm_eq_zero_iff hΦ hu).1 hu0] with x hx
    simp only [Pi.add_apply]; exact le_antisymm ((norm_add_le _ _).trans_eq (by rw [hx, zero_add]))
      (by simpa [hx] using norm_sub_le (u x + v x) (u x))
  rcases eq_or_ne (eMusielakLuxemburgNorm Φ f μ) ∞ with hftop | hffin; · simp [hftop]
  rcases eq_or_ne (eMusielakLuxemburgNorm Φ g μ) ∞ with hgtop | hgfin; · simp [hgtop]
  rcases eq_or_ne (eMusielakLuxemburgNorm Φ f μ) 0 with hf0 | hf0
  · rw [hf0, zero_add, hzero hf hf0]
  rcases eq_or_ne (eMusielakLuxemburgNorm Φ g μ) 0 with hg0 | hg0
  · rw [hg0, add_zero, add_comm f g, hzero hg hg0]
  lift eMusielakLuxemburgNorm Φ f μ to ℝ≥0 using hffin with a ha
  lift eMusielakLuxemburgNorm Φ g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hg0)
  have ha_pos : 0 < (a : ℝ) := ha0; have hb_pos : 0 < (b : ℝ) := hb0
  have hab_pos : 0 < (a : ℝ) + b := add_pos ha_pos hb_pos
  rw [← ENNReal.coe_add, eMusielakLuxemburgNorm_le_coe_iff hΦ (hf.add hg) (add_pos ha0 hb0)]
  have hint_f := (eMusielakLuxemburgNorm_le_coe_iff hΦ hf ha0).1 ha.symm.le
  have hint_g := (eMusielakLuxemburgNorm_le_coe_iff hΦ hg hb0).1 hb.symm.le
  have ht : (a : ℝ) / ((a : ℝ) + b) + (b : ℝ) / ((a : ℝ) + b) = 1 := by
    rw [← add_div, div_self hab_pos.ne']
  have hwa : 0 ≤ (a : ℝ) / ((a : ℝ) + b) := div_nonneg ha_pos.le hab_pos.le
  have hwb : 0 ≤ (b : ℝ) / ((a : ℝ) + b) := div_nonneg hb_pos.le hab_pos.le
  have hpt : ∀ x, ENNReal.ofReal (Φ x (‖(f + g) x‖ / ((a + b : ℝ≥0) : ℝ))) ≤
      ENNReal.ofReal ((a : ℝ) / (a + b)) * ENNReal.ofReal (Φ x (‖f x‖ / (a : ℝ))) +
        ENNReal.ofReal ((b : ℝ) / (a + b)) * ENNReal.ofReal (Φ x (‖g x‖ / (b : ℝ))) := fun x ↦ by
    have hconv := (hΦ.isNFunction x).convexOn.2 (mem_univ (‖f x‖ / a)) (mem_univ (‖g x‖ / b))
      hwa hwb ht; simp only [smul_eq_mul] at hconv
    have hmono : Φ x (‖(f + g) x‖ / ((a + b : ℝ≥0) : ℝ)) ≤
        Φ x (((a : ℝ) / ((a : ℝ) + b)) * (‖f x‖ / a) + ((b : ℝ) / ((a : ℝ) + b)) * (‖g x‖ / b)) :=
      genMono hΦ x (div_nonneg (norm_nonneg _) (a + b).coe_nonneg) (by
        rw [show ((a : ℝ) / (a + b)) * (‖f x‖ / a) = ‖f x‖ / (a + b) by
              field_simp [ha_pos.ne', hab_pos.ne'],
            show ((b : ℝ) / (a + b)) * (‖g x‖ / b) = ‖g x‖ / (a + b) by
              field_simp [hb_pos.ne', hab_pos.ne'], ← add_div, NNReal.coe_add]
        exact div_le_div_of_nonneg_right (norm_add_le (f x) (g x)) hab_pos.le)
    refine (ENNReal.ofReal_le_ofReal (hmono.trans hconv)).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hwa ((hΦ.isNFunction x).nonneg _))
        (mul_nonneg hwb ((hΦ.isNFunction x).nonneg _)),
      ENNReal.ofReal_mul hwa, ENNReal.ofReal_mul hwb]
  have hm_f : AEMeasurable (fun x ↦ ENNReal.ofReal ((a : ℝ) / (a + b)) *
      ENNReal.ofReal (Φ x (‖f x‖ / (a : ℝ)))) μ :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hΦ.aestronglyMeasurable_comp (hf.norm.mul_const (a : ℝ)⁻¹)).aemeasurable).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left' hm_f, lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne,
    lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  exact (add_le_add (mul_le_mul_of_nonneg_left hint_f zero_le)
    (mul_le_mul_of_nonneg_left hint_g zero_le)).trans_eq
    (by rw [mul_one, mul_one, ← ENNReal.ofReal_add hwa hwb, ht, ENNReal.ofReal_one])

/-- **Scalar homogeneity of `eMusielakLuxemburgNorm`** over any normed field `𝕜`. -/
theorem eMusielakLuxemburgNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) (k : 𝕜) (f : X → E) (μ : Measure X) :
    eMusielakLuxemburgNorm Φ (k • f) μ = ‖k‖ₑ * eMusielakLuxemburgNorm Φ f μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [zero_smul, eMusielakLuxemburgNorm_zero hΦ, eNorm_zero, zero_mul]
  · have hscale : ∀ (k' : 𝕜) (_ : k' ≠ 0) (g : X → E),
        eMusielakLuxemburgNorm Φ (k' • g) μ ≤ ‖k'‖ₑ * eMusielakLuxemburgNorm Φ g μ :=
      fun k' hk' g ↦ by
        have hk'0 : 0 < ‖k'‖₊ := nnNorm_pos.2 hk'; have hke0 : ‖k'‖ₑ ≠ 0 := eNorm_ne_zero.2 hk'
        rw [← ENNReal.inv_mul_le_iff hke0 eNorm_ne_top,
          eMusielakLuxemburgNorm_def, eMusielakLuxemburgNorm_def]
        refine le_iInf₂ fun r hr ↦ le_iInf fun hint ↦ ?_
        have hint' :
            ∫⁻ x, ENNReal.ofReal (Φ x (‖(k' • g) x‖ / ((‖k'‖₊ * r : ℝ≥0) : ℝ))) ∂μ ≤ 1 :=
          hint.trans_eq' (lintegral_congr fun x ↦ by
            simp only [Pi.smul_apply, norm_smul, NNReal.coe_mul, coe_nnNorm,
              mul_div_mul_left _ _ (norm_pos_iff.2 hk').ne'])
        exact (mul_le_mul_of_nonneg_left (iInf₂_le_of_le (‖k'‖₊ * r) (mul_pos hk'0 hr)
          (iInf_le _ hint')) zero_le).trans_eq (by
            rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← mul_assoc,
              ENNReal.inv_mul_cancel hke0 eNorm_ne_top, one_mul])
    exact le_antisymm (hscale k hk f) <| (inv_smul_smul₀ hk f ▸ mul_le_mul_of_nonneg_left
      (hscale k⁻¹ (inv_ne_zero hk) (k • f)) zero_le).trans_eq
      (by rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hk, eNorm_one, one_mul])

/-- Unconditional upper bound `eMusielakLuxemburgNorm Φ f μ ≤ genMusielakModular Φ f μ + 1`. -/
theorem eMusielakLuxemburgNorm_le_genMusielakModular_add_one {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) (f : X → E) (μ : Measure X) :
    eMusielakLuxemburgNorm Φ f μ ≤ genMusielakModular Φ f μ + 1 := by
  rcases eq_or_ne (genMusielakModular Φ f μ) ∞ with htop | hfin; · simp [htop]
  lift genMusielakModular Φ f μ to ℝ≥0 using hfin with M hM
  let c : ℝ≥0 := M + 1; have hc1 : 1 ≤ c := le_add_of_nonneg_left zero_le
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hpt : ∀ x, ENNReal.ofReal (Φ x (‖f x‖ / (c : ℝ))) ≤
      ((c : ℝ≥0∞)⁻¹) * ENNReal.ofReal (Φ x ‖f x‖) := fun x ↦ by
    rcases eq_or_lt_of_le (norm_nonneg (f x)) with hx0 | hx_pos
    · simp [← hx0, (hΦ.isNFunction x).map_zero]
    · have hle := (hΦ.isNFunction x).le_div_mul_of_le (div_nonneg hx_pos.le
        (NNReal.coe_pos.2 hc0).le) (div_le_self hx_pos.le (by exact_mod_cast hc1)) hx_pos
      rw [div_right_comm, div_self hx_pos.ne'] at hle
      rw [← ENNReal.coe_inv hc0.ne', ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv,
        ← ENNReal.ofReal_mul (inv_nonneg.2 c.coe_nonneg)]
      exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hle)
  refine (iInf₂_le_of_le c hc0 (iInf_le _ <| (lintegral_mono hpt).trans ?_)).trans_eq (by simp [c])
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hc0.ne')),
    ← genMusielakModular_def, ← hM, ← ENNReal.coe_inv hc0.ne', ← ENNReal.coe_mul,
    ENNReal.coe_le_one_iff]
  exact (inv_mul_le_iff₀ hc0).2 (le_add_of_nonneg_right zero_le_one |>.trans_eq (mul_one c).symm)

/-- Finite modular implies finite Musielak Luxemburg seminorm. -/
theorem eMusielakLuxemburgNorm_lt_top_of_genMusielakModular_lt_top {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) {f : X → E} {μ : Measure X} (hmod : genMusielakModular Φ f μ < ∞) :
    eMusielakLuxemburgNorm Φ f μ < ∞ :=
  (eMusielakLuxemburgNorm_le_genMusielakModular_add_one hΦ f μ).trans_lt
    (ENNReal.add_lt_top.2 ⟨hmod, ENNReal.one_lt_top⟩)

theorem musielakLuxemburgNorm_add_le {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {f g : X → E} {μ : Measure X} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hft : eMusielakLuxemburgNorm Φ f μ < ∞) (hgt : eMusielakLuxemburgNorm Φ g μ < ∞) :
    musielakLuxemburgNorm Φ (f + g) μ ≤
      musielakLuxemburgNorm Φ f μ + musielakLuxemburgNorm Φ g μ := by
  simp only [musielakLuxemburgNorm_def]; rw [← ENNReal.toReal_add hft.ne hgt.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hft.ne, hgt.ne⟩)
    (eMusielakLuxemburgNorm_add_le hΦ hf hg)

theorem musielakLuxemburgNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) (k : 𝕜) (f : X → E) (μ : Measure X) :
    musielakLuxemburgNorm Φ (k • f) μ = ‖k‖ * musielakLuxemburgNorm Φ f μ := by
  simp only [musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_const_smul hΦ,
    ENNReal.toReal_mul, toReal_eNorm]

theorem musielakLuxemburgNorm_eq_zero_iff_ae_eq_zero {F : Type*} [NormedAddCommGroup F]
    {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) {f : X → F} {μ : Measure X}
    (hf : AEStronglyMeasurable f μ) (hft : eMusielakLuxemburgNorm Φ f μ < ∞) :
    musielakLuxemburgNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [musielakLuxemburgNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hft.ne,
    eMusielakLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ hf]
end ModularAndNorm

/-! ### 2. `MemGenMusielakOrlicz`, quotient Banach space `MusielakOrliczSpace`, and completeness -/
section MemGenMusielakOrlicz
variable {X 𝕜 E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E] {Φ : X → ℝ → ℝ}

/-- Membership in `L^Φ(μ; E)`: `AEStronglyMeasurable f μ ∧ eMusielakLuxemburgNorm Φ f μ < ∞`. -/
def MemGenMusielakOrlicz (Φ : X → ℝ → ℝ) (f : X → E) (μ : Measure X) : Prop :=
  AEStronglyMeasurable f μ ∧ eMusielakLuxemburgNorm Φ f μ < ∞

@[simp, grind =] theorem memGenMusielakOrlicz_iff {f : X → E} {μ : Measure X} :
    MemGenMusielakOrlicz Φ f μ ↔
      AEStronglyMeasurable f μ ∧ eMusielakLuxemburgNorm Φ f μ < ∞ :=
  Iff.rfl

theorem MemGenMusielakOrlicz.aestronglyMeasurable {f : X → E} {μ : Measure X}
    (hf : MemGenMusielakOrlicz Φ f μ) : AEStronglyMeasurable f μ := hf.1

theorem MemGenMusielakOrlicz.eMusielakLuxemburgNorm_lt_top {f : X → E} {μ : Measure X}
    (hf : MemGenMusielakOrlicz Φ f μ) : eMusielakLuxemburgNorm Φ f μ < ∞ := hf.2

theorem MemGenMusielakOrlicz.congr_ae {f g : X → E} {μ : Measure X}
    (hf : MemGenMusielakOrlicz Φ f μ) (hfg : f =ᵐ[μ] g) : MemGenMusielakOrlicz Φ g μ :=
  ⟨hf.1.congr hfg, (eMusielakLuxemburgNorm_congr_ae hfg.symm).trans_lt hf.2⟩

theorem MemGenMusielakOrlicz.zero (hΦ : IsGenNFunction Φ) (μ : Measure X) :
    MemGenMusielakOrlicz Φ (0 : X → E) μ :=
  ⟨aestronglyMeasurable_zero, by simp [eMusielakLuxemburgNorm_zero hΦ]⟩

theorem MemGenMusielakOrlicz.add (hΦ : IsGenNFunction Φ) {f g : X → E} {μ : Measure X}
    (hf : MemGenMusielakOrlicz Φ f μ) (hg : MemGenMusielakOrlicz Φ g μ) :
    MemGenMusielakOrlicz Φ (f + g) μ :=
  ⟨hf.1.add hg.1,
    (eMusielakLuxemburgNorm_add_le hΦ hf.1 hg.1).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

theorem MemGenMusielakOrlicz.neg {f : X → E} {μ : Measure X} (hf : MemGenMusielakOrlicz Φ f μ) :
    MemGenMusielakOrlicz Φ (-f) μ := ⟨hf.1.neg, by simpa using hf.2⟩

theorem MemGenMusielakOrlicz.sub (hΦ : IsGenNFunction Φ) {f g : X → E} {μ : Measure X}
    (hf : MemGenMusielakOrlicz Φ f μ) (hg : MemGenMusielakOrlicz Φ g μ) :
    MemGenMusielakOrlicz Φ (f - g) μ := by simpa [sub_eq_add_neg] using hf.add hΦ hg.neg

theorem MemGenMusielakOrlicz.const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (hΦ : IsGenNFunction Φ)
    {f : X → E} {μ : Measure X} (k : 𝕜) (hf : MemGenMusielakOrlicz Φ f μ) :
    MemGenMusielakOrlicz Φ (k • f) μ :=
  ⟨hf.1.const_smul k,
    (eMusielakLuxemburgNorm_const_smul hΦ k f μ).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

theorem MemGenMusielakOrlicz.of_genMusielakModular_lt_top (hΦ : IsGenNFunction Φ) {f : X → E}
    {μ : Measure X} (hf : AEStronglyMeasurable f μ) (hmod : genMusielakModular Φ f μ < ∞) :
    MemGenMusielakOrlicz Φ f μ :=
  ⟨hf, eMusielakLuxemburgNorm_lt_top_of_genMusielakModular_lt_top hΦ hmod⟩

/-- Integrability of `x ↦ Φ x ‖f x‖` implies `MemGenMusielakOrlicz Φ f μ`. -/
theorem MemGenMusielakOrlicz.of_integrable (hΦ : IsGenNFunction Φ) {f : X → E} {μ : Measure X}
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x ↦ Φ x ‖f x‖) μ) :
    MemGenMusielakOrlicz Φ f μ := by
  refine MemGenMusielakOrlicz.of_genMusielakModular_lt_top hΦ hf ?_
  rw [genMusielakModular_def,
    show (∫⁻ x, ENNReal.ofReal (Φ x ‖f x‖) ∂μ) = ∫⁻ x, ‖Φ x ‖f x‖‖ₑ ∂μ from
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ((hΦ.isNFunction x).nonneg _)]]
  exact hint.hasFiniteIntegral

/-- Bounded measurable functions supported on a finite-measure set `s` belong to
`MemGenMusielakOrlicz Φ · μ` whenever `x ↦ Φ x M` is uniformly bounded above on `s`. -/
theorem MemGenMusielakOrlicz.of_bdd_support {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {g : X → E} {μ : Measure X} (hg : AEStronglyMeasurable g μ) {s : Set X}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {M C : ℝ} (hbd : ∀ x ∈ s, ‖g x‖ ≤ M)
    (hsupp : ∀ x, x ∉ s → g x = 0) (hΦC : ∀ x ∈ s, Φ x M ≤ C) : MemGenMusielakOrlicz Φ g μ := by
  refine MemGenMusielakOrlicz.of_genMusielakModular_lt_top hΦ hg ?_; rw [genMusielakModular_def]
  calc ∫⁻ x, ENNReal.ofReal (Φ x ‖g x‖) ∂μ
      ≤ ∫⁻ x, s.indicator (fun _ ↦ ENNReal.ofReal C) x ∂μ := lintegral_mono fun x ↦ by
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal
            ((genMono hΦ x (norm_nonneg _) (hbd x hx)).trans (hΦC x hx))
        · simp [hx, hsupp x hx, (hΦ.isNFunction x).map_zero]
    _ < ∞ := by rw [lintegral_indicator hs, setLIntegral_const]
                exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμs.lt_top
end MemGenMusielakOrlicz
/-- Complement of a generalized $N$-function is again a generalized $N$-function. -/
instance fact_isGenNFunction_genComplement {X : Type*} [MeasurableSpace X]
    (Φ : X → ℝ → ℝ) [hΦ : Fact (IsGenNFunction Φ)] :
    Fact (IsGenNFunction (genComplement Φ)) := ⟨hΦ.out.genComplement⟩

/-- Quotient **Musielak--Orlicz space** of a.e. equivalence classes with finite Luxemburg norm. -/
def MusielakOrliczSpace {X : Type*} (E : Type*) [MeasurableSpace X] [NormedAddCommGroup E]
    (Φ : X → ℝ → ℝ) [hΦ : Fact (IsGenNFunction Φ)] (μ : Measure X := by volume_tac) :
    AddSubgroup (X →ₘ[μ] E) where
  carrier := {f | eMusielakLuxemburgNorm Φ f μ < ∞}
  zero_mem' := by rw [Set.mem_ofPred_eq, eMusielakLuxemburgNorm_congr_ae AEEqFun.coeFn_zero,
    eMusielakLuxemburgNorm_zero hΦ.out]; exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eMusielakLuxemburgNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eMusielakLuxemburgNorm_add_le hΦ.out f.aestronglyMeasurable
      g.aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  neg_mem' {f} hf := by rwa [Set.mem_ofPred_eq,
    eMusielakLuxemburgNorm_congr_ae (AEEqFun.coeFn_neg f), eMusielakLuxemburgNorm_neg]

section QuotientMusielakOrliczSpace
variable {X 𝕜 E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X}
/-- Construct an element of `MusielakOrliczSpace E Φ μ` from a `MemGenMusielakOrlicz` function. -/
def MemGenMusielakOrlicz.toMusielakOrliczSpace (f : X → E) (hf : MemGenMusielakOrlicz Φ f μ) :
    MusielakOrliczSpace E Φ μ := ⟨AEEqFun.mk f hf.aestronglyMeasurable, by
  change eMusielakLuxemburgNorm Φ (AEEqFun.mk f hf.aestronglyMeasurable) μ < ∞
  rw [eMusielakLuxemburgNorm_congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable)]
  exact hf.eMusielakLuxemburgNorm_lt_top⟩

namespace MusielakOrliczSpace
/-- Coercion of an element of `MusielakOrliczSpace E Φ μ` to its `AEEqFun` representative. -/
instance instCoeFun : CoeFun (MusielakOrliczSpace E Φ μ) (fun _ ↦ X → E) :=
  ⟨fun f ↦ ((f : X →ₘ[μ] E) : X → E)⟩

@[ext high] theorem ext {f g : MusielakOrliczSpace E Φ μ} (h : (f : X → E) =ᵐ[μ] g) : f = g := by
  ext; exact h

@[simp, grind =] theorem mem_iff {f : X →ₘ[μ] E} :
    f ∈ MusielakOrliczSpace E Φ μ ↔ eMusielakLuxemburgNorm Φ f μ < ∞ := Iff.rfl

theorem eMusielakLuxemburgNorm_lt_top (f : MusielakOrliczSpace E Φ μ) :
    eMusielakLuxemburgNorm Φ f μ < ∞ := f.prop

theorem eMusielakLuxemburgNorm_ne_top (f : MusielakOrliczSpace E Φ μ) :
    eMusielakLuxemburgNorm Φ f μ ≠ ∞ := f.prop.ne

@[fun_prop] protected theorem stronglyMeasurable (f : MusielakOrliczSpace E Φ μ) :
    StronglyMeasurable f := f.val.stronglyMeasurable

@[fun_prop] protected theorem aestronglyMeasurable (f : MusielakOrliczSpace E Φ μ) :
    AEStronglyMeasurable f μ := f.val.aestronglyMeasurable

protected theorem memGenMusielakOrlicz (f : MusielakOrliczSpace E Φ μ) :
    MemGenMusielakOrlicz Φ f μ :=
  memGenMusielakOrlicz_iff.2 ⟨MusielakOrliczSpace.aestronglyMeasurable f, f.prop⟩

theorem coeFn_zero : ⇑(0 : MusielakOrliczSpace E Φ μ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero

theorem coeFn_neg (f : MusielakOrliczSpace E Φ μ) : ⇑(-f) =ᵐ[μ] -f := AEEqFun.coeFn_neg _

theorem coeFn_add (f g : MusielakOrliczSpace E Φ μ) : ⇑(f + g) =ᵐ[μ] f + g := AEEqFun.coeFn_add _ _

theorem coeFn_sub (f g : MusielakOrliczSpace E Φ μ) : ⇑(f - g) =ᵐ[μ] f - g := AEEqFun.coeFn_sub _ _

theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → MusielakOrliczSpace E Φ μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  simpa using AEEqFun.coeFn_finsetSum s (fun i ↦ (f i : X →ₘ[μ] E))

theorem coeFn_toMusielakOrliczSpace {f : X → E} (hf : MemGenMusielakOrlicz Φ f μ) :
    ⇑(hf.toMusielakOrliczSpace f) =ᵐ[μ] f := AEEqFun.coeFn_mk f hf.aestronglyMeasurable

theorem toMusielakOrliczSpace_congr {f g : X → E} (hf : MemGenMusielakOrlicz Φ f μ)
    (hg : MemGenMusielakOrlicz Φ g μ) (hfg : f =ᵐ[μ] g) :
    hf.toMusielakOrliczSpace f = hg.toMusielakOrliczSpace g :=
  ext <| (coeFn_toMusielakOrliczSpace hf).trans (hfg.trans (coeFn_toMusielakOrliczSpace hg).symm)

@[simp] theorem toMusielakOrliczSpace_eq_iff {f g : X → E} (hf : MemGenMusielakOrlicz Φ f μ)
    (hg : MemGenMusielakOrlicz Φ g μ) :
    hf.toMusielakOrliczSpace f = hg.toMusielakOrliczSpace g ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ (coeFn_toMusielakOrliczSpace hf).symm.trans
      ((MusielakOrliczSpace.ext_iff.1 h).trans (coeFn_toMusielakOrliczSpace hg)),
    toMusielakOrliczSpace_congr hf hg⟩

@[simp] theorem toMusielakOrliczSpace_coeFn (f : MusielakOrliczSpace E Φ μ) :
    (MusielakOrliczSpace.memGenMusielakOrlicz f).toMusielakOrliczSpace f = f :=
  ext (coeFn_toMusielakOrliczSpace _)

instance instNorm : Norm (MusielakOrliczSpace E Φ μ) where norm f := musielakLuxemburgNorm Φ f μ

instance instNNNorm : NNNorm (MusielakOrliczSpace E Φ μ) where
  nnNorm f := ⟨‖f‖, musielakLuxemburgNorm_nonneg Φ f μ⟩

instance instDist : Dist (MusielakOrliczSpace E Φ μ) where dist f g := ‖-f + g‖

instance instEDist : EDist (MusielakOrliczSpace E Φ μ) where
  edist f g := eMusielakLuxemburgNorm Φ (-⇑f + ⇑g) μ

theorem norm_def (f : MusielakOrliczSpace E Φ μ) : ‖f‖ = musielakLuxemburgNorm Φ f μ := rfl

@[simp] theorem norm_toMusielakOrliczSpace {f : X → E} (hf : MemGenMusielakOrlicz Φ f μ) :
    ‖hf.toMusielakOrliczSpace f‖ = musielakLuxemburgNorm Φ f μ := by
  rw [norm_def, musielakLuxemburgNorm_def, musielakLuxemburgNorm_def,
    eMusielakLuxemburgNorm_congr_ae (coeFn_toMusielakOrliczSpace hf)]

theorem eq_zero_iff_ae_eq_zero {f : MusielakOrliczSpace E Φ μ} : f = 0 ↔ (f : X → E) =ᵐ[μ] 0 :=
  MusielakOrliczSpace.ext_iff.trans (EventuallyEq.congr_right coeFn_zero)

protected theorem edist_dist (f g : MusielakOrliczSpace E Φ μ) :
    edist f g = .ofReal (dist f g) := by
  change eMusielakLuxemburgNorm Φ (-⇑f + ⇑g) μ = .ofReal (musielakLuxemburgNorm Φ ⇑(-f + g) μ)
  rw [musielakLuxemburgNorm_def, ENNReal.ofReal_toReal (eMusielakLuxemburgNorm_ne_top (-f + g))]
  exact eMusielakLuxemburgNorm_congr_ae ((coeFn_add (-f) g).trans ((coeFn_neg f).add .rfl)).symm

/-- `MusielakOrliczSpace E Φ μ` is a normed abelian group under the Luxemburg norm. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MusielakOrliczSpace E Φ μ) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : MusielakOrliczSpace E Φ μ → ℝ)
        map_zero' := by rw [norm_def, musielakLuxemburgNorm_def,
          eMusielakLuxemburgNorm_congr_ae coeFn_zero, eMusielakLuxemburgNorm_zero hΦ.out,
          ENNReal.toReal_zero]
        neg' := fun f ↦ by rw [norm_def, norm_def, musielakLuxemburgNorm_def,
          musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_congr_ae (coeFn_neg f),
          eMusielakLuxemburgNorm_neg]
        add_le' := fun f g ↦ by
          rw [norm_def, norm_def, norm_def, musielakLuxemburgNorm_def,
            eMusielakLuxemburgNorm_congr_ae (coeFn_add f g), ← musielakLuxemburgNorm_def]
          exact musielakLuxemburgNorm_add_le hΦ.out (MusielakOrliczSpace.aestronglyMeasurable f)
            (MusielakOrliczSpace.aestronglyMeasurable g) f.prop g.prop
        eq_zero_of_map_eq_zero' := fun f hf ↦ eq_zero_iff_ae_eq_zero.2
          ((musielakLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.out
            (MusielakOrliczSpace.aestronglyMeasurable f) f.prop).1 hf) }
    with edist := edist, edist_dist := MusielakOrliczSpace.edist_dist }

theorem enorm_def (f : MusielakOrliczSpace E Φ μ) : ‖f‖ₑ = eMusielakLuxemburgNorm Φ f μ := by
  rw [← ofReal_norm, norm_def, musielakLuxemburgNorm_def, ENNReal.ofReal_toReal f.prop.ne]

/-- Pointwise a.e. norm domination implies Luxemburg norm domination in `MusielakOrliczSpace`. -/
theorem norm_le_norm_of_ae_le {f : MusielakOrliczSpace E Φ μ} {g : MusielakOrliczSpace F Φ μ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : ‖f‖ ≤ ‖g‖ :=
  ENNReal.toReal_mono g.prop.ne (eMusielakLuxemburgNorm_mono_ae hΦ.out h)

/-- `MusielakOrliczSpace E Φ μ` as a `𝕜`-submodule of `X →ₘ[μ] E`. -/
def musielakSubmoduleAEEqFun (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (X →ₘ[μ] E) :=
  { MusielakOrliczSpace E Φ μ with
    smul_mem' := fun k f hf ↦ by
      change eMusielakLuxemburgNorm Φ ⇑(k • f) μ < ∞
      rw [eMusielakLuxemburgNorm_congr_ae (AEEqFun.coeFn_smul k f),
        eMusielakLuxemburgNorm_const_smul hΦ.out]; exact ENNReal.mul_lt_top eNorm_lt_top hf }

instance instModule [NormedField 𝕜] [NormedSpace 𝕜 E] : Module 𝕜 (MusielakOrliczSpace E Φ μ) :=
  fast_instance% (musielakSubmoduleAEEqFun (E := E) (Φ := Φ) (μ := μ) 𝕜).module

theorem coeFn_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (k : 𝕜) (f : MusielakOrliczSpace E Φ μ) :
    ⇑(k • f) =ᵐ[μ] k • ⇑f := AEEqFun.coeFn_smul k (f : X →ₘ[μ] E)

/-- `MusielakOrliczSpace E Φ μ` is a normed `𝕜`-vector space for any normed field `𝕜`. -/
instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (MusielakOrliczSpace E Φ μ) where
  norm_smul_le k f := by
    rw [norm_def, norm_def, musielakLuxemburgNorm_def,
      eMusielakLuxemburgNorm_congr_ae (coeFn_smul k f), ← musielakLuxemburgNorm_def]
    exact (musielakLuxemburgNorm_const_smul hΦ.out k (⇑f) μ).le

/-- Norm bound by `musielakIntegral Φ u μ + 1` whenever `x ↦ Φ x ‖u x‖` is integrable. -/
theorem norm_le_musielakIntegral_add_one (u : MusielakOrliczSpace E Φ μ)
    (hu : Integrable (fun x ↦ Φ x ‖u x‖) μ) : ‖u‖ ≤ musielakIntegral Φ u μ + 1 := by
  have h1 := eMusielakLuxemburgNorm_le_genMusielakModular_add_one hΦ.out (⇑u) μ
  rw [← ofReal_musielakIntegral_eq_genMusielakModular hΦ.out hu, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (musielakIntegral_nonneg hΦ.out (⇑u) μ) zero_le_one] at h1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (by linarith [musielakIntegral_nonneg hΦ.out (⇑u) μ]))

/-- Constant indicator `c • 1_s` as an element of `MusielakOrliczSpace E Φ μ` when `μ s ≠ ∞`
and `x ↦ Φ x ‖c‖` is bounded above on `s`. -/
def indicatorConstOfBdd {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E)
    (hbd : ∃ C : ℝ, ∀ x ∈ s, Φ x ‖c‖ ≤ C) : MusielakOrliczSpace E Φ μ :=
  MemGenMusielakOrlicz.toMusielakOrliczSpace (s.indicator fun _ ↦ c)
    (let ⟨_, hC⟩ := hbd
     MemGenMusielakOrlicz.of_bdd_support hΦ.out (aestronglyMeasurable_const.indicator hs) hs hμs
       (fun _ hx ↦ by rw [indicator_of_mem hx]) (fun _ hx ↦ indicator_of_notMem hx _) hC)

theorem coeFn_indicatorConstOfBdd {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E)
    (hbd : ∃ C : ℝ, ∀ x ∈ s, Φ x ‖c‖ ≤ C) :
    ⇑(indicatorConstOfBdd (Φ := Φ) hs hμs c hbd) =ᵐ[μ] s.indicator (fun _ ↦ c) :=
  coeFn_toMusielakOrliczSpace _

/-- If `x ↦ Φ x M` is uniformly bounded across `s i` for every `M > 0`, then the Luxemburg norm
of `indicatorConstOfBdd` tends to `0` as `μ (s i) → 0`. -/
theorem tendsto_norm_indicatorConstOfBdd_of_tendsto_measure {ι : Type*} {l : Filter ι}
    {s : ι → Set X} (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hlim : Tendsto (fun i ↦ μ (s i)) l (𝓝 0)) (c : E)
    (hbd : ∀ M : ℝ, 0 < M → ∃ C : ℝ, ∀ i, ∀ x ∈ s i, Φ x M ≤ C)
    (hc : ∀ i, ∃ C : ℝ, ∀ x ∈ s i, Φ x ‖c‖ ≤ C) :
    Tendsto (fun i ↦ ‖indicatorConstOfBdd (Φ := Φ) (hs i) (hμs i) c (hc i)‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let r : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩; have hr : 0 < r := half_pos hε
  rcases eq_or_ne c 0 with rfl | hcnz
  · filter_upwards with i
    have hz : indicatorConstOfBdd (Φ := Φ) (hs i) (hμs i) (0 : E) (hc i) = 0 :=
      eq_zero_iff_ae_eq_zero.2 <| (coeFn_indicatorConstOfBdd (Φ := Φ) (hs i) (hμs i) 0
        (hc i)).mono fun x hx ↦ by simp [hx]
    simpa [hz, Real.dist_eq] using hε
  obtain ⟨C, hC⟩ := hbd (‖c‖ / (r : ℝ)) (div_pos (norm_pos_iff.2 hcnz) (NNReal.coe_pos.2 hr))
  let C_pos : ℝ := max C 1; have hC_pos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  filter_upwards [hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 (inv_pos.2 hC_pos)))]
    with i hi
  have hint : ∫⁻ x, ENNReal.ofReal (Φ x (‖(s i).indicator (fun _ ↦ c) x‖ / (r : ℝ))) ∂μ ≤ 1 :=
    calc ∫⁻ x, ENNReal.ofReal (Φ x (‖(s i).indicator (fun _ ↦ c) x‖ / (r : ℝ))) ∂μ
        ≤ ∫⁻ x, (s i).indicator (fun _ ↦ ENNReal.ofReal C_pos) x ∂μ := lintegral_mono fun x ↦ by
          by_cases hx : x ∈ s i
          · rw [indicator_of_mem hx, indicator_of_mem hx]
            exact ENNReal.ofReal_le_ofReal ((hC i x hx).trans (le_max_left C 1))
          · simp [hx, (hΦ.out.isNFunction x).map_zero]
      _ = ENNReal.ofReal C_pos * μ (s i) := by rw [lintegral_indicator (hs i), setLIntegral_const]
      _ ≤ ENNReal.ofReal C_pos * ENNReal.ofReal C_pos⁻¹ := mul_le_mul_of_nonneg_left hi.le zero_le
      _ = 1 := by
          rw [← ENNReal.ofReal_mul hC_pos.le, mul_inv_cancel₀ hC_pos.ne', ENNReal.ofReal_one]
  have hnorm_le : ‖indicatorConstOfBdd (Φ := Φ) (hs i) (hμs i) c (hc i)‖ ≤ (r : ℝ) := by
    rw [indicatorConstOfBdd, norm_toMusielakOrliczSpace, musielakLuxemburgNorm_def]
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top ((eMusielakLuxemburgNorm_le_coe_iff hΦ.out
      (aestronglyMeasurable_const.indicator (hs i)) hr).2 hint)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hnorm_le.trans_lt (half_lt_self hε)

end MusielakOrliczSpace
end QuotientMusielakOrliczSpace

section Completeness
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E]
  {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X}

private lemma genNFunction_sum_div_le (x : X) {N : ℕ} {a r : ℕ → ℝ} {R : ℝ}
    (hr : ∀ k, 0 < r k) (hR : 0 < R) (hsum : ∑ k ∈ Finset.range N, r k ≤ R) :
    Φ x ((∑ k ∈ Finset.range N, a k) / R) ≤ ∑ k ∈ Finset.range N, (r k / R) * Φ x (a k / r k) := by
  let w : Option (Fin N) → ℝ := fun
    | none => 1 - (∑ k ∈ Finset.range N, r k) / R | some i => r i / R
  let p : Option (Fin N) → ℝ := fun | none => 0 | some i => a i / r i
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), 0 ≤ w o := by
    rintro (_ | i) _; · exact sub_nonneg.2 ((div_le_one hR).2 hsum)
    · exact div_nonneg (hr i).le hR.le
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin N))), w o = 1 := by
    rw [Fintype.sum_option, ← Finset.sum_div, Fin.sum_univ_eq_sum_range]; exact sub_add_cancel 1 _
  have hc := (hΦ.out.isNFunction x).convexOn.map_sum_le (p := p) hw_nn hw_sum
    (fun _ _ ↦ Set.mem_univ _)
  simp only [Fintype.sum_option, smul_eq_mul, w, p, mul_zero, zero_add,
    (hΦ.out.isNFunction x).map_zero] at hc
  have harg : (∑ i : Fin N, r i / R * (a i / r i)) = (∑ k ∈ Finset.range N, a k) / R := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ r k / R * (a k / r k)), Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [(hr k).ne', hR.ne']
  rwa [harg, Fin.sum_univ_eq_sum_range (fun k ↦ r k / R * Φ x (a k / r k)) N] at hc

/-- **Riesz--Fischer completeness of Musielak--Orlicz spaces** (unconditional, without scaling or
`Δ₂` assumptions). -/
instance MusielakOrliczSpace.instCompleteSpace : CompleteSpace (MusielakOrliczSpace E Φ μ) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ by positivity) fun x hx ↦ ?_
  let u : ℕ → MusielakOrliczSpace E Φ μ := fun n ↦ x (n + 1) - x n
  let r : ℕ → ℝ≥0 := fun n ↦ (1 / 2 : ℝ≥0) ^ n
  have hu_le : ∀ n, ∫⁻ a, ENNReal.ofReal (Φ a (‖u n a‖ / (r n : ℝ))) ∂μ ≤ 1 := fun n ↦ by
    refine (eMusielakLuxemburgNorm_le_coe_iff hΦ.out
      (MusielakOrliczSpace.aestronglyMeasurable (u n)) (by positivity)).1 ?_
    have h := hx n (n + 1) n (Nat.le_succ n) le_rfl; rw [dist_eq_norm] at h
    rw [← MusielakOrliczSpace.enorm_def (u n), eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.1 (by simpa [u, r] using h.le)
  have hsum_r : ∀ m N, ∑ k ∈ Finset.range N, (r (m + k) : ℝ) ≤ 2 * (r m : ℝ) := fun m N ↦ by
    have hgeom : ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity,
        show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
    calc ∑ k ∈ Finset.range N, (r (m + k) : ℝ)
        = (r m : ℝ) * ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [r, pow_add, mul_comm]
      _ ≤ 2 * (r m : ℝ) := by nlinarith [(r m).coe_nonneg]
  have hpart : ∀ m N, ∫⁻ a, ENNReal.ofReal
      (Φ a ((∑ k ∈ Finset.range N, ‖u (m + k) a‖) / (2 * r m : ℝ))) ∂μ ≤ 1 := fun m N ↦ by
    let fterm : ℕ → X → ℝ≥0∞ := fun k a ↦ ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal (Φ a (‖u (m + k) a‖ / (r (m + k) : ℝ)))
    calc ∫⁻ a, ENNReal.ofReal (Φ a ((∑ k ∈ Finset.range N, ‖u (m + k) a‖) / (2 * r m : ℝ))) ∂μ
        ≤ ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ a, ENNReal.ofReal (Φ a (‖u (m + k) a‖ / (r (m + k) : ℝ))) ∂μ := by
          refine (lintegral_mono
            (g := fun a ↦ ∑ k ∈ Finset.range N, fterm k a) fun a ↦ ?_).trans_eq ?_
          · have hc := genNFunction_sum_div_le (Φ := Φ) a (N := N) (a := fun k ↦ ‖u (m + k) a‖)
              (r := fun k ↦ (r (m + k) : ℝ)) (R := 2 * (r m : ℝ))
              (fun k ↦ by positivity) (by positivity) (hsum_r m N)
            refine (ENNReal.ofReal_le_ofReal hc).trans_eq ?_
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              mul_nonneg (by positivity) ((hΦ.out.isNFunction a).nonneg _)]
            exact Finset.sum_congr rfl fun k _ ↦ by
              dsimp [fterm]; rw [ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
          · rw [lintegral_finsetSum (f := fterm) _ fun k _ ↦ (ENNReal.measurable_ofReal.comp
              (hΦ.out.measurable_comp (((MusielakOrliczSpace.stronglyMeasurable
                (u (m + k))).norm.measurable).div_const _))).const_mul _]
            exact Finset.sum_congr rfl fun k _ ↦ lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) * 1 := by
          gcongr with k _; exact hu_le (m + k)
      _ ≤ 1 := by
          simp only [mul_one, show ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) =
            ((∑ k ∈ Finset.range N, r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
            ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one,
            NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, ← Finset.sum_div]
          exact (div_le_one (by positivity)).2 (by simpa using hsum_r m N)
  have hmeas_part : ∀ m N, Measurable fun a ↦
      ENNReal.ofReal (Φ a ((∑ k ∈ Finset.range N, ‖u (m + k) a‖) / (2 * r m : ℝ))) :=
    fun m N ↦ ENNReal.measurable_ofReal.comp <| hΦ.out.measurable_comp <|
      (Finset.measurable_sum _ fun k _ ↦
        (MusielakOrliczSpace.stronglyMeasurable (u (m + k))).norm.measurable).div_const _
  have hsup_le : ∀ m, ∫⁻ a, (⨆ N, ENNReal.ofReal
      (Φ a ((∑ k ∈ Finset.range N, ‖u (m + k) a‖) / (2 * r m : ℝ)))) ∂μ ≤ 1 := fun m ↦
    (lintegral_iSup (hmeas_part m) (fun N₁ N₂ hN a ↦ genOfRealMono hΦ.out a
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
      (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
        fun _ _ _ ↦ norm_nonneg _) (by positivity)))).symm ▸ iSup_le (hpart m)
  have hae_summable_norm : ∀ᵐ a ∂μ, Summable (fun k ↦ ‖u k a‖) := by
    filter_upwards [ae_lt_top (Measurable.iSup (hmeas_part 0))
      ((hsup_le 0).trans_lt ENNReal.one_lt_top).ne] with a ha
    lift (⨆ N, ENNReal.ofReal (Φ a ((∑ k ∈ Finset.range N, ‖u (0 + k) a‖) / (2 * r 0 : ℝ))))
      to ℝ≥0 using ha.ne with B hB
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (Filter.tendsto_atTop.1 (hΦ.out.isNFunction a).tendsto_atTop ((B : ℝ) + 1))
    refine summable_of_sum_range_le (c := max M 0 * (2 * (r 0 : ℝ))) (fun _ ↦ norm_nonneg _)
      fun N ↦ (div_le_iff₀ (show 0 < 2 * (r 0 : ℝ) by positivity)).1 ?_
    by_contra hgt; push Not at hgt
    have hB_lt := lt_of_lt_of_le (lt_add_one (B : ℝ)) (hM _ ((le_max_left M 0).trans hgt.le))
    exact (((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt B.coe_nonneg hB_lt)).2 hB_lt).trans_le
      (by rw [ENNReal.ofReal_coe_nnreal, hB]; simpa only [zero_add] using le_iSup (fun N ↦
        ENNReal.ofReal (Φ a ((∑ k ∈ Finset.range N, ‖u (0 + k) a‖) / (2 * r 0 : ℝ)))) N)).false
  have hae_summable : ∀ᵐ a ∂μ, Summable (fun k ↦ u k a) :=
    hae_summable_norm.mono fun _ h ↦ h.of_norm
  let v : X → E := fun a ↦ x 0 a + ∑' k, u k a
  have hv_meas : AEStronglyMeasurable v μ := (MusielakOrliczSpace.aestronglyMeasurable (x 0)).add <|
    aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ Finset.aestronglyMeasurable_fun_sum _
      fun k _ ↦ MusielakOrliczSpace.aestronglyMeasurable (u k))
      (hae_summable.mono fun a ha ↦ ha.hasSum.tendsto_sum_nat)
  have hae_diff : ∀ m, ∀ᵐ a ∂μ, v a - x m a = ∑' k, u (m + k) a := fun m ↦ by
    have hsum : x m - x 0 = ∑ k ∈ Finset.range m, u k := by
      induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ← ih]; simp [u]
    filter_upwards [MusielakOrliczSpace.coeFn_sub (x m) (x 0),
      MusielakOrliczSpace.coeFn_finsetSum (Finset.range m) u,
      MusielakOrliczSpace.ext_iff.1 hsum, hae_summable] with a h1 h2 h3 h4
    simp only [Pi.sub_apply, Finset.sum_apply] at h1 h2
    rw [show v a - x m a = (∑' k, u k a) - (x m a - x 0 a) by dsimp [v]; abel, ← h1, h3, h2,
      ← h4.sum_add_tsum_nat_add m, add_sub_cancel_left]; simp_rw [add_comm _ m]
  have htail_le : ∀ m, eMusielakLuxemburgNorm Φ (v - ⇑(x m)) μ ≤ (2 * r m : ℝ≥0) := fun m ↦ by
    rw [eMusielakLuxemburgNorm_le_coe_iff hΦ.out
      (hv_meas.sub (MusielakOrliczSpace.aestronglyMeasurable (x m))) (by positivity)]
    refine (lintegral_mono_ae ?_).trans (hsup_le m)
    filter_upwards [hae_diff m, hae_summable_norm] with a hdiff hsum
    have hshift : Summable (fun k ↦ ‖u (m + k) a‖) := by
      simpa only [add_comm m] using (summable_nat_add_iff m).2 hsum
    exact (genOfRealMono hΦ.out a (div_nonneg (norm_nonneg _) (by positivity))
      (div_le_div_of_nonneg_right
        (by rw [Pi.sub_apply, hdiff]; exact norm_tsum_le_tsum_norm hshift)
        (by positivity))).trans <| le_of_tendsto'
      (((ENNReal.continuous_ofReal.comp (hΦ.out.isNFunction a).continuous).tendsto _).comp
        (Tendsto.div_const hshift.hasSum.tendsto_sum_nat _))
      fun N ↦ le_iSup (fun N ↦ ENNReal.ofReal
        (Φ a ((∑ k ∈ Finset.range N, ‖u (m + k) a‖) / (2 * r m : ℝ)))) N
  have hv_mem : MemGenMusielakOrlicz Φ v μ := by
    have h1 : MemGenMusielakOrlicz Φ (v - ⇑(x 0)) μ := memGenMusielakOrlicz_iff.2
      ⟨hv_meas.sub (MusielakOrliczSpace.aestronglyMeasurable (x 0)),
        (htail_le 0).trans_lt ENNReal.coe_lt_top⟩
    simpa [sub_add_cancel] using h1.add hΦ.out (MusielakOrliczSpace.memGenMusielakOrlicz (x 0))
  refine ⟨hv_mem.toMusielakOrliczSpace v, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((show Tendsto (fun m : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) from by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).eventually (Iio_mem_nhds hε))
  refine ⟨N, fun m hm ↦ lt_of_le_of_lt ?_ (hN m hm)⟩
  rw [dist_comm, dist_eq_norm, MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def,
    eMusielakLuxemburgNorm_congr_ae ((MusielakOrliczSpace.coeFn_sub _ _).trans
      ((MusielakOrliczSpace.coeFn_toMusielakOrliczSpace hv_mem).sub .rfl))]
  simpa [r] using ENNReal.toReal_mono ENNReal.coe_ne_top (htail_le m)

end Completeness

/-! ### 3. Musielak--Orlicz Hölder inequality and uniform scaling modular--norm equivalence -/

section HolderAndScaling

section RawHolderAndScaling
variable {X E E₁ E₂ : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- **Extended Musielak--Orlicz Hölder inequality**:
`∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤`
`2 * eMusielakLuxemburgNorm Φ f μ * eMusielakLuxemburgNorm (genComplement Φ) g μ`. -/
theorem lintegral_enorm_mul_le_two_mul_eMusielakLuxemburgNorm {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) {f : X → E₁} {g : X → E₂} {μ : Measure X}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      2 * eMusielakLuxemburgNorm Φ f μ * eMusielakLuxemburgNorm (genComplement Φ) g μ := by
  have hΦc : IsGenNFunction (genComplement Φ) := hΦ.genComplement
  rcases eq_or_ne (eMusielakLuxemburgNorm Φ f μ) 0 with hf0 | hf0
  · rw [lintegral_congr_ae ((eMusielakLuxemburgNorm_eq_zero_iff hΦ hf).1 hf0 |>.mono fun x hx ↦ by
      rw [eNorm_eq_nnNorm, show ‖f x‖₊ = 0 from NNReal.eq (by simpa using hx),
        ENNReal.coe_zero, zero_mul]), lintegral_zero]; exact zero_le
  rcases eq_or_ne (eMusielakLuxemburgNorm (genComplement Φ) g μ) 0 with hg0 | hg0
  · rw [lintegral_congr_ae ((eMusielakLuxemburgNorm_eq_zero_iff hΦc hg).1 hg0 |>.mono fun x hx ↦ by
      rw [eNorm_eq_nnNorm (g x), show ‖g x‖₊ = 0 from NNReal.eq (by simpa using hx),
        ENNReal.coe_zero, mul_zero]), lintegral_zero]; exact zero_le
  rcases eq_or_ne (eMusielakLuxemburgNorm Φ f μ) ∞ with hftop | hffin
  · rw [hftop, ENNReal.mul_top two_ne_zero, ENNReal.top_mul hg0]; exact le_top
  rcases eq_or_ne (eMusielakLuxemburgNorm (genComplement Φ) g μ) ∞ with hgtop | hgfin
  · rw [hgtop, mul_assoc, ENNReal.mul_top hf0, ENNReal.mul_top two_ne_zero]; exact le_top
  lift eMusielakLuxemburgNorm Φ f μ to ℝ≥0 using hffin with a ha
  lift eMusielakLuxemburgNorm (genComplement Φ) g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hg0)
  have hint_f := (eMusielakLuxemburgNorm_le_coe_iff hΦ hf ha0).1 ha.symm.le
  have hint_g := (eMusielakLuxemburgNorm_le_coe_iff hΦc hg hb0).1 hb.symm.le
  have hab0 : ((a * b : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (mul_pos ha0 hb0).ne'
  have hdiv_int : (((a * b : ℝ≥0) : ℝ≥0∞))⁻¹ * ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ 2 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hab0)]
    simp_rw [show ∀ x, (((a * b : ℝ≥0) : ℝ≥0∞))⁻¹ * (‖f x‖ₑ * ‖g x‖ₑ) =
        ENNReal.ofReal ((‖f x‖ / (a : ℝ)) * (‖g x‖ / (b : ℝ))) from fun x ↦ by
      rw [← ofReal_norm (f x), ← ofReal_norm (g x), ← ENNReal.coe_inv (mul_pos ha0 hb0).ne',
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (inv_nonneg.2 (a * b).coe_nonneg)]
      congr 1; push_cast; field_simp [(NNReal.coe_pos.2 ha0).ne', (NNReal.coe_pos.2 hb0).ne']]
    have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (Φ x (‖f x‖ / (a : ℝ)))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hΦ.aestronglyMeasurable_comp (hf.norm.mul_const (a : ℝ)⁻¹)).aemeasurable
    have hpt : ∀ x, ENNReal.ofReal ((‖f x‖ / (a : ℝ)) * (‖g x‖ / (b : ℝ))) ≤
        ENNReal.ofReal (Φ x (‖f x‖ / (a : ℝ))) +
          ENNReal.ofReal (genComplement Φ x (‖g x‖ / (b : ℝ))) := fun x ↦ by
      rw [← ENNReal.ofReal_add ((hΦ.isNFunction x).nonneg _) ((hΦc.isNFunction x).nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_; rw [genComplement_apply]
      exact (le_abs_self _).trans
        (abs_mul_le_add_nComplement (hΦ.isNFunction x) (‖f x‖ / (a : ℝ)) (‖g x‖ / (b : ℝ)))
    exact (lintegral_mono hpt).trans ((lintegral_add_left' hm _).symm ▸
      (add_le_add hint_f hint_g).trans_eq one_add_one_eq_two)
  rw [ENNReal.inv_mul_le_iff hab0 ENNReal.coe_ne_top, mul_comm] at hdiv_int
  exact hdiv_int.trans_eq (by rw [ENNReal.coe_mul, mul_assoc])

/-- Integrability of `x ↦ ‖f x‖ * ‖g x‖` for `f ∈ L^Φ(μ; E₁)` and `g ∈ L^{\tilde{Φ}}(μ; E₂)`. -/
theorem integrable_norm_mul_of_memGenMusielakOrlicz {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {f : X → E₁} {g : X → E₂} {μ : Measure X}
    (hf : MemGenMusielakOrlicz Φ f μ) (hg : MemGenMusielakOrlicz (genComplement Φ) g μ) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ :=
  ⟨hf.1.norm.mul hg.1.norm, by
    rw [HasFiniteIntegral, show (∫⁻ x, ‖‖f x‖ * ‖g x‖‖ₑ ∂μ) = ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ from
      lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]]
    exact (lintegral_enorm_mul_le_two_mul_eMusielakLuxemburgNorm hΦ hf.1 hg.1).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.2) hg.2)⟩

/-- **Bochner Musielak--Orlicz Hölder inequality**:
`∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤`
`2 * musielakLuxemburgNorm Φ f μ * musielakLuxemburgNorm (genComplement Φ) g μ`. -/
theorem integral_norm_mul_le_two_mul_musielakLuxemburgNorm {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) {f : X → E₁} {g : X → E₂} {μ : Measure X}
    (hf : MemGenMusielakOrlicz Φ f μ) (hg : MemGenMusielakOrlicz (genComplement Φ) g μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      2 * musielakLuxemburgNorm Φ f μ * musielakLuxemburgNorm (genComplement Φ) g μ := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (hf.1.norm.mul hg.1.norm),
    lintegral_congr fun x ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]]
  simpa [musielakLuxemburgNorm_def, ENNReal.toReal_mul] using ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hf.2.ne) hg.2.ne)
    (lintegral_enorm_mul_le_two_mul_eMusielakLuxemburgNorm hΦ hf.1 hg.1)

private lemma aestronglyMeasurable_comp_norm_div {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {f : X → E} {μ : Measure X} (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    AEStronglyMeasurable (fun x ↦ Φ x (‖f x‖ / c)) μ :=
  hΦ.aestronglyMeasurable_comp (hf.norm.mul_const c⁻¹)

private lemma integrable_comp_norm_div_of_scaling {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {ℓ m : ℝ} (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    {f : X → E} {μ : Measure X} (hf : MemGenMusielakOrlicz Φ f μ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x ↦ Φ x (‖f x‖ / c)) μ := by
  let rnn : ℝ≥0 := (eMusielakLuxemburgNorm Φ f μ).toNNReal + 1
  have hr_pos : 0 < rnn := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  have hr_coe_pos : 0 < (rnn : ℝ) := NNReal.coe_pos.2 hr_pos
  have hint_r := (eMusielakLuxemburgNorm_le_coe_iff hΦ hf.1 hr_pos).1 (by
    rw [← ENNReal.coe_toNNReal hf.2.ne, ENNReal.coe_le_coe]
    exact le_add_of_nonneg_right zero_le_one)
  let K : ℝ := simonenkoUpper ℓ m ((rnn : ℝ) / c)
  have hK_nn : 0 ≤ K := simonenkoUpper_nonneg _ _ (div_nonneg hr_coe_pos.le hc.le)
  have hlt : ∫⁻ x, ENNReal.ofReal (Φ x (‖f x‖ / c)) ∂μ < ∞ := calc
    ∫⁻ x, ENNReal.ofReal (Φ x (‖f x‖ / c)) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal K * ENNReal.ofReal (Φ x (‖f x‖ / (rnn : ℝ))) ∂μ :=
        lintegral_mono fun x ↦ by
          rw [← ENNReal.ofReal_mul hK_nn]; refine ENNReal.ofReal_le_ofReal ?_
          have hs := (hasScalingBounds_iff.1 (hsc x (mem_univ x)) (‖f x‖ / (rnn : ℝ))
            (div_nonneg (norm_nonneg _) hr_coe_pos.le) ((rnn : ℝ) / c)
            (div_nonneg hr_coe_pos.le hc.le)).2
          field_simp [hr_coe_pos.ne'] at hs; exact hs
    _ = ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (Φ x (‖f x‖ / (rnn : ℝ))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne
    _ ≤ ENNReal.ofReal K * 1 := mul_le_mul_of_nonneg_left hint_r zero_le
    _ < ∞ := by simp [ENNReal.ofReal_lt_top]
  exact (lintegral_ofReal_ne_top_iff_integrable (aestronglyMeasurable_comp_norm_div hΦ hf.1 c)
    (Eventually.of_forall fun x ↦ (hΦ.isNFunction x).nonneg _)).1 hlt.ne

/-- Under uniform scaling, `x ↦ Φ x ‖f x‖` is integrable for `f ∈ MemGenMusielakOrlicz Φ · μ`. -/
theorem integrable_of_memGenMusielakOrlicz {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) {ℓ m : ℝ}
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) {f : X → E} {μ : Measure X}
    (hf : MemGenMusielakOrlicz Φ f μ) : Integrable (fun x ↦ Φ x ‖f x‖) μ := by
  simpa using integrable_comp_norm_div_of_scaling hΦ hsc hf zero_lt_one

/-- Under uniform scaling bounds, `MemGenMusielakOrlicz` equals `genMusielakModular < ∞`. -/
theorem memGenMusielakOrlicz_iff_genMusielakModular_lt_top {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {ℓ m : ℝ} (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) {f : X → E} {μ : Measure X} :
    MemGenMusielakOrlicz Φ f μ ↔ AEStronglyMeasurable f μ ∧ genMusielakModular Φ f μ < ∞ :=
  ⟨fun hf ↦ ⟨hf.1, (ofReal_musielakIntegral_eq_genMusielakModular hΦ
      (integrable_of_memGenMusielakOrlicz hΦ hsc hf)).symm ▸ ENNReal.ofReal_lt_top⟩,
    fun ⟨hf, hmod⟩ ↦ MemGenMusielakOrlicz.of_genMusielakModular_lt_top hΦ hf hmod⟩
end RawHolderAndScaling

namespace MusielakOrliczSpace
section Holder
variable {X E₁ E₂ : Type*} [MeasurableSpace X] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
  {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X}
/-- Integrability of `x ↦ ‖u x‖ * ‖v x‖` for `u ∈ L^Φ` and `v ∈ L^{\tilde{Φ}}`. -/
theorem integrable_norm_mul (u : MusielakOrliczSpace E₁ Φ μ)
    (v : MusielakOrliczSpace E₂ (genComplement Φ) μ) : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ :=
  integrable_norm_mul_of_memGenMusielakOrlicz hΦ.out
    (MusielakOrliczSpace.memGenMusielakOrlicz u) (MusielakOrliczSpace.memGenMusielakOrlicz v)

/-- **Musielak--Orlicz Hölder inequality** on norms: `∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤ 2 * ‖u‖ * ‖v‖`. -/
theorem integral_norm_mul_le (u : MusielakOrliczSpace E₁ Φ μ)
    (v : MusielakOrliczSpace E₂ (genComplement Φ) μ) : ∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤ 2 * ‖u‖ * ‖v‖ :=
  integral_norm_mul_le_two_mul_musielakLuxemburgNorm hΦ.out
    (MusielakOrliczSpace.memGenMusielakOrlicz u) (MusielakOrliczSpace.memGenMusielakOrlicz v)

/-- Pointwise inner products of elements in dual Musielak--Orlicz spaces are integrable. -/
theorem integrable_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : MusielakOrliczSpace E Φ μ) (v : MusielakOrliczSpace E (genComplement Φ) μ) :
    Integrable (fun x ↦ ⟪u x, v x⟫) μ :=
  (integrable_norm_mul u v).mono' ((MusielakOrliczSpace.aestronglyMeasurable u).inner
    (MusielakOrliczSpace.aestronglyMeasurable v)) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (u x) (v x))

/-- **Musielak--Orlicz Hölder inequality** on inner products:
`|∫ x, ⟪u x, v x⟫ ∂μ| ≤ 2 * ‖u‖ * ‖v‖`. -/
theorem abs_integral_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : MusielakOrliczSpace E Φ μ) (v : MusielakOrliczSpace E (genComplement Φ) μ) :
    |∫ x, ⟪u x, v x⟫ ∂μ| ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono (integrable_inner u v).norm (integrable_norm_mul u v)
      fun x ↦ abs_real_inner_le_norm (u x) (v x)).trans (integral_norm_mul_le u v)

/-- Pointwise products of real Musielak--Orlicz functions in dual spaces are integrable. -/
theorem integrable_mul (u : MusielakOrliczSpace ℝ Φ μ)
    (v : MusielakOrliczSpace ℝ (genComplement Φ) μ) : Integrable (fun x ↦ u x * v x) μ := by
  simpa [mul_comm] using integrable_inner u v

/-- **Musielak--Orlicz Hölder inequality** on `ℝ`: `|∫ x, u x * v x ∂μ| ≤ 2 * ‖u‖ * ‖v‖`. -/
theorem abs_integral_mul_le (u : MusielakOrliczSpace ℝ Φ μ)
    (v : MusielakOrliczSpace ℝ (genComplement Φ) μ) : |∫ x, u x * v x ∂μ| ≤ 2 * ‖u‖ * ‖v‖ := by
  simpa [mul_comm] using abs_integral_inner_le u v
end Holder

section Scaling
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {Φ : X → ℝ → ℝ}
  [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X}

/-- **Unit modular attainment**: under uniform scaling bounds `(ℓ, m)`, if `u ≠ 0`, then
`musielakIntegral Φ (fun x ↦ ‖u x‖ / ‖u‖) μ = 1`. -/
theorem musielakIntegral_div_norm_eq_one {ℓ m : ℝ} (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    {u : MusielakOrliczSpace F Φ μ} (hu : u ≠ 0) :
    musielakIntegral Φ (fun x ↦ ‖u x‖ / ‖u‖) μ = 1 := by
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  have he_ne0 : eMusielakLuxemburgNorm Φ (⇑u) μ ≠ 0 := fun h0 ↦ by
    rw [norm_def, musielakLuxemburgNorm_def, h0, ENNReal.toReal_zero] at hr; exact lt_irrefl 0 hr
  have heq_fn : ∀ c > 0, (fun x ↦ Φ x ‖‖u x‖ / c‖) = fun x ↦ Φ x (‖u x‖ / c) := fun c hc ↦
    funext fun x ↦ by rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hc.le)]
  have hle1 : musielakIntegral Φ (fun x ↦ ‖u x‖ / ‖u‖) μ ≤ 1 := by
    have hmod := genMusielakModular_div_eMusielakLuxemburgNorm_le_one hΦ.out
      (MusielakOrliczSpace.aestronglyMeasurable u) he_ne0 (eMusielakLuxemburgNorm_ne_top u)
    have hcongr : Integrable (fun x ↦ Φ x ‖‖u x‖ / ‖u‖‖) μ := by
      rw [heq_fn ‖u‖ hr]; exact integrable_comp_norm_div_of_scaling hΦ.out hsc
        (MusielakOrliczSpace.memGenMusielakOrlicz u) hr
    change genMusielakModular Φ (fun x ↦ ‖u x‖ / ‖u‖) μ ≤ 1 at hmod
    rw [← ofReal_musielakIntegral_eq_genMusielakModular hΦ.out hcongr, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at hmod; exact hmod
  refine le_antisymm hle1 ?_; by_contra hlt; push Not at hlt
  let cSeq : ℕ → ℝ := fun n ↦ ‖u‖ * (1 - 1 / ((n : ℝ) + 2))
  have hc_half : ∀ n, ‖u‖ / 2 ≤ cSeq n ∧ cSeq n < ‖u‖ := fun n ↦ by
    have h1 := one_div_le_one_div_of_le zero_lt_two
      (show (2 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [cSeq]; nlinarith, mul_lt_of_lt_one_right hr (sub_lt_self 1 (by positivity))⟩
  have htend_c : Tendsto cSeq atTop (𝓝 ‖u‖) := by
    simpa [cSeq] using (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))) :
      Tendsto (fun n : ℕ ↦ ‖u‖ * (1 - (1 : ℝ) / ((n : ℝ) + 2))) atTop (𝓝 (‖u‖ * (1 - 0))))
  have htend_int : Tendsto (fun n ↦ ∫ x, Φ x (‖u x‖ / cSeq n) ∂μ) atTop
      (𝓝 (∫ x, Φ x (‖u x‖ / ‖u‖) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ Φ x (‖u x‖ / (‖u‖ / 2)))
      (fun n ↦ aestronglyMeasurable_comp_norm_div hΦ.out
        (MusielakOrliczSpace.aestronglyMeasurable u) (cSeq n))
      (integrable_comp_norm_div_of_scaling hΦ.out hsc
        (MusielakOrliczSpace.memGenMusielakOrlicz u) (half_pos hr))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg ((hΦ.out.isNFunction x).nonneg _)]
        exact genMono hΦ.out x (div_nonneg (norm_nonneg _)
          (lt_of_lt_of_le (half_pos hr) (hc_half n).1).le)
          (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hr) (hc_half n).1))
      (Eventually.of_forall fun x ↦
        ((hΦ.out.isNFunction x).continuous.tendsto _).comp (tendsto_const_nhds.div htend_c hr.ne'))
  obtain ⟨n, hn⟩ := (htend_int.eventually (Iio_mem_nhds
    (by rwa [musielakIntegral_def, heq_fn ‖u‖ hr] at hlt))).exists
  have hcn_pos : 0 < cSeq n := lt_of_lt_of_le (half_pos hr) (hc_half n).1
  let cnn : ℝ≥0 := ⟨cSeq n, hcn_pos.le⟩
  have hle_c : eMusielakLuxemburgNorm Φ (⇑u) μ ≤ (cnn : ℝ≥0∞) := by
    rw [eMusielakLuxemburgNorm_le_coe_iff hΦ.out
      (MusielakOrliczSpace.aestronglyMeasurable u) hcn_pos]
    change ∫⁻ x, ENNReal.ofReal (Φ x (‖u x‖ / cSeq n)) ∂μ ≤ 1
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_comp_norm_div_of_scaling hΦ.out hsc
      (MusielakOrliczSpace.memGenMusielakOrlicz u) hcn_pos)
      (Eventually.of_forall fun x ↦ (hΦ.out.isNFunction x).nonneg _)]
    exact (ENNReal.ofReal_le_ofReal hn.le).trans_eq ENNReal.ofReal_one
  have hr_le : ‖u‖ ≤ cSeq n := by
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top hle_c; rwa [ENNReal.coe_toReal] at h
  linarith [(hc_half n).2]

/-- **Unit-ball equivalence** under uniform scaling bounds `(ℓ, m)`:
`‖u‖ ≤ 1 ↔ musielakIntegral Φ u μ ≤ 1`. -/
theorem norm_le_one_iff_musielakIntegral_le_one {ℓ m : ℝ}
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) (u : MusielakOrliczSpace F Φ μ) :
    ‖u‖ ≤ 1 ↔ musielakIntegral Φ u μ ≤ 1 := by
  have he_iff : ‖u‖ ≤ 1 ↔ eMusielakLuxemburgNorm Φ (⇑u) μ ≤ 1 := by
    rw [norm_def, musielakLuxemburgNorm_def, ← ENNReal.toReal_one,
      ENNReal.toReal_le_toReal (eMusielakLuxemburgNorm_ne_top u) ENNReal.one_ne_top]
  rw [he_iff, eMusielakLuxemburgNorm_le_one_iff hΦ.out (MusielakOrliczSpace.aestronglyMeasurable u),
    ← ofReal_musielakIntegral_eq_genMusielakModular hΦ.out
      (integrable_of_memGenMusielakOrlicz hΦ.out hsc (MusielakOrliczSpace.memGenMusielakOrlicz u)),
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]

private lemma modular_bounds_pos {ℓ m : ℝ} (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    {u : MusielakOrliczSpace F Φ μ} (hu : u ≠ 0) :
    simonenkoLower ℓ m ‖u‖ ≤ musielakIntegral Φ u μ ∧
      musielakIntegral Φ u μ ≤ simonenkoUpper ℓ m ‖u‖ := by
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu; have h1 := musielakIntegral_div_norm_eq_one hsc hu
  have hint1 :=
    integrable_of_memGenMusielakOrlicz hΦ.out hsc (MusielakOrliczSpace.memGenMusielakOrlicz u)
  have hintr : Integrable (fun x ↦ Φ x ‖‖u x‖ / ‖u‖‖) μ :=
    (integrable_comp_norm_div_of_scaling hΦ.out hsc
      (MusielakOrliczSpace.memGenMusielakOrlicz u) hr).congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hr.le)])
  have hbd : ∀ x, simonenkoLower ℓ m ‖u‖ * Φ x ‖‖u x‖ / ‖u‖‖ ≤ Φ x ‖u x‖ ∧
      Φ x ‖u x‖ ≤ simonenkoUpper ℓ m ‖u‖ * Φ x ‖‖u x‖ / ‖u‖‖ := fun x ↦ by
    have hs := hasScalingBounds_iff.1 (hsc x (mem_univ x)) (‖u x‖ / ‖u‖)
      (div_nonneg (norm_nonneg _) hr.le) ‖u‖ hr.le
    rw [div_mul_cancel₀ _ hr.ne'] at hs
    rwa [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hr.le)]
  refine ⟨?_, ?_⟩
  · rw [show simonenkoLower ℓ m ‖u‖ = ∫ x, simonenkoLower ℓ m ‖u‖ * Φ x ‖‖u x‖ / ‖u‖‖ ∂μ by
      rw [integral_const_mul, ← musielakIntegral_def, h1, mul_one]]
    exact integral_mono (hintr.const_mul _) hint1 fun x ↦ (hbd x).1
  · rw [show simonenkoUpper ℓ m ‖u‖ = ∫ x, simonenkoUpper ℓ m ‖u‖ * Φ x ‖‖u x‖ / ‖u‖‖ ∂μ by
      rw [integral_const_mul, ← musielakIntegral_def, h1, mul_one]]
    exact integral_mono hint1 (hintr.const_mul _) fun x ↦ (hbd x).2

/-- **Modular--norm lower comparison**: under `HasUniformScalingBoundsOn Set.univ Φ ℓ m`
(`0 < ℓ ≤ m`), `simonenkoLower ℓ m ‖u‖ ≤ musielakIntegral Φ u μ`. -/
theorem simonenkoLower_norm_le_musielakIntegral {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) (u : MusielakOrliczSpace F Φ μ) :
    simonenkoLower ℓ m ‖u‖ ≤ musielakIntegral Φ u μ := by
  by_cases hu : u = 0
  · subst hu; rw [norm_zero, simonenkoLower_zero hℓ (lt_of_lt_of_le hℓ hℓm)]
    exact musielakIntegral_nonneg hΦ.out _ _
  · exact (modular_bounds_pos hsc hu).1

/-- **Modular--norm upper comparison**: under `HasUniformScalingBoundsOn Set.univ Φ ℓ m`
(`0 < ℓ ≤ m`), `musielakIntegral Φ u μ ≤ simonenkoUpper ℓ m ‖u‖`. -/
theorem musielakIntegral_le_simonenkoUpper_norm {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) (u : MusielakOrliczSpace F Φ μ) :
    musielakIntegral Φ u μ ≤ simonenkoUpper ℓ m ‖u‖ := by
  by_cases hu : u = 0
  · subst hu; rw [norm_zero, simonenkoUpper_zero hℓ (lt_of_lt_of_le hℓ hℓm)]
    have hae0 : (fun x ↦ Φ x ‖(0 : MusielakOrliczSpace F Φ μ) x‖) =ᵐ[μ] fun _ ↦ 0 :=
      coeFn_zero.mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, norm_zero, (hΦ.out.isNFunction x).map_zero]
    rw [musielakIntegral_def, integral_congr_ae hae0, integral_zero]
  · exact (modular_bounds_pos hsc hu).2

/-- **Norm--modular convergence equivalence**: under `HasUniformScalingBoundsOn Set.univ Φ ℓ m`
(`0 < ℓ ≤ m`), `‖u i‖ → 0 ↔ musielakIntegral Φ (u i) μ → 0`. -/
theorem tendsto_norm_zero_iff_tendsto_musielakIntegral_zero {ι : Type*} {l : Filter ι}
    {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) (u : ι → MusielakOrliczSpace F Φ μ) :
    Tendsto (fun i ↦ ‖u i‖) l (𝓝 0) ↔ Tendsto (fun i ↦ musielakIntegral Φ (u i) μ) l (𝓝 0) := by
  have hm : 0 < m := lt_of_lt_of_le hℓ hℓm; constructor
  · intro hnorm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun i ↦ musielakIntegral_nonneg hΦ.out (⇑(u i)) μ)
      (fun i ↦ musielakIntegral_le_simonenkoUpper_norm hℓ hℓm hsc (u i))
    exact ((by simpa [Function.comp_def, Real.zero_rpow hℓ.ne'] using
      ((Real.continuous_rpow_const hℓ.le).tendsto 0).comp hnorm :
        Tendsto (fun i ↦ ‖u i‖ ^ ℓ) l (𝓝 0)).congr' (hnorm.eventually (Iio_mem_nhds zero_lt_one)
          |>.mono fun i hi ↦ (simonenkoUpper_of_le_one hℓ hℓm (norm_nonneg _) hi.le).symm))
  · intro hint; rw [Metric.tendsto_nhds] at hint ⊢; intro ε hε
    let δ : ℝ := (min ε 1) ^ m
    filter_upwards [hint δ (Real.rpow_pos_of_pos (lt_min hε zero_lt_one) m)] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (musielakIntegral_nonneg hΦ.out (⇑(u i)) μ)] at hi
    have hlow := (simonenkoLower_norm_le_musielakIntegral hℓ hℓm hsc (u i)).trans_lt hi
    have hlt1 : ‖u i‖ < 1 := by
      by_contra hge1; push Not at hge1; rw [simonenkoLower_of_one_le hℓm hge1] at hlow
      linarith [Real.one_le_rpow hge1 hℓ.le,
        Real.rpow_le_one (le_min hε.le zero_le_one) (min_le_right ε 1) hm.le]
    rw [simonenkoLower_of_le_one hℓ hℓm (norm_nonneg _) hlt1.le] at hlow
    have hlt_min : ‖u i‖ < min ε 1 := by
      by_contra hge; push Not at hge
      linarith [Real.rpow_le_rpow (le_min hε.le zero_le_one) hge hm.le]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hlt_min.trans_le (min_le_left ε 1)

/-- **Boundedness equivalence**: under `HasUniformScalingBoundsOn Set.univ Φ ℓ m`
(`0 < ℓ ≤ m`), a family `u` is norm-bounded iff its modulars `musielakIntegral Φ (u i) μ`
are bounded. -/
theorem bddAbove_range_norm_iff_bddAbove_range_musielakIntegral {ι : Type*} {ℓ m : ℝ}
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    (u : ι → MusielakOrliczSpace F Φ μ) :
    BddAbove (Set.range fun i ↦ ‖u i‖) ↔
      BddAbove (Set.range fun i ↦ musielakIntegral Φ (u i) μ) := by
  have hm : 0 < m := lt_of_lt_of_le hℓ hℓm; constructor
  · rintro ⟨M, hM⟩; refine ⟨max (max M 1 ^ ℓ) (max M 1 ^ m), fun _ ⟨i, hi_eq⟩ ↦ hi_eq ▸ ?_⟩
    have hi : ‖u i‖ ≤ max M 1 := (hM ⟨i, rfl⟩).trans (le_max_left _ _)
    refine (musielakIntegral_le_simonenkoUpper_norm hℓ hℓm hsc (u i)).trans ?_
    rw [simonenkoUpper_def]; exact max_le_max (Real.rpow_le_rpow (norm_nonneg _) hi hℓ.le)
      (Real.rpow_le_rpow (norm_nonneg _) hi hm.le)
  · rintro ⟨C, hC⟩; refine ⟨max 1 ((max C 1) ^ ℓ⁻¹), fun _ ⟨i, hi_eq⟩ ↦ hi_eq ▸ ?_⟩
    rcases le_or_gt ‖u i‖ 1 with h1 | h1; · exact h1.trans (le_max_left _ _)
    have hlow : ‖u i‖ ^ ℓ ≤ max C 1 := by
      rw [← simonenkoLower_of_one_le hℓm h1.le]
      exact (simonenkoLower_norm_le_musielakIntegral hℓ hℓm hsc (u i)).trans
        ((hC ⟨i, rfl⟩).trans (le_max_left _ _))
    calc ‖u i‖ = (‖u i‖ ^ ℓ) ^ ℓ⁻¹ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hℓ.ne', Real.rpow_one]
      _ ≤ (max C 1) ^ ℓ⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlow (by positivity)
      _ ≤ max 1 ((max C 1) ^ ℓ⁻¹) := le_max_right _ _

end Scaling
end MusielakOrliczSpace

/-! ### 4. Variable-exponent power lemma -/

section VariableExponentPower

/-- Generalized $N$-function, uniform scaling, and uniform unit bounds for variable-exponent
power functions `R x t = (p x)⁻¹ * |t| ^ p x`. -/
theorem isGenNFunction_rpow_var {X : Type*} [MeasurableSpace X] {p : X → ℝ} {r_lo r_hi : ℝ}
    (hr_lo : 1 < r_lo) (hlo_hi : r_lo ≤ r_hi) (hp_meas : Measurable p)
    (hp_bd : ∀ x, r_lo ≤ p x ∧ p x ≤ r_hi) :
    IsGenNFunction (fun x t ↦ (p x)⁻¹ * |t| ^ p x) ∧
      HasUniformScalingBoundsOn Set.univ (fun x t ↦ (p x)⁻¹ * |t| ^ p x) r_lo r_hi ∧
      UniformUnitBoundsOn Set.univ (fun x t ↦ (p x)⁻¹ * |t| ^ p x) r_hi⁻¹ r_lo⁻¹ := by
  have hr_lo_pos : 0 < r_lo := zero_lt_one.trans hr_lo
  have hr_hi_pos : 0 < r_hi := hr_lo_pos.trans_le hlo_hi
  refine ⟨isGenNFunction_iff.2 ⟨fun _ ↦ hp_meas.inv.mul (measurable_const.pow hp_meas), fun x ↦ ?_⟩,
    hasUniformScalingBoundsOn_iff.2 fun x _ ↦ hasScalingBounds_iff.2 fun t _ τ hτ ↦ ?_,
    uniformUnitBoundsOn_iff.2 ⟨inv_pos.2 hr_hi_pos,
      (inv_le_inv₀ hr_hi_pos hr_lo_pos).2 hlo_hi, fun x _ ↦ ?_⟩⟩
  · simpa [div_eq_inv_mul] using isNFunction_rpow_div (lt_of_lt_of_le hr_lo (hp_bd x).1)
  · obtain ⟨hp_lo, hp_hi⟩ := hp_bd x; have hp_pos : 0 < p x := hr_lo_pos.trans_le hp_lo
    have hrpow_nn : 0 ≤ (p x)⁻¹ * |t| ^ p x :=
      mul_nonneg (inv_nonneg.2 hp_pos.le) (Real.rpow_nonneg (abs_nonneg t) _)
    rw [show (p x)⁻¹ * |t * τ| ^ p x = τ ^ p x * ((p x)⁻¹ * |t| ^ p x) by
      rw [abs_mul, abs_of_nonneg hτ, Real.mul_rpow (abs_nonneg t) hτ]; ring]
    rcases le_or_gt τ 1 with hτ1 | hτ1
    · rw [simonenkoLower_of_le_one hr_lo_pos hlo_hi hτ hτ1,
        simonenkoUpper_of_le_one hr_lo_pos hlo_hi hτ hτ1]
      exact ⟨mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge' hτ hτ1 hp_pos.le hp_hi) hrpow_nn,
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge' hτ hτ1 hr_lo_pos.le hp_lo) hrpow_nn⟩
    · rw [simonenkoLower_of_one_le hlo_hi hτ1.le, simonenkoUpper_of_one_le hlo_hi hτ1.le]
      exact ⟨mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hτ1.le hp_lo) hrpow_nn,
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hτ1.le hp_hi) hrpow_nn⟩
  · obtain ⟨hp_lo, hp_hi⟩ := hp_bd x; have hp_pos : 0 < p x := hr_lo_pos.trans_le hp_lo
    simp only [abs_one, Real.one_rpow, mul_one]
    exact ⟨(inv_le_inv₀ hr_hi_pos hp_pos).2 hp_hi, (inv_le_inv₀ hp_pos hr_lo_pos).2 hp_lo⟩

section RpowBounds
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {h₁ h₂ : X → ℝ}
  {h₁_lo h₁_hi h₂_lo h₂_hi : ℝ}

private lemma rpow_eMusielakLuxemburgNorm_le (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂)
    (hh₁_lo : 0 < h₁_lo) (hh₁_bd : ∀ x, h₁_lo ≤ h₁ x ∧ h₁ x ≤ h₁_hi)
    (hh₂_lo : 1 < h₂_lo) (hh₂_bd : ∀ x, h₂_lo ≤ h₂ x ∧ h₂ x ≤ h₂_hi)
    (hh₁₂ : 1 < h₁_lo * h₂_lo) {u : X → ℝ}
    (hu : MemGenMusielakOrlicz (fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)) u μ) :
    let P : X → ℝ → ℝ := fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)
    let B : X → ℝ → ℝ := fun x t ↦ (h₂ x)⁻¹ * |t| ^ (h₂ x)
    let Θ : ℝ := (max 1 h₁_hi) ^ (1 / h₂_lo) *
      max (musielakLuxemburgNorm P u μ ^ h₁_lo) (musielakLuxemburgNorm P u μ ^ h₁_hi)
    AEStronglyMeasurable (fun x ↦ |u x| ^ h₁ x) μ ∧
      eMusielakLuxemburgNorm B (fun x ↦ |u x| ^ h₁ x) μ ≤ ENNReal.ofReal Θ := by
  intro P B Θ
  have hB_gen := (isGenNFunction_rpow_var hh₂_lo (le_max_left h₂_lo h₂_hi) hh₂_meas
    (fun x ↦ ⟨(hh₂_bd x).1, (hh₂_bd x).2.trans (le_max_right _ _)⟩)).1
  have hP_gen := (isGenNFunction_rpow_var hh₁₂ (mul_le_mul (le_max_left h₁_lo h₁_hi)
    (le_max_left h₂_lo h₂_hi) (zero_lt_one.trans hh₂_lo).le (hh₁_lo.le.trans (le_max_left _ _)))
    (show Measurable (fun x ↦ h₁ x * h₂ x) from hh₁_meas.mul hh₂_meas) (fun x ↦
      ⟨mul_le_mul (hh₁_bd x).1 (hh₂_bd x).1 (zero_lt_one.trans hh₂_lo).le
          (hh₁_lo.le.trans (hh₁_bd x).1),
        mul_le_mul ((hh₁_bd x).2.trans (le_max_right _ _)) ((hh₂_bd x).2.trans (le_max_right _ _))
          ((zero_lt_one.trans hh₂_lo).le.trans (hh₂_bd x).1)
          (hh₁_lo.le.trans (le_max_left _ _))⟩)).1
  have hmeas_rpow : AEStronglyMeasurable (fun x ↦ |u x| ^ h₁ x) μ :=
    (hu.1.norm.aemeasurable.pow hh₁_meas.aemeasurable).aestronglyMeasurable
  refine ⟨hmeas_rpow, ?_⟩; set Λ : ℝ := musielakLuxemburgNorm P u μ
  rcases eq_or_lt_of_le (musielakLuxemburgNorm_nonneg P u μ) with hΛ0 | hΛ_pos
  · have he0 : eMusielakLuxemburgNorm P u μ = 0 := by
      have h := hΛ0.symm
      rwa [musielakLuxemburgNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hu.2.ne] at h
    have hrpow0 : (fun x ↦ |u x| ^ h₁ x) =ᵐ[μ] 0 :=
      ((eMusielakLuxemburgNorm_eq_zero_iff_ae_eq_zero hP_gen hu.1).1 he0).mono fun x hx ↦ by
        simp [hx, Real.zero_rpow (hh₁_lo.trans_le (hh₁_bd x).1).ne']
    rw [eMusielakLuxemburgNorm_congr_ae hrpow0, eMusielakLuxemburgNorm_zero hB_gen]; exact zero_le
  have hΘ_pos : 0 < Θ := mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one
    (le_max_left _ _)) _) (lt_of_lt_of_le (Real.rpow_pos_of_pos hΛ_pos h₁_lo) (le_max_left _ _))
  let Θnn : ℝ≥0 := ⟨Θ, hΘ_pos.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hΘ_pos.le,
    eMusielakLuxemburgNorm_le_coe_iff hB_gen hmeas_rpow hΘ_pos]
  have he_ne0 : eMusielakLuxemburgNorm P u μ ≠ 0 := fun h0 ↦ by
    rw [musielakLuxemburgNorm_def, h0, ENNReal.toReal_zero] at hΛ_pos; exact lt_irrefl 0 hΛ_pos
  have hmod_le := genMusielakModular_div_eMusielakLuxemburgNorm_le_one hP_gen hu.1 he_ne0 hu.2.ne
  rw [genMusielakModular_def] at hmod_le
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans hmod_le
  obtain ⟨hx1_lo, hx1_hi⟩ := hh₁_bd x; obtain ⟨hx2_lo, _⟩ := hh₂_bd x
  have hx1_pos : 0 < h₁ x := hh₁_lo.trans_le hx1_lo
  have hx2_pos : 0 < h₂ x := zero_lt_one.trans (hh₂_lo.trans_le hx2_lo)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ENNReal.toReal_nonneg),
    Real.norm_eq_abs, show (eMusielakLuxemburgNorm P u μ).toReal = Λ from rfl]
  rcases eq_or_lt_of_le (abs_nonneg (u x)) with hux0 | hux_pos
  · simp [hux0.symm, Real.zero_rpow hx1_pos.ne', Real.zero_rpow hx2_pos.ne',
      Real.zero_rpow (mul_pos hx1_pos hx2_pos).ne']
  have hK_bd : h₁ x ≤ ((max 1 h₁_hi) ^ (1 / h₂_lo)) ^ h₂ x := by
    rw [← Real.rpow_mul (zero_le_one.trans (le_max_left _ _)), one_div_mul_eq_div]
    exact hx1_hi.trans ((le_max_right 1 h₁_hi).trans <| (Real.rpow_one (max 1 h₁_hi)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 h₁_hi)
        ((one_le_div (zero_lt_one.trans hh₂_lo)).2 hx2_lo)))
  have hΛ_bd : Λ ^ h₁ x ≤ max (Λ ^ h₁_lo) (Λ ^ h₁_hi) := by
    rcases le_or_gt Λ 1 with hΛ1 | hΛ1
    · exact (Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ1 hx1_lo).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hΛ1.le hx1_hi).trans (le_max_right _ _)
  have hΘ_bd : h₁ x * Λ ^ (h₁ x * h₂ x) ≤ Θ ^ h₂ x := by
    dsimp [Θ]; rw [Real.mul_rpow (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      (Real.rpow_nonneg hΛ_pos.le _ |>.trans (le_max_left _ _))]
    exact mul_le_mul hK_bd
      (by rw [Real.rpow_mul hΛ_pos.le]
          exact Real.rpow_le_rpow (Real.rpow_nonneg hΛ_pos.le _) hΛ_bd hx2_pos.le)
      (Real.rpow_nonneg hΛ_pos.le _)
      (Real.rpow_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _) _)
  change (h₂ x)⁻¹ * |(|u x| ^ h₁ x) / (Θnn : ℝ)| ^ h₂ x ≤
    (h₁ x * h₂ x)⁻¹ * |(|u x|) / Λ| ^ (h₁ x * h₂ x)
  rw [show (Θnn : ℝ) = Θ from rfl,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg hux_pos.le _) hΘ_pos.le),
    abs_of_nonneg (div_nonneg hux_pos.le hΛ_pos.le),
    Real.div_rpow (Real.rpow_nonneg hux_pos.le _) hΘ_pos.le, ← Real.rpow_mul hux_pos.le,
    Real.div_rpow hux_pos.le hΛ_pos.le, ← div_eq_inv_mul, ← div_eq_inv_mul, div_div, div_div,
    div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hΘ_pos _) hx2_pos)
      (mul_pos (Real.rpow_pos_of_pos hΛ_pos _) (mul_pos hx1_pos hx2_pos))]
  calc |u x| ^ (h₁ x * h₂ x) * (Λ ^ (h₁ x * h₂ x) * (h₁ x * h₂ x))
      = (|u x| ^ (h₁ x * h₂ x) * h₂ x) * (h₁ x * Λ ^ (h₁ x * h₂ x)) := by ring
    _ ≤ (|u x| ^ (h₁ x * h₂ x) * h₂ x) * Θ ^ h₂ x :=
        mul_le_mul_of_nonneg_left hΘ_bd (mul_nonneg (Real.rpow_nonneg hux_pos.le _) hx2_pos.le)
    _ = |u x| ^ (h₁ x * h₂ x) * (Θ ^ h₂ x * h₂ x) := by ring

/-- Variable-exponent power embedding: `|u| ^ h₁ ∈ L^B(μ)` for `u ∈ L^P(μ)`. -/
theorem rpow_memGenMusielakOrlicz (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂)
    (hh₁_lo : 0 < h₁_lo) (hh₁_bd : ∀ x, h₁_lo ≤ h₁ x ∧ h₁ x ≤ h₁_hi)
    (hh₂_lo : 1 < h₂_lo) (hh₂_bd : ∀ x, h₂_lo ≤ h₂ x ∧ h₂ x ≤ h₂_hi)
    (hh₁₂ : 1 < h₁_lo * h₂_lo) {u : X → ℝ}
    (hu : MemGenMusielakOrlicz (fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)) u μ) :
    MemGenMusielakOrlicz (fun x t ↦ (h₂ x)⁻¹ * |t| ^ (h₂ x)) (fun x ↦ |u x| ^ h₁ x) μ :=
  let ⟨hmeas, hle⟩ := rpow_eMusielakLuxemburgNorm_le hh₁_meas hh₂_meas hh₁_lo hh₁_bd hh₂_lo
    hh₂_bd hh₁₂ hu
  ⟨hmeas, hle.trans_lt ENNReal.ofReal_lt_top⟩

/-- **Variable-exponent power norm bound**:
`‖|u| ^ h₁‖_{L^B} ≤ max 1 h₁_hi ^ (1 / h₂_lo) * (‖u‖_{L^P} ^ h₁_lo + ‖u‖_{L^P} ^ h₁_hi)`. -/
theorem norm_rpow_le_add (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂)
    (hh₁_lo : 0 < h₁_lo) (hh₁_bd : ∀ x, h₁_lo ≤ h₁ x ∧ h₁ x ≤ h₁_hi)
    (hh₂_lo : 1 < h₂_lo) (hh₂_bd : ∀ x, h₂_lo ≤ h₂ x ∧ h₂ x ≤ h₂_hi)
    (hh₁₂ : 1 < h₁_lo * h₂_lo) {u : X → ℝ}
    (hu : MemGenMusielakOrlicz (fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)) u μ) :
    musielakLuxemburgNorm (fun x t ↦ (h₂ x)⁻¹ * |t| ^ (h₂ x)) (fun x ↦ |u x| ^ h₁ x) μ ≤
      (max 1 h₁_hi) ^ (1 / h₂_lo) *
        (musielakLuxemburgNorm (fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)) u μ ^ h₁_lo +
          musielakLuxemburgNorm (fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)) u μ ^ h₁_hi) := by
  let P : X → ℝ → ℝ := fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)
  obtain ⟨_, hle⟩ := rpow_eMusielakLuxemburgNorm_le hh₁_meas hh₂_meas hh₁_lo hh₁_bd hh₂_lo
    hh₂_bd hh₁₂ hu
  rw [musielakLuxemburgNorm_def]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq <| ENNReal.toReal_ofReal <|
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      (le_max_of_le_left (Real.rpow_nonneg (musielakLuxemburgNorm_nonneg _ _ _) _))).trans
    (mul_le_mul_of_nonneg_left (max_le
      (le_add_of_nonneg_right (Real.rpow_nonneg (musielakLuxemburgNorm_nonneg _ _ _) _))
      (le_add_of_nonneg_left (Real.rpow_nonneg (musielakLuxemburgNorm_nonneg _ _ _) _)))
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
end RpowBounds
end VariableExponentPower
end HolderAndScaling

/-! ### 5. Domain-authentic witnesses -/
section Witnesses
/-- Unconditional positive non-vacuity witness: `MusielakOrliczSpace ℝ Φ volume` is nontrivial. -/
instance nontrivial_musielakOrliczSpace_real {Φ : ℝ → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] :
    Nontrivial (MusielakOrliczSpace ℝ Φ (volume : Measure ℝ)) := by
  let S : ℕ → Set ℝ := fun k ↦ Set.Icc (-(k : ℝ)) (k : ℝ) ∩ {x : ℝ | Φ x 1 ≤ (k : ℝ) + 1}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    measurableSet_Icc.inter (measurableSet_le (hΦ.out.measurable_eval 1) measurable_const)
  have hS_fin : ∀ k, (volume : Measure ℝ) (S k) ≠ ∞ := fun k ↦
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono inter_subset_left)
  have hS_union : (⋃ k : ℕ, S k) = Set.univ := eq_univ_iff_forall.2 fun x ↦ by
    obtain ⟨k₁, hk₁⟩ := exists_nat_ge |x|; obtain ⟨k₂, hk₂⟩ := exists_nat_ge (Φ x 1)
    exact mem_iUnion.2 ⟨max k₁ k₂, ⟨⟨by linarith [(neg_le_abs x).trans hk₁,
      (by exact_mod_cast le_max_left k₁ k₂ : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ))],
      (le_abs_self x).trans (hk₁.trans (by exact_mod_cast le_max_left k₁ k₂))⟩,
      hk₂.trans ((by exact_mod_cast le_max_right k₁ k₂ : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ)).trans
        (le_add_of_nonneg_right zero_le_one))⟩⟩
  obtain ⟨k, hk0⟩ : ∃ k : ℕ, (volume : Measure ℝ) (S k) ≠ 0 := by
    by_contra hall; push Not at hall
    have huniv0 : (volume : Measure ℝ) (Set.univ : Set ℝ) = 0 := by
      rw [← hS_union, measure_iUnion_null hall]
    simp at huniv0
  refine ⟨⟨MusielakOrliczSpace.indicatorConstOfBdd (Φ := Φ) (μ := (volume : Measure ℝ))
    (hS_meas k) (hS_fin k) (1 : ℝ) ⟨(k : ℝ) + 1, fun x hx ↦ by simpa using hx.2⟩, 0,
    fun hu0 ↦ hk0 (measure_eq_zero_iff_ae_notMem.2 ?_)⟩⟩
  filter_upwards [(MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := Φ) (hS_meas k) (hS_fin k)
    1 _).symm.trans (MusielakOrliczSpace.eq_zero_iff_ae_eq_zero.1 hu0)] with x hx hmem
  simp [hmem] at hx

/-- Negative witness: under uniform scaling `(ℓ, m)` and `c ≤ Φ x 1`, `1 ∉ L^Φ(volume)`. -/
theorem not_memGenMusielakOrlicz_const_one_volume {Φ : ℝ → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {ℓ m c : ℝ} (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) (hc : 0 < c)
    (hΦ1 : ∀ x : ℝ, c ≤ Φ x 1) :
    ¬ MemGenMusielakOrlicz Φ (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) := by
  intro hmem
  let r : ℝ≥0 := (eMusielakLuxemburgNorm Φ (fun _ : ℝ ↦ (1 : ℝ)) volume).toNNReal + 1
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  have hint := (eMusielakLuxemburgNorm_le_coe_iff hΦ aestronglyMeasurable_const hr_pos).1 (by
    rw [← ENNReal.coe_toNNReal hmem.eMusielakLuxemburgNorm_lt_top.ne, ENNReal.coe_le_coe]
    exact le_add_of_nonneg_right zero_le_one)
  have hL_pos : 0 < simonenkoLower ℓ m (1 / (r : ℝ)) * c := mul_pos (by
    rw [simonenkoLower_def]
    exact lt_min (Real.rpow_pos_of_pos (div_pos zero_lt_one (NNReal.coe_pos.2 hr_pos)) _)
      (Real.rpow_pos_of_pos (div_pos zero_lt_one (NNReal.coe_pos.2 hr_pos)) _)) hc
  have hconst_le : ∫⁻ _ : ℝ, ENNReal.ofReal (simonenkoLower ℓ m (1 / (r : ℝ)) * c) ∂volume ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (Φ x (‖(1 : ℝ)‖ / (r : ℝ))) ∂volume := lintegral_mono fun x ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hs := (hasScalingBounds_iff.1 (hsc x (mem_univ x)) 1 zero_le_one (1 / (r : ℝ))
      (by positivity)).1
    rw [one_mul] at hs; rw [norm_one]
    exact (mul_le_mul_of_nonneg_left (hΦ1 x) (simonenkoLower_nonneg _ _ (by positivity))).trans hs
  rw [lintegral_const, Real.volume_univ,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 hL_pos).ne'] at hconst_le
  exact not_lt_of_ge (hconst_le.trans hint) ENNReal.one_lt_top
end Witnesses
end MeasureTheory
