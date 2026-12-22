module

public import PaperLib.InformationTheory.Renyi.Divergence

import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Data Processing, Tensorization, and Joint Convexity of Rényi Divergences
Data processing inequalities, product tensorization, and convexity/quasi-convexity for Hellinger
integrals $H_\alpha(\mu \Vert \nu)$ and extended-order Rényi divergences $D_\alpha(\mu \Vert \nu)$
($\alpha \in [0, \infty]$) on general measurable spaces.

## Main declarations
* `InformationTheory.hellingerIntegral_le_map`, `InformationTheory.hellingerIntegral_map_le`,
  `InformationTheory.renyiDiv_map_le`, `InformationTheory.renyiDiv_map_measurableEquiv`,
  `InformationTheory.renyiDiv_trim_le`, `InformationTheory.renyiDiv_compProd_left`,
  `InformationTheory.renyiDiv_comp_right_le`, `InformationTheory.exists_bool_renyiDiv_map_lt`:
  data processing, isometric dilations, and strict pushforward contraction on `Bool`.
* `InformationTheory.hellingerIntegral_prod_of_le_one`,
  `InformationTheory.hellingerIntegral_prod_of_one_lt`, `InformationTheory.renyiDiv_prod`:
  multiplicativity of Hellinger integrals and product additivity of Rényi divergences.
* `InformationTheory.add_hellingerIntegral_le_smul_add_smul`,
  `InformationTheory.hellingerIntegral_smul_add_smul_le`,
  `InformationTheory.renyiDiv_smul_add_smul_le`, `InformationTheory.renyiDiv_smul_add_smul_le_max`,
  `InformationTheory.exists_bool_renyiDiv_two_not_convex`: joint concavity/convexity, global
  quasi-convexity, and supercritical non-convexity at $\alpha = 2$.

## References

* Anay Aggarwal, *Resolution of a Conjecture on Shifted R'enyi Divergence*, arXiv:2608.07842
  (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section Helpers
private lemma isProbabilityMeasure_smul_add_smul {X : Type*} [MeasurableSpace X]
    (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) :=
  ⟨by simp [← ENNReal.ofReal_add ha hb, hab]⟩

private lemma renyiDiv_eq_of_lt_one {X : Type*} [MeasurableSpace X] {α : ℝ≥0∞}
    (h0 : α ≠ 0) (hlt1 : α < 1) (μ ν : Measure X) :
    renyiDiv α μ ν = ENNReal.ofReal (1 - α.toReal)⁻¹ *
      (-ENNReal.log (hellingerIntegral α.toReal μ ν)).toENNReal := by
  have htop : α ≠ ∞ := (hlt1.trans ENNReal.one_lt_top).ne; have hr₁ : α.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal htop (by simp)).2 hlt1
  rw [renyiDiv_of_ne h0 hlt1.ne htop,
    show ((α.toReal - 1)⁻¹ : ℝ) = -((1 - α.toReal)⁻¹ : ℝ) by rw [← inv_neg, neg_sub],
    EReal.coe_neg, neg_mul, ← mul_neg,
    EReal.toENNReal_mul (EReal.coe_nonneg.2 (inv_nonneg.2 (sub_nonneg.2 hr₁.le))),
    EReal.real_coe_toENNReal]
end Helpers

/-! ### Data processing inequality across extended orders -/

section DataProcessing
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
private lemma lintegral_rnDeriv_comp_map {μ ρ : Measure X} {ρ' : Measure Y} {g : X → Y}
    [SigmaFinite μ] [SigmaFinite ρ] [SigmaFinite ρ']
    (hμρ : μ ≪ ρ) (hμ'ρ' : μ.map g ≪ ρ') (hg : Measurable g) {h : Y → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, μ.rnDeriv ρ x * h (g x) ∂ρ = ∫⁻ y, (μ.map g).rnDeriv ρ' y * h y ∂ρ' :=
  (lintegral_rnDeriv_mul hμρ (f := fun x ↦ h (g x)) (hh.comp hg).aemeasurable).trans
    ((lintegral_map hh hg).symm.trans (lintegral_rnDeriv_mul hμ'ρ' hh.aemeasurable).symm)

private lemma ae_rnDeriv_eq_zero_of_map_eq_zero {μ ρ : Measure X} {ρ' : Measure Y} {g : X → Y}
    [SigmaFinite μ] [SigmaFinite ρ] [SigmaFinite ρ']
    (hμρ : μ ≪ ρ) (hμ'ρ' : μ.map g ≪ ρ') (hg : Measurable g) :
    ∀ᵐ x ∂ρ, (μ.map g).rnDeriv ρ' (g x) = 0 → μ.rnDeriv ρ x = 0 := by
  let Z : Set Y := {y | (μ.map g).rnDeriv ρ' y = 0}; have hZ : MeasurableSet Z :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const
  have hint : ∫⁻ x, μ.rnDeriv ρ x * Z.indicator (fun _ ↦ 1) (g x) ∂ρ = 0 := by
    rw [lintegral_rnDeriv_comp_map hμρ hμ'ρ' hg (measurable_const.indicator hZ)]
    refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero; by_cases hy : y ∈ Z
    · rw [indicator_of_mem hy, show (μ.map g).rnDeriv ρ' y = 0 from hy, zero_mul]
    · rw [indicator_of_notMem hy, mul_zero]
  have hm_ind : Measurable fun x ↦ μ.rnDeriv ρ x * Z.indicator (fun _ ↦ 1) (g x) :=
    (Measure.measurable_rnDeriv _ _).mul ((measurable_const.indicator hZ).comp hg)
  rw [lintegral_eq_zero_iff hm_ind] at hint; filter_upwards [hint] with x hx hgx
  have hx' : μ.rnDeriv ρ x * Z.indicator (fun _ ↦ 1) (g x) = 0 := hx
  rwa [indicator_of_mem hgx, mul_one] at hx'

private lemma ae_rnDeriv_map_ne_top (μ : Measure X) {ρ : Measure X} {ρ' : Measure Y} {g : X → Y}
    [SigmaFinite (μ.map g)] (hρ_map : ρ.map g = ρ') (hg : Measurable g) :
    ∀ᵐ x ∂ρ, (μ.map g).rnDeriv ρ' (g x) ≠ ∞ := by
  have htop_set : MeasurableSet {y : Y | ¬ (μ.map g).rnDeriv ρ' y ≠ ∞} := by
    simpa [Classical.not_not] using
      measurableSet_eq_fun (Measure.measurable_rnDeriv (μ.map g) ρ') (measurable_const (a := ∞))
  rw [ae_iff]; change ρ (g ⁻¹' {y : Y | ¬ (μ.map g).rnDeriv ρ' y ≠ ∞}) = 0
  rw [← Measure.map_apply hg htop_set, hρ_map]; exact ae_iff.1 (Measure.rnDeriv_ne_top (μ.map g) ρ')

private lemma hellingerIntegral_zero_le_map {μ ν : Measure X} {g : X → Y}
    [SigmaFinite μ] [SigmaFinite (ν.map g)]
    (hg : Measurable g) : hellingerIntegral 0 μ ν ≤ hellingerIntegral 0 (μ.map g) (ν.map g) := by
  rw [hellingerIntegral_zero, hellingerIntegral_zero]
  let ZY : Set Y := {y | (μ.map g).rnDeriv (ν.map g) y = 0}; have hZY : MeasurableSet ZY :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const
  obtain ⟨T, hT, hμT, hνTc⟩ := Measure.mutuallySingular_singularPart (μ.map g) (ν.map g)
  have hwd_zero : (ν.map g).withDensity ((μ.map g).rnDeriv (ν.map g)) ZY = 0 := by
    rw [withDensity_apply _ hZY, setLIntegral_eq_zero_iff hZY (Measure.measurable_rnDeriv _ _)]
    exact Filter.Eventually.of_forall fun _ hy ↦ hy
  have hμ_zero : μ (g ⁻¹' (ZY ∩ T)) = 0 := by
    rw [← Measure.map_apply hg (hZY.inter hT)]
    conv_lhs => rw [(μ.map g).haveLebesgueDecomposition_add (ν.map g)]
    rw [_root_.add_apply, add_eq_zero]
    exact ⟨measure_mono_null inter_subset_right hμT, measure_mono_null inter_subset_left hwd_zero⟩
  rw [Measure.map_apply hg (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _))]
  refine measure_mono_ae ?_
  filter_upwards [Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := ν) hμ_zero,
    ae_iff.2 (show ν {x | ¬ g x ∈ T} = 0 from (Measure.map_apply hg hT.compl).symm.trans hνTc)]
    with x hx_zero hx_mem hx_pos
  exact pos_iff_ne_zero.2 fun hgy ↦ (show 0 < μ.rnDeriv ν x from hx_pos).ne' (hx_zero ⟨hgy, hx_mem⟩)

private lemma hellingerIntegral_one_le_map {μ ν : Measure X} {g : X → Y}
    [SigmaFinite μ] [SigmaFinite (ν.map g)]
    (hg : Measurable g) : hellingerIntegral 1 μ ν ≤ hellingerIntegral 1 (μ.map g) (ν.map g) := by
  rw [hellingerIntegral_one, hellingerIntegral_one]; let μ_ac := ν.withDensity (μ.rnDeriv ν)
  obtain ⟨T, hT, hμT, hνTc⟩ := Measure.mutuallySingular_singularPart (μ.map g) (ν.map g)
  have hac_compl : (μ_ac.map g) Tᶜ = 0 := ((withDensity_absolutelyContinuous ν _).map hg) hνTc
  calc ∫⁻ x, μ.rnDeriv ν x ∂ν = (μ_ac.map g) Set.univ := by
        rw [Measure.map_apply hg .univ, preimage_univ, withDensity_apply _ .univ, setLIntegral_univ]
    _ = (μ_ac.map g) T := by
        rw [← measure_add_measure_compl (μ := μ_ac.map g) hT, hac_compl, add_zero]
    _ ≤ (ν.map g).withDensity ((μ.map g).rnDeriv (ν.map g)) T := by
        refine (Measure.map_mono (Measure.withDensity_rnDeriv_le μ ν) hg T).trans_eq ?_
        conv_lhs => rw [(μ.map g).haveLebesgueDecomposition_add (ν.map g)]
        rw [_root_.add_apply, hμT, zero_add]
    _ ≤ ∫⁻ y, (μ.map g).rnDeriv (ν.map g) y ∂(ν.map g) := by
        rw [← setLIntegral_univ, ← withDensity_apply _ .univ]; exact measure_mono (subset_univ _)

private lemma mul_div_inv_rpow_le {a b : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) (ha0 : a ≠ 0) (hatop : a ≠ ∞) :
    a * (b * a⁻¹) ^ p ≤ a ^ (1 - p) * b ^ p := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
    show a * (b ^ p * a ^ (-p)) = (a ^ (1 : ℝ) * a ^ (-p)) * b ^ p by rw [ENNReal.rpow_one]; ring,
    ← ENNReal.rpow_add _ _ ha0 hatop, sub_eq_add_neg]

/-- **Pushforward monotonicity of Hellinger integrals ($0 \le \alpha \le 1$)**: for $\sigma$-finite
$\mu, \nu$ with $\sigma$-finite pushforwards under measurable $g : X \to Y$,
$H_\alpha(\mu \Vert \nu) \le H_\alpha(g_* \mu \Vert g_* \nu)$. -/
theorem hellingerIntegral_le_map {μ ν : Measure X} {g : X → Y}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite (μ.map g)] [SigmaFinite (ν.map g)]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hg : Measurable g) :
    hellingerIntegral α μ ν ≤ hellingerIntegral α (μ.map g) (ν.map g) := by
  rcases hα₀.eq_or_lt with rfl | hα₀; · exact hellingerIntegral_zero_le_map hg
  rcases hα₁.eq_or_lt with rfl | hα₁; · exact hellingerIntegral_one_le_map hg
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  let ρ := μ + ν; let ρ' := μ.map g + ν.map g; have hρ_map : ρ.map g = ρ' := Measure.map_add μ ν hg
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hμ'ρ' : μ.map g ≪ ρ' := hρ_map ▸ hμρ.map hg; have hν'ρ' : ν.map g ≪ ρ' := hρ_map ▸ hνρ.map hg
  let u' := (μ.map g).rnDeriv ρ'; let v' := (ν.map g).rnDeriv ρ'
  let SY : Set Y := {y | u' y ≠ 0 ∧ u' y ≠ ∞ ∧ v' y ≠ 0 ∧ v' y ≠ ∞}
  have hmu : Measurable u' := Measure.measurable_rnDeriv _ _
  have hmv : Measurable v' := Measure.measurable_rnDeriv _ _
  have hSY : MeasurableSet SY := (measurableSet_eq_fun hmu (measurable_const (a := 0))).compl.inter
    ((measurableSet_eq_fun hmu (measurable_const (a := ∞))).compl.inter
      ((measurableSet_eq_fun hmv (measurable_const (a := 0))).compl.inter
        (measurableSet_eq_fun hmv (measurable_const (a := ∞))).compl))
  let φ : Y → ℝ≥0∞ := SY.indicator fun y ↦ (v' y * (u' y)⁻¹) ^ (1 - α)
  let ψ : Y → ℝ≥0∞ := SY.indicator fun y ↦ (u' y * (v' y)⁻¹) ^ α
  have hφ_meas : Measurable φ := ((hmv.mul hmu.inv).pow_const (1 - α)).indicator hSY
  have hψ_meas : Measurable ψ := ((hmu.mul hmv.inv).pow_const α).indicator hSY
  let w₁ : ℝ≥0 := ⟨α, hα₀.le⟩; let w₂ : ℝ≥0 := ⟨1 - α, h1α.le⟩
  have hw : w₁ + w₂ = 1 := NNReal.eq (add_sub_cancel α 1)
  have hpt : ∀ᵐ x ∂ρ, μ.rnDeriv ρ x ^ α * ν.rnDeriv ρ x ^ (1 - α) ≤
      ↑w₁ * (μ.rnDeriv ρ x * φ (g x)) + ↑w₂ * (ν.rnDeriv ρ x * ψ (g x)) := by
    filter_upwards [ae_rnDeriv_eq_zero_of_map_eq_zero hμρ hμ'ρ' hg,
      ae_rnDeriv_eq_zero_of_map_eq_zero hνρ hν'ρ' hg, ae_rnDeriv_map_ne_top μ hρ_map hg,
      ae_rnDeriv_map_ne_top ν hρ_map hg] with x hux hvx hux_top hvx_top
    rcases eq_or_ne (u' (g x)) 0 with hu0 | hu0; · simp [hux hu0, ENNReal.zero_rpow_of_pos hα₀]
    rcases eq_or_ne (v' (g x)) 0 with hv0 | hv0; · simp [hvx hv0, ENNReal.zero_rpow_of_pos h1α]
    have hmem : g x ∈ SY := ⟨hu0, hux_top, hv0, hvx_top⟩
    have hprod_one : φ (g x) ^ α * ψ (g x) ^ (1 - α) = 1 := by
      dsimp [φ, ψ]; rw [indicator_of_mem hmem, indicator_of_mem hmem, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_comm (1 - α) α,
        ← ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg hα₀.le h1α.le),
        show v' (g x) * (u' (g x))⁻¹ * (u' (g x) * (v' (g x))⁻¹) =
          (v' (g x) * (v' (g x))⁻¹) * ((u' (g x))⁻¹ * u' (g x)) by ring,
        ENNReal.mul_inv_cancel hv0 hvx_top, ENNReal.inv_mul_cancel hu0 hux_top, mul_one,
        ENNReal.one_rpow]
    refine (le_of_eq ?_).trans (ENNReal.geom_mean_le_arith_mean2_weighted w₁ w₂ _ _ hw)
    change _ = (μ.rnDeriv ρ x * φ (g x)) ^ α * (ν.rnDeriv ρ x * ψ (g x)) ^ (1 - α)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ENNReal.mul_rpow_of_nonneg _ _ h1α.le,
      show μ.rnDeriv ρ x ^ α * φ (g x) ^ α * (ν.rnDeriv ρ x ^ (1 - α) * ψ (g x) ^ (1 - α)) =
        (μ.rnDeriv ρ x ^ α * ν.rnDeriv ρ x ^ (1 - α)) * (φ (g x) ^ α * ψ (g x) ^ (1 - α)) by ring,
      hprod_one, mul_one]
  have hφ_le : ∀ y : Y, u' y * φ y ≤ u' y ^ α * v' y ^ (1 - α) := fun y ↦ by
    by_cases hy : y ∈ SY; swap; · simp [φ, indicator_of_notMem hy]
    dsimp [φ]; rw [indicator_of_mem hy]
    simpa [sub_sub_cancel] using mul_div_inv_rpow_le h1α.le hy.1 hy.2.1
  have hψ_le : ∀ y : Y, v' y * ψ y ≤ u' y ^ α * v' y ^ (1 - α) := fun y ↦ by
    by_cases hy : y ∈ SY; swap; · simp [ψ, indicator_of_notMem hy]
    dsimp [ψ]; rw [indicator_of_mem hy, mul_comm (u' y ^ α)]
    exact mul_div_inv_rpow_le hα₀.le hy.2.2.1 hy.2.2.2
  have hmeas_uφ : Measurable fun x ↦ μ.rnDeriv ρ x * φ (g x) :=
    (Measure.measurable_rnDeriv _ _).mul (hφ_meas.comp hg)
  have hmeas_vψ : Measurable fun x ↦ ν.rnDeriv ρ x * ψ (g x) :=
    (Measure.measurable_rnDeriv _ _).mul (hψ_meas.comp hg)
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hνρ hα₀ hα₁,
    hellingerIntegral_eq_lintegral_rnDeriv_mul hν'ρ' hα₀ hα₁]
  refine (lintegral_mono_ae hpt).trans ?_; rw [lintegral_add_left (hmeas_uφ.const_mul _),
    lintegral_const_mul _ hmeas_uφ,
    lintegral_const_mul _ hmeas_vψ, lintegral_rnDeriv_comp_map hμρ hμ'ρ' hg hφ_meas,
    lintegral_rnDeriv_comp_map hνρ hν'ρ' hg hψ_meas]
  exact (add_le_add (mul_le_mul_right (lintegral_mono hφ_le) _)
    (mul_le_mul_right (lintegral_mono hψ_le) _)).trans_eq
      (by rw [← add_mul, ← ENNReal.coe_add, hw, ENNReal.coe_one, one_mul])

private lemma ennreal_mul_rpow_sub_one_le {α : ℝ} (hα : 1 < α) (t s : ℝ≥0∞) :
    ENNReal.ofReal α * (t * s ^ (α - 1)) ≤ t ^ α + ENNReal.ofReal (α - 1) * s ^ α := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; let w₁ : ℝ≥0 := ⟨α⁻¹, inv_nonneg.2 hα₀.le⟩
  let w₂ : ℝ≥0 := ⟨1 - α⁻¹, sub_nonneg.2 (inv_le_one_of_one_le₀ hα.le)⟩
  have hgm := ENNReal.geom_mean_le_arith_mean2_weighted w₁ w₂ (t ^ α) (s ^ α)
    (NNReal.eq (add_sub_cancel α⁻¹ 1))
  have hlhs : (t ^ α) ^ (w₁ : ℝ) * (s ^ α) ^ (w₂ : ℝ) = t * s ^ (α - 1) := by
    change (t ^ α) ^ α⁻¹ * (s ^ α) ^ (1 - α⁻¹) = _
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
      mul_sub, mul_one, mul_inv_cancel₀ hα₀.ne']
  rw [hlhs] at hgm; have hw₁ : (w₁ : ℝ≥0∞) = ENNReal.ofReal α⁻¹ :=
    (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.2 hα₀.le)).symm
  have hw₂ : (w₂ : ℝ≥0∞) = ENNReal.ofReal (1 - α⁻¹) :=
    (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 (inv_le_one_of_one_le₀ hα.le))).symm
  refine (mul_le_mul_right hgm _).trans_eq ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, hw₁, hw₂, ← ENNReal.ofReal_mul hα₀.le,
    mul_inv_cancel₀ hα₀.ne', ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hα₀.le,
    mul_sub, mul_one, mul_inv_cancel₀ hα₀.ne']

/-- **Pushforward monotonicity of Hellinger integrals ($\alpha > 1$)**: for finite $\mu, \nu$,
real order $\alpha > 1$, and measurable $g : X \to Y$,
$H_\alpha(g_* \mu \Vert g_* \nu) \le H_\alpha(\mu \Vert \nu)$. -/
theorem hellingerIntegral_map_le {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {α : ℝ} (hα : 1 < α) {g : X → Y} (hg : Measurable g) :
    hellingerIntegral α (μ.map g) (ν.map g) ≤ hellingerIntegral α μ ν := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.2 hα
  by_cases hμν : μ ≪ ν; swap; · rw [hellingerIntegral_of_one_lt_of_not_ac hα hμν]; exact le_top
  have hμν_map : μ.map g ≪ ν.map g := hμν.map hg
  rw [hellingerIntegral_of_one_lt_of_ac hα hμν_map, hellingerIntegral_of_one_lt_of_ac hα hμν]
  let Yn : ℕ → Set Y := fun n ↦ {y | (μ.map g).rnDeriv (ν.map g) y ≤ n}
  have hYn : ∀ n : ℕ, MeasurableSet (Yn n) := fun n ↦
    measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const
  let F : ℕ → Y → ℝ≥0∞ := fun n y ↦ (Yn n).indicator (fun y ↦ (μ.map g).rnDeriv (ν.map g) y ^ α) y
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦
    ((Measure.measurable_rnDeriv _ _).pow_const α).indicator (hYn n)
  have hF_mono : Monotone F := fun m n hmn y ↦ indicator_le_indicator_of_subset
    (fun z hz ↦ le_trans (show (μ.map g).rnDeriv (ν.map g) z ≤ m from hz) (Nat.cast_le.2 hmn))
    (fun _ ↦ zero_le) y
  have hIn_bound : ∀ n : ℕ, ∫⁻ y, F n y ∂(ν.map g) ≤ ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν := fun n ↦ by
    set In := ∫⁻ y, F n y ∂(ν.map g); have hIn_lt_top : In < ∞ := by
      refine (lintegral_mono (g := fun _ ↦ (n : ℝ≥0∞) ^ α) fun y ↦ ?_).trans_lt ?_
      · dsimp [F]; by_cases hy : y ∈ Yn n; swap; · simp [indicator_of_notMem hy]
        rw [indicator_of_mem hy]; exact ENNReal.rpow_le_rpow hy hα₀.le
      · rw [lintegral_const]; exact ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hα₀.le (ENNReal.natCast_ne_top n)) (measure_lt_top _ _)
    let h_ind : Y → ℝ≥0∞ := (Yn n).indicator fun y ↦ (μ.map g).rnDeriv (ν.map g) y ^ (α - 1)
    have hh_meas : Measurable h_ind :=
      ((Measure.measurable_rnDeriv _ _).pow_const (α - 1)).indicator (hYn n)
    have hcross : ∫⁻ x, μ.rnDeriv ν x * h_ind (g x) ∂ν = In := by
      rw [lintegral_rnDeriv_comp_map hμν hμν_map hg hh_meas]; refine lintegral_congr fun y ↦ ?_
      dsimp [h_ind, F]; by_cases hy : y ∈ Yn n
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        rcases eq_or_ne ((μ.map g).rnDeriv (ν.map g) y) 0 with hy0 | hy0
        · simp [hy0, ENNReal.zero_rpow_of_pos hα1, ENNReal.zero_rpow_of_pos hα₀]
        · nth_rw 1 [← ENNReal.rpow_one ((μ.map g).rnDeriv (ν.map g) y)]
          rw [← ENNReal.rpow_add _ _ hy0 (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hy),
            add_sub_cancel]
      · simp [indicator_of_notMem hy]
    have hpt : ∀ x : X, ENNReal.ofReal α * (μ.rnDeriv ν x * h_ind (g x)) ≤
        μ.rnDeriv ν x ^ α + ENNReal.ofReal (α - 1) * F n (g x) := fun x ↦ by
      dsimp [h_ind, F]; by_cases hx : g x ∈ Yn n; swap; · simp [indicator_of_notMem hx]
      rw [indicator_of_mem hx, indicator_of_mem hx]
      exact ennreal_mul_rpow_sub_one_le hα (μ.rnDeriv ν x) ((μ.map g).rnDeriv (ν.map g) (g x))
    have hmeas_fh : Measurable fun x ↦ μ.rnDeriv ν x * h_ind (g x) :=
      (Measure.measurable_rnDeriv _ _).mul (hh_meas.comp hg)
    have hmeas_Fg : Measurable fun x ↦ F n (g x) := (hF_meas n).comp hg
    have hint_le : In + ENNReal.ofReal (α - 1) * In ≤
        (∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) + ENNReal.ofReal (α - 1) * In := by
      calc In + ENNReal.ofReal (α - 1) * In
          = ∫⁻ x, ENNReal.ofReal α * (μ.rnDeriv ν x * h_ind (g x)) ∂ν := by
            conv_rhs => rw [lintegral_const_mul _ hmeas_fh, hcross, show α = 1 + (α - 1) by ring]
            rw [ENNReal.ofReal_add zero_le_one hα1.le, ENNReal.ofReal_one, add_mul, one_mul]
        _ ≤ ∫⁻ x, (μ.rnDeriv ν x ^ α + ENNReal.ofReal (α - 1) * F n (g x)) ∂ν := lintegral_mono hpt
        _ = (∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) + ENNReal.ofReal (α - 1) * In := by
            rw [lintegral_add_left ((Measure.measurable_rnDeriv _ _).pow_const α),
              lintegral_const_mul _ hmeas_Fg, ← lintegral_map (hF_meas n) hg]
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIn_lt_top.ne)).1 hint_le
  have hae_sup : (fun y ↦ ⨆ n : ℕ, F n y) =ᵐ[ν.map g]
      fun y ↦ (μ.map g).rnDeriv (ν.map g) y ^ α := by
    filter_upwards [Measure.rnDeriv_ne_top (μ.map g) (ν.map g)] with y hy
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · dsimp [F]; by_cases hyn : y ∈ Yn n; · rw [indicator_of_mem hyn]
      rw [indicator_of_notMem hyn]; exact zero_le
    · obtain ⟨n, hn⟩ := exists_nat_ge ((μ.map g).rnDeriv (ν.map g) y).toReal
      have hyn : y ∈ Yn n := by
        change (μ.map g).rnDeriv (ν.map g) y ≤ n; rw [← ENNReal.ofReal_toReal hy]
        exact (ENNReal.ofReal_le_ofReal hn).trans_eq (ENNReal.ofReal_natCast n)
      exact le_iSup_of_le n (by simp [F, indicator_of_mem hyn])
  rw [← lintegral_congr_ae hae_sup, lintegral_iSup hF_meas hF_mono]; exact iSup_le hIn_bound

private lemma maxDiv_map_le (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : X → Y} (hg : Measurable g) : maxDiv (μ.map g) (ν.map g) ≤ maxDiv μ ν := by
  rcases eq_or_ne (maxDiv μ ν) ∞ with htop | hfin; · rw [htop]; exact le_top
  rw [maxDiv_le_iff hfin, Measure.le_iff]
  have hdom := (maxDiv_le_iff hfin).1 (le_refl (maxDiv μ ν)); intro B hB
  rw [Measure.map_apply hg hB, _root_.smul_apply, Measure.map_apply hg hB, ← _root_.smul_apply]
  exact hdom (g ⁻¹' B)

/-- **Data processing inequality for extended-order Rényi divergence under measurable maps**: for
probability measures $\mu, \nu$, order $\alpha \in [0, \infty]$, and measurable $g : X \to Y$,
$D_\alpha(g_* \mu \Vert g_* \nu) \le D_\alpha(\mu \Vert \nu)$. -/
theorem renyiDiv_map_le {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (α : ℝ≥0∞) {g : X → Y} (hg : Measurable g) :
    renyiDiv α (μ.map g) (ν.map g) ≤ renyiDiv α μ ν := by
  by_cases h0 : α = 0
  · subst h0; rw [renyiDiv_zero, renyiDiv_zero]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2
      (ENNReal.log_monotone (hellingerIntegral_le_map le_rfl zero_le_one hg)))
  by_cases h1 : α = 1; · subst h1; rw [renyiDiv_one, renyiDiv_one]; exact klDiv_map_le μ ν hg
  by_cases htop : α = ∞; · subst htop; rw [renyiDiv_top, renyiDiv_top]; exact maxDiv_map_le μ ν hg
  rw [renyiDiv_of_ne h0 h1 htop, renyiDiv_of_ne h0 h1 htop]
  have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  rcases lt_or_gt_of_ne (fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)) with hlt | hgt
  · refine EReal.toENNReal_le_toENNReal ?_
    rw [mul_comm (((α.toReal - 1)⁻¹ : ℝ) : EReal), mul_comm (((α.toReal - 1)⁻¹ : ℝ) : EReal)]
    exact EReal.mul_le_mul_of_nonpos_right
      (ENNReal.log_monotone (hellingerIntegral_le_map hr₀.le hlt.le hg))
      (EReal.coe_nonpos.2 (inv_nonpos.2 (sub_nonpos.2 hlt.le)))
  · exact EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (hellingerIntegral_map_le hgt hg))
      (EReal.coe_nonneg.2 (inv_nonneg.2 (sub_nonneg.2 hgt.le))))

/-- **Invariance of Rényi divergence under measurable equivalences**: for probability measures
$\mu, \nu$, order $\alpha \in [0, \infty]$, and $e : X \simeq_m Y$,
$D_\alpha(e_* \mu \Vert e_* \nu) = D_\alpha(\mu \Vert \nu)$. -/
theorem renyiDiv_map_measurableEquiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (α : ℝ≥0∞) (e : X ≃ᵐ Y) :
    renyiDiv α (μ.map e) (ν.map e) = renyiDiv α μ ν := by
  apply le_antisymm (renyiDiv_map_le α e.measurable)
  let : IsProbabilityMeasure (μ.map e) := ⟨by simp [Measure.map_apply e.measurable .univ]⟩
  let : IsProbabilityMeasure (ν.map e) := ⟨by simp [Measure.map_apply e.measurable .univ]⟩
  simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
    renyiDiv_map_le (μ := μ.map e) (ν := ν.map e) α e.symm.measurable

private lemma hellingerIntegral_compProd_left {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : ℝ) (κ : Kernel X Y) [IsMarkovKernel κ] :
    hellingerIntegral r (μ ⊗ₘ κ) (ν ⊗ₘ κ) = hellingerIntegral r μ ν := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [hellingerIntegral_of_neg hr, hellingerIntegral_of_neg hr]
  · rw [hellingerIntegral_zero, hellingerIntegral_zero,
      measure_congr (t := Prod.fst ⁻¹' {x | 0 < μ.rnDeriv ν x})
        ((rnDeriv_measure_compProd_left μ ν κ).mono fun p hp ↦ by simp [hp]),
      ← Measure.map_apply measurable_fst
        (measurableSet_lt measurable_const (Measure.measurable_rnDeriv μ ν)),
      ← Measure.fst, Measure.fst_compProd]
  · have hl_eq : ∫⁻ p, (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ κ) p ^ r ∂(ν ⊗ₘ κ) = ∫⁻ x, μ.rnDeriv ν x ^ r ∂ν :=
      (lintegral_congr_ae ((rnDeriv_measure_compProd_left μ ν κ).mono fun p hp ↦ by
        dsimp; rw [hp])).trans ((Measure.lintegral_compProd
          (((Measure.measurable_rnDeriv μ ν).comp measurable_fst).pow_const r)).trans (by simp))
    rcases le_or_gt r 1 with hr1 | hr1
    · simp only [hellingerIntegral_of_pos_of_le_one hr hr1, hl_eq]
    · by_cases hμν : μ ≪ ν
      · rw [hellingerIntegral_of_one_lt_of_ac hr1
          (Measure.absolutelyContinuous_compProd_left_iff.2 hμν),
          hellingerIntegral_of_one_lt_of_ac hr1 hμν, hl_eq]
      · rw [hellingerIntegral_of_one_lt_of_not_ac hr1
          (mt Measure.absolutelyContinuous_compProd_left_iff.1 hμν),
          hellingerIntegral_of_one_lt_of_not_ac hr1 hμν]

/-- **Markov-kernel isometric dilation**: for probability measures $\mu, \nu$, Markov kernel
$\kappa$, and $\alpha \in [0, \infty]$,
$D_\alpha(\mu \otimes \kappa \Vert \nu \otimes \kappa) = D_\alpha(\mu \Vert \nu)$. -/
theorem renyiDiv_compProd_left {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (α : ℝ≥0∞) (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ κ) = renyiDiv α μ ν := by
  by_cases h0 : α = 0
  · subst h0; rw [renyiDiv_zero, renyiDiv_zero, hellingerIntegral_compProd_left 0 κ]
  by_cases h1 : α = 1; · subst h1; rw [renyiDiv_one, renyiDiv_one]; exact klDiv_compProd_left μ ν κ
  by_cases htop : α = ∞
  · subst htop; apply le_antisymm
    · rw [renyiDiv_top, renyiDiv_top]
      rcases eq_or_ne (maxDiv μ ν) ∞ with h_inf | hfin; · rw [h_inf]; exact le_top
      rw [maxDiv_le_iff hfin, Measure.le_iff]
      have hdom := (maxDiv_le_iff hfin).1 (le_refl (maxDiv μ ν)); intro E hE
      rw [Measure.compProd_apply hE, _root_.smul_apply, Measure.compProd_apply hE,
        ← lintegral_smul_measure]
      exact lintegral_mono' hdom le_rfl
    · conv_lhs => rw [← Measure.fst_compProd μ κ, ← Measure.fst_compProd ν κ,
        Measure.fst, Measure.fst]
      exact renyiDiv_map_le ∞ measurable_fst
  rw [renyiDiv_of_ne h0 h1 htop, renyiDiv_of_ne h0 h1 htop,
    hellingerIntegral_compProd_left α.toReal κ]

/-- **Data processing inequality for Markov channels**: for probability measures $\mu, \nu$, Markov
kernel $\kappa$, and $\alpha \in [0, \infty]$,
$D_\alpha(\kappa \circ \mu \Vert \kappa \circ \nu) \le D_\alpha(\mu \Vert \nu)$. -/
theorem renyiDiv_comp_right_le {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (α : ℝ≥0∞) (κ : Kernel X Y) [IsMarkovKernel κ] :
    renyiDiv α (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ renyiDiv α μ ν := by
  rw [← Measure.snd_compProd μ κ, ← Measure.snd_compProd ν κ, Measure.snd, Measure.snd]
  exact (renyiDiv_map_le α measurable_snd).trans_eq (renyiDiv_compProd_left α κ)
end DataProcessing

section Trim
/-- **Data processing inequality for sub-$\sigma$-algebra coarse-graining**: for probability
measures $\mu, \nu$ on $(X, m_X)$, sub-$\sigma$-algebra $m \le m_X$, and $\alpha \in [0, \infty]$,
$D_\alpha(\mu|_m \Vert \nu|_m) \le D_\alpha(\mu \Vert \nu)$. -/
theorem renyiDiv_trim_le {X : Type*} {m mX : MeasurableSpace X}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (α : ℝ≥0∞) (hm : m ≤ mX) : @renyiDiv X m α (μ.trim hm) (ν.trim hm) ≤ renyiDiv α μ ν :=
  (congrArg₂ (@renyiDiv X m α) (@trim_eq_map X m mX μ hm) (@trim_eq_map X m mX ν hm)).trans_le
    (@renyiDiv_map_le X X mX m μ ν _ _ α id (measurable_id'' hm))
end Trim

/-! ### Multiplicativity of Hellinger integrals and product tensorization -/

section Tensorization
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
private lemma rnDeriv_prod (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [SigmaFinite μ₁] [SigmaFinite ν₁] [SigmaFinite μ₂] [SigmaFinite ν₂] :
    (μ₁.prod μ₂).rnDeriv (ν₁.prod ν₂) =ᵐ[ν₁.prod ν₂]
      fun p ↦ μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2 := by
  let μ₁s := μ₁.singularPart ν₁; let μ₁ac := ν₁.withDensity (μ₁.rnDeriv ν₁)
  let μ₂s := μ₂.singularPart ν₂; let μ₂ac := ν₂.withDensity (μ₂.rnDeriv ν₂)
  let : SigmaFinite μ₁s := Measure.sigmaFinite_of_le μ₁ (Measure.singularPart_le μ₁ ν₁)
  let : SigmaFinite μ₁ac := Measure.sigmaFinite_of_le μ₁ (Measure.withDensity_rnDeriv_le μ₁ ν₁)
  let : SigmaFinite μ₂s := Measure.sigmaFinite_of_le μ₂ (Measure.singularPart_le μ₂ ν₂)
  let : SigmaFinite μ₂ac := Measure.sigmaFinite_of_le μ₂ (Measure.withDensity_rnDeriv_le μ₂ ν₂)
  have hprod_wd : μ₁ac.prod μ₂ac =
      (ν₁.prod ν₂).withDensity (fun p ↦ μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2) := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [withDensity_apply _ (hs.prod ht), ← lintegral_indicator (hs.prod ht)]
    have hind : (s ×ˢ t).indicator (fun p : X × Y ↦ μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2) =
        fun p : X × Y ↦ s.indicator (μ₁.rnDeriv ν₁) p.1 * t.indicator (μ₂.rnDeriv ν₂) p.2 := by
      ext ⟨x, y⟩; by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy]
    rw [hind, lintegral_prod_mul ((Measure.measurable_rnDeriv μ₁ ν₁).indicator hs).aemeasurable
      ((Measure.measurable_rnDeriv μ₂ ν₂).indicator ht).aemeasurable, lintegral_indicator hs,
      lintegral_indicator ht, ← withDensity_apply _ hs, ← withDensity_apply _ ht]
  obtain ⟨T₁, hT₁, hμ₁T₁, hν₁T₁c⟩ := Measure.mutuallySingular_singularPart μ₁ ν₁
  obtain ⟨T₂, hT₂, hμ₂T₂, hν₂T₂c⟩ := Measure.mutuallySingular_singularPart μ₂ ν₂
  have hsing₁ : μ₁s.prod μ₂ ⟂ₘ ν₁.prod ν₂ :=
    ⟨T₁ ×ˢ Set.univ, hT₁.prod MeasurableSet.univ, by rw [Measure.prod_prod, hμ₁T₁, zero_mul],
      by rw [show (T₁ ×ˢ (Set.univ : Set Y))ᶜ = T₁ᶜ ×ˢ Set.univ by ext ⟨x, y⟩; simp,
        Measure.prod_prod, hν₁T₁c, zero_mul]⟩
  have hsing₂ : μ₁ac.prod μ₂s ⟂ₘ ν₁.prod ν₂ :=
    ⟨Set.univ ×ˢ T₂, MeasurableSet.univ.prod hT₂, by rw [Measure.prod_prod, hμ₂T₂, mul_zero],
      by rw [show ((Set.univ : Set X) ×ˢ T₂)ᶜ = Set.univ ×ˢ T₂ᶜ by ext ⟨x, y⟩; simp,
        Measure.prod_prod, hν₂T₂c, mul_zero]⟩
  let σ := μ₁s.prod μ₂ + μ₁ac.prod μ₂s; have hdecomp : μ₁.prod μ₂ = σ + μ₁ac.prod μ₂ac := by
    calc μ₁.prod μ₂ = (μ₁s + μ₁ac).prod μ₂ := by
          conv_lhs => rw [μ₁.haveLebesgueDecomposition_add ν₁]
      _ = μ₁s.prod μ₂ + μ₁ac.prod (μ₂s + μ₂ac) := by
        rw [Measure.add_prod]; congr 2; exact μ₂.haveLebesgueDecomposition_add ν₂
      _ = σ + μ₁ac.prod μ₂ac := by rw [Measure.prod_add, add_assoc]
  have hσ_rn : σ.rnDeriv (ν₁.prod ν₂) =ᵐ[ν₁.prod ν₂] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular (hsing₁.add_left hsing₂) .rfl
  have hwd_rn : (μ₁ac.prod μ₂ac).rnDeriv (ν₁.prod ν₂) =ᵐ[ν₁.prod ν₂]
      fun p ↦ μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2 := by
    rw [hprod_wd]; exact Measure.rnDeriv_withDensity (ν₁.prod ν₂)
      (((Measure.measurable_rnDeriv μ₁ ν₁).comp measurable_fst).mul
        ((Measure.measurable_rnDeriv μ₂ ν₂).comp measurable_snd))
  rw [hdecomp]; filter_upwards [Measure.rnDeriv_add' σ (μ₁ac.prod μ₂ac) (ν₁.prod ν₂), hσ_rn, hwd_rn]
    with p hadd hp0 hpwd
  simp [hadd, hp0, hpwd]

/-- **Multiplicativity of Hellinger integrals on product spaces ($0 \le \alpha \le 1$)**: for
$\sigma$-finite $\mu_1, \nu_1$ on $X$ and $\mu_2, \nu_2$ on $Y$,
$H_\alpha(\mu_1 \times \mu_2 \Vert \nu_1 \times \nu_2) =
H_\alpha(\mu_1 \Vert \nu_1) H_\alpha(\mu_2 \Vert \nu_2)$ for $0 \le \alpha \le 1$. -/
theorem hellingerIntegral_prod_of_le_one {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [SigmaFinite μ₁] [SigmaFinite ν₁] [SigmaFinite μ₂] [SigmaFinite ν₂]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    hellingerIntegral α (μ₁.prod μ₂) (ν₁.prod ν₂) =
      hellingerIntegral α μ₁ ν₁ * hellingerIntegral α μ₂ ν₂ := by
  rcases hα₀.eq_or_lt with rfl | hα₀
  · rw [hellingerIntegral_zero, hellingerIntegral_zero, hellingerIntegral_zero,
      measure_congr (t := {x | 0 < μ₁.rnDeriv ν₁ x} ×ˢ {y | 0 < μ₂.rnDeriv ν₂ y})
        ((rnDeriv_prod μ₁ ν₁ μ₂ ν₂).mono fun p hp ↦ by simp [hp]), Measure.prod_prod]
  · rw [hellingerIntegral_of_pos_of_le_one hα₀ hα₁, hellingerIntegral_of_pos_of_le_one hα₀ hα₁,
      hellingerIntegral_of_pos_of_le_one hα₀ hα₁]
    exact (lintegral_congr_ae ((rnDeriv_prod μ₁ ν₁ μ₂ ν₂).mono fun p hp ↦ by
      rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le])).trans
      (lintegral_prod_mul ((Measure.measurable_rnDeriv μ₁ ν₁).pow_const α).aemeasurable
        ((Measure.measurable_rnDeriv μ₂ ν₂).pow_const α).aemeasurable)

private lemma hellingerIntegral_ne_zero_of_one_lt {Z : Type*} [MeasurableSpace Z]
    {μ ν : Measure Z} [SigmaFinite μ] [SigmaFinite ν] {α : ℝ} (hα : 1 < α) (hμ : μ ≠ 0) :
    hellingerIntegral α μ ν ≠ 0 := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; by_cases hμν : μ ≪ ν
  · rw [hellingerIntegral_of_one_lt_of_ac hα hμν]; intro h0
    rw [lintegral_eq_zero_iff ((Measure.measurable_rnDeriv μ ν).pow_const α)] at h0
    have hrn0 : μ.rnDeriv ν =ᵐ[ν] 0 := h0.mono fun x hx ↦ by
      simpa [ENNReal.rpow_eq_zero_iff, hα₀, not_lt.2 hα₀.le] using hx
    exact hμ (Measure.measure_univ_eq_zero.1
      ((Measure.lintegral_rnDeriv hμν).symm.trans ((lintegral_congr_ae hrn0).trans lintegral_zero)))
  · rw [hellingerIntegral_of_one_lt_of_not_ac hα hμν]; exact ENNReal.top_ne_zero

/-- **Multiplicativity of Hellinger integrals on product spaces ($\alpha > 1$)**: for nonzero
$\sigma$-finite $\mu_1 \ne 0$, $\mu_2 \ne 0$ and $\sigma$-finite $\nu_1, \nu_2$,
$H_\alpha(\mu_1 \times \mu_2 \Vert \nu_1 \times \nu_2) =
H_\alpha(\mu_1 \Vert \nu_1) H_\alpha(\mu_2 \Vert \nu_2)$ for $\alpha > 1$. -/
theorem hellingerIntegral_prod_of_one_lt {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [SigmaFinite μ₁] [SigmaFinite ν₁] [SigmaFinite μ₂] [SigmaFinite ν₂]
    {α : ℝ} (hα : 1 < α) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) :
    hellingerIntegral α (μ₁.prod μ₂) (ν₁.prod ν₂) =
      hellingerIntegral α μ₁ ν₁ * hellingerIntegral α μ₂ ν₂ := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; by_cases hac₁ : μ₁ ≪ ν₁
  · by_cases hac₂ : μ₂ ≪ ν₂
    · rw [hellingerIntegral_of_one_lt_of_ac hα (hac₁.prod hac₂),
        hellingerIntegral_of_one_lt_of_ac hα hac₁, hellingerIntegral_of_one_lt_of_ac hα hac₂]
      exact (lintegral_congr_ae ((rnDeriv_prod μ₁ ν₁ μ₂ ν₂).mono fun p hp ↦ by
        rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le])).trans
        (lintegral_prod_mul ((Measure.measurable_rnDeriv μ₁ ν₁).pow_const α).aemeasurable
          ((Measure.measurable_rnDeriv μ₂ ν₂).pow_const α).aemeasurable)
    · have hnac : ¬ μ₁.prod μ₂ ≪ ν₁.prod ν₂ := fun hprod ↦ hac₂ <|
        Measure.AbsolutelyContinuous.mk fun B _ hν₂B ↦ by
          have hμ0 := hprod (show (ν₁.prod ν₂) (Set.univ ×ˢ B) = 0 by
            rw [Measure.prod_prod, hν₂B, mul_zero])
          rw [Measure.prod_prod, mul_eq_zero] at hμ0
          exact hμ0.resolve_left (mt Measure.measure_univ_eq_zero.1 hμ₁)
      rw [hellingerIntegral_of_one_lt_of_not_ac hα hnac,
        hellingerIntegral_of_one_lt_of_not_ac hα hac₂,
        ENNReal.mul_top (hellingerIntegral_ne_zero_of_one_lt hα hμ₁)]
  · have hnac : ¬ μ₁.prod μ₂ ≪ ν₁.prod ν₂ := fun hprod ↦ hac₁ <|
      Measure.AbsolutelyContinuous.mk fun A _ hν₁A ↦ by
        have hμ0 := hprod (show (ν₁.prod ν₂) (A ×ˢ Set.univ) = 0 by
          rw [Measure.prod_prod, hν₁A, zero_mul])
        rw [Measure.prod_prod, mul_eq_zero] at hμ0
        exact hμ0.resolve_right (mt Measure.measure_univ_eq_zero.1 hμ₂)
    rw [hellingerIntegral_of_one_lt_of_not_ac hα hnac,
      hellingerIntegral_of_one_lt_of_not_ac hα hac₁,
      ENNReal.top_mul (hellingerIntegral_ne_zero_of_one_lt hα hμ₂)]

private lemma exists_set_exp_sub_mul_lt {Z : Type*} [MeasurableSpace Z]
    {μ' ν' : Measure Z} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (h0 : maxDiv μ' ν' ≠ 0) (htop : maxDiv μ' ν' ≠ ∞)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ (maxDiv μ' ν').toReal / 2) :
    ∃ S : Set Z, ENNReal.ofReal (Real.exp ((maxDiv μ' ν').toReal - δ)) * ν' S < μ' S := by
  have ht : 0 < (maxDiv μ' ν').toReal := ENNReal.toReal_pos h0 htop
  have hnot_dom : ¬ μ' ≤ ENNReal.ofReal (Real.exp ((maxDiv μ' ν').toReal - δ)) • ν' := by
    rw [← maxDiv_le_ofReal_iff (by linarith)]; refine not_le_of_gt ?_
    have hlt := (ENNReal.ofReal_lt_ofReal_iff ht).2 (sub_lt_self _ hδ_pos)
    rwa [ENNReal.ofReal_toReal htop] at hlt
  rw [Measure.le_iff] at hnot_dom; push Not at hnot_dom
  obtain ⟨S, _, hS⟩ := hnot_dom; exact ⟨S, by simpa [_root_.smul_apply, smul_eq_mul] using hS⟩

private lemma maxDiv_prod {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    maxDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = maxDiv μ₁ ν₁ + maxDiv μ₂ ν₂ := by
  set d₁ := maxDiv μ₁ ν₁; set d₂ := maxDiv μ₂ ν₂; set d := maxDiv (μ₁.prod μ₂) (ν₁.prod ν₂)
  apply le_antisymm
  · by_cases hd₁ : d₁ = ∞; · simp [hd₁]
    by_cases hd₂ : d₂ = ∞; · simp [hd₂]
    rw [← ENNReal.ofReal_toReal hd₁, ← ENNReal.ofReal_toReal hd₂,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      maxDiv_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), Measure.le_iff]
    have hdom₁ := (maxDiv_le_ofReal_iff ENNReal.toReal_nonneg).1
      (show maxDiv μ₁ ν₁ ≤ _ by rw [ENNReal.ofReal_toReal hd₁])
    have hdom₂ := (maxDiv_le_ofReal_iff ENNReal.toReal_nonneg).1
      (show maxDiv μ₂ ν₂ ≤ _ by rw [ENNReal.ofReal_toReal hd₂])
    intro E hE; calc (μ₁.prod μ₂) E = ∫⁻ x, μ₂ (Prod.mk x ⁻¹' E) ∂μ₁ := Measure.prod_apply hE
      _ ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp d₂.toReal) • ν₂) (Prod.mk x ⁻¹' E)
            ∂(ENNReal.ofReal (Real.exp d₁.toReal) • ν₁) := lintegral_mono' hdom₁ fun _ ↦ hdom₂ _
      _ = (ENNReal.ofReal (Real.exp (d₁.toReal + d₂.toReal)) • (ν₁.prod ν₂)) E := by
          simp only [lintegral_smul_measure, _root_.smul_apply, smul_eq_mul,
            lintegral_const_mul _ (measurable_measure_prodMk_left hE), Measure.prod_apply hE,
            Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]; ring
  · rcases eq_or_ne d ∞ with hd | hd; · rw [hd]; exact le_top
    have hdom : μ₁.prod μ₂ ≤ ENNReal.ofReal (Real.exp d.toReal) • (ν₁.prod ν₂) :=
      (maxDiv_le_ofReal_iff ENNReal.toReal_nonneg).1 (by simp [d, ENNReal.ofReal_toReal hd])
    have hd₁_le : d₁ ≤ d := by
      simpa [Measure.map_fst_prod] using maxDiv_map_le (μ₁.prod μ₂) (ν₁.prod ν₂) measurable_fst
    have hd₂_le : d₂ ≤ d := by
      simpa [Measure.map_snd_prod] using maxDiv_map_le (μ₁.prod μ₂) (ν₁.prod ν₂) measurable_snd
    rcases eq_or_ne d₁ 0 with hd₁0 | hd₁0; · rw [hd₁0, zero_add]; exact hd₂_le
    rcases eq_or_ne d₂ 0 with hd₂0 | hd₂0; · rw [hd₂0, add_zero]; exact hd₁_le
    have hd₁_top : d₁ ≠ ∞ := (hd₁_le.trans_lt (lt_top_iff_ne_top.2 hd)).ne
    have hd₂_top : d₂ ≠ ∞ := (hd₂_le.trans_lt (lt_top_iff_ne_top.2 hd)).ne
    rw [← ENNReal.ofReal_toReal hd₁_top, ← ENNReal.ofReal_toReal hd₂_top,
      ← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_; by_contra hnot
    have ht₁ : 0 < d₁.toReal := ENNReal.toReal_pos hd₁0 hd₁_top
    have ht₂ : 0 < d₂.toReal := ENNReal.toReal_pos hd₂0 hd₂_top
    let δ : ℝ := min (min (d₁.toReal / 2) (d₂.toReal / 2)) ((d₁.toReal + d₂.toReal - d.toReal) / 3)
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
    obtain ⟨A, hA⟩ := exists_set_exp_sub_mul_lt hd₁0 hd₁_top hδ_pos
      ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨B, hB⟩ := exists_set_exp_sub_mul_lt hd₂0 hd₂_top hδ_pos
      ((min_le_left _ _).trans (min_le_right _ _))
    have hrect := hdom (A ×ˢ B)
    simp only [_root_.smul_apply, smul_eq_mul, Measure.prod_prod] at hrect
    have hprod_lt := (ENNReal.mul_lt_mul hA hB).trans_le hrect
    rw [show (ENNReal.ofReal (Real.exp (d₁.toReal - δ)) * ν₁ A) *
        (ENNReal.ofReal (Real.exp (d₂.toReal - δ)) * ν₂ B) =
        ENNReal.ofReal (Real.exp (d₁.toReal + d₂.toReal - 2 * δ)) * (ν₁ A * ν₂ B) by
      rw [show Real.exp (d₁.toReal + d₂.toReal - 2 * δ) =
        Real.exp (d₁.toReal - δ) * Real.exp (d₂.toReal - δ) by rw [← Real.exp_add]; congr 1; ring,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]; ring] at hprod_lt
    have hexp_lt : ENNReal.ofReal (Real.exp (d₁.toReal + d₂.toReal - 2 * δ)) <
        ENNReal.ofReal (Real.exp d.toReal) :=
      lt_of_not_ge fun hge ↦ not_lt_of_ge (mul_le_mul_of_nonneg_right hge zero_le) hprod_lt
    have hreal_lt := Real.exp_lt_exp.1 ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).1 hexp_lt)
    have hδ_le : δ ≤ (d₁.toReal + d₂.toReal - d.toReal) / 3 := min_le_right _ _; linarith

/-- **Additivity of extended-order Rényi divergence on product probability measures**: for
probability measures $\mu_1, \nu_1$ on $X$, $\mu_2, \nu_2$ on $Y$, and $\alpha \in [0, \infty]$,
$D_\alpha(\mu_1 \times \mu_2 \Vert \nu_1 \times \nu_2) =
D_\alpha(\mu_1 \Vert \nu_1) + D_\alpha(\mu_2 \Vert \nu_2)$. -/
theorem renyiDiv_prod {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] (α : ℝ≥0∞) :
    renyiDiv α (μ₁.prod μ₂) (ν₁.prod ν₂) = renyiDiv α μ₁ ν₁ + renyiDiv α μ₂ ν₂ := by
  by_cases h0 : α = 0
  · subst h0; rw [renyiDiv_zero, renyiDiv_zero, renyiDiv_zero,
      hellingerIntegral_prod_of_le_one le_rfl zero_le_one, ENNReal.log_mul_add]
    have hL₁ := ENNReal.log_le_zero_iff.2 (hellingerIntegral_le_one (μ := μ₁) (ν := ν₁) zero_le_one)
    have hL₂ := ENNReal.log_le_zero_iff.2 (hellingerIntegral_le_one (μ := μ₂) (ν := ν₂) zero_le_one)
    rw [EReal.neg_add (.inr (ne_top_of_le_ne_top EReal.zero_ne_top hL₂))
        (.inl (ne_top_of_le_ne_top EReal.zero_ne_top hL₁)), sub_eq_add_neg,
      EReal.toENNReal_add (EReal.neg_nonneg.2 hL₁) (EReal.neg_nonneg.2 hL₂)]
  by_cases h1 : α = 1; · subst h1; simp [renyiDiv_one, TauCeti.klDiv_prod_prod]
  by_cases htop : α = ∞; · subst htop; simp [renyiDiv_top, maxDiv_prod]
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
    have hr₁ : α.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal htop (by simp)).2 hlt1
    have hL₁ := ENNReal.log_le_zero_iff.2 (hellingerIntegral_le_one (μ := μ₁) (ν := ν₁) hr₁.le)
    have hL₂ := ENNReal.log_le_zero_iff.2 (hellingerIntegral_le_one (μ := μ₂) (ν := ν₂) hr₁.le)
    rw [renyiDiv_eq_of_lt_one h0 hlt1, renyiDiv_eq_of_lt_one h0 hlt1,
      renyiDiv_eq_of_lt_one h0 hlt1, hellingerIntegral_prod_of_le_one hr₀.le hr₁.le,
      ENNReal.log_mul_add, EReal.neg_add (.inr (ne_top_of_le_ne_top EReal.zero_ne_top hL₂))
        (.inl (ne_top_of_le_ne_top EReal.zero_ne_top hL₁)), sub_eq_add_neg (-_),
      EReal.toENNReal_add (EReal.neg_nonneg.2 hL₁) (EReal.neg_nonneg.2 hL₂), mul_add]
  · have hr₁ : 1 < α.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) htop).2 hgt1
    have hpos : 0 < (α.toReal - 1)⁻¹ := inv_pos.2 (sub_pos.2 hr₁)
    have hL₁ := ENNReal.zero_le_log_iff.2 (one_le_hellingerIntegral (μ := μ₁) (ν := ν₁) hr₁)
    have hL₂ := ENNReal.zero_le_log_iff.2 (one_le_hellingerIntegral (μ := μ₂) (ν := ν₂) hr₁)
    rw [renyiDiv_of_ne h0 h1 htop, renyiDiv_of_ne h0 h1 htop, renyiDiv_of_ne h0 h1 htop,
      hellingerIntegral_prod_of_one_lt hr₁ (NeZero.ne μ₁) (NeZero.ne μ₂), ENNReal.log_mul_add,
      EReal.left_distrib_of_nonneg hL₁ hL₂,
      EReal.toENNReal_add (mul_nonneg (EReal.coe_nonneg.2 hpos.le) hL₁)
        (mul_nonneg (EReal.coe_nonneg.2 hpos.le) hL₂)]
end Tensorization

/-! ### Joint convexity, global quasi-convexity, and supercritical non-convexity -/

section Convexity
private noncomputable def boolMix (a b : ℝ) : Measure Bool :=
  ENNReal.ofReal a • Measure.dirac true + ENNReal.ofReal b • Measure.dirac false

private instance instIsFiniteMeasureBoolMix (a b : ℝ) : IsFiniteMeasure (boolMix a b) :=
  ⟨by simp [boolMix, ENNReal.add_lt_top]⟩

private noncomputable def boolKernel {X : Type*} [MeasurableSpace X]
    (M₁ M₂ : Measure X) : Kernel Bool X :=
  ⟨fun z ↦ if z then M₁ else M₂, measurable_of_countable _⟩

private instance instIsMarkovKernelBoolKernel {X : Type*} [MeasurableSpace X]
    (M₁ M₂ : Measure X) [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂] :
    IsMarkovKernel (boolKernel M₁ M₂) :=
  ⟨fun z ↦ by dsimp [boolKernel]; split_ifs <;> infer_instance⟩

private lemma neg_log_le_of_arith_le {H₁ H₂ H : ℝ≥0∞} {a b : ℝ}
    (hle : ENNReal.ofReal a * H₁ + ENNReal.ofReal b * H₂ ≤ H)
    (hH₁ : H₁ ≤ 1) (hH₂ : H₂ ≤ 1) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (-ENNReal.log H).toENNReal ≤ ENNReal.ofReal a * (-ENNReal.log H₁).toENNReal +
        ENNReal.ofReal b * (-ENNReal.log H₂).toENNReal := by
  let w₁ : ℝ≥0 := ⟨a, ha.le⟩; let w₂ : ℝ≥0 := ⟨b, hb.le⟩
  have hw₁ : (w₁ : ℝ≥0∞) = ENNReal.ofReal a := (ENNReal.ofReal_eq_coe_nnreal ha.le).symm
  have hw₂ : (w₂ : ℝ≥0∞) = ENNReal.ofReal b := (ENNReal.ofReal_eq_coe_nnreal hb.le).symm
  have hgm : H₁ ^ a * H₂ ^ b ≤ H :=
    (ENNReal.geom_mean_le_arith_mean2_weighted w₁ w₂ H₁ H₂ (NNReal.eq hab)).trans
      (by rwa [hw₁, hw₂])
  have hL₁ :=
    ENNReal.log_le_zero_iff.2 ((ENNReal.rpow_le_rpow hH₁ ha.le).trans_eq (ENNReal.one_rpow a))
  have hL₂ :=
    ENNReal.log_le_zero_iff.2 ((ENNReal.rpow_le_rpow hH₂ hb.le).trans_eq (ENNReal.one_rpow b))
  have hlog : -ENNReal.log H ≤ (a : EReal) * (-ENNReal.log H₁) + (b : EReal) * (-ENNReal.log H₂) :=
    (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone hgm)).trans_eq <| by
      rw [ENNReal.log_mul_add, EReal.neg_add (.inr (ne_top_of_le_ne_top EReal.zero_ne_top hL₂))
        (.inl (ne_top_of_le_ne_top EReal.zero_ne_top hL₁)), sub_eq_add_neg,
        ENNReal.log_rpow, ENNReal.log_rpow, ← mul_neg, ← mul_neg]
  refine (EReal.toENNReal_le_toENNReal hlog).trans_eq ?_
  rw [EReal.toENNReal_add
    (mul_nonneg (EReal.coe_nonneg.2 ha.le) (EReal.neg_nonneg.2 (ENNReal.log_le_zero_iff.2 hH₁)))
    (mul_nonneg (EReal.coe_nonneg.2 hb.le) (EReal.neg_nonneg.2 (ENNReal.log_le_zero_iff.2 hH₂))),
    EReal.toENNReal_mul (EReal.coe_nonneg.2 ha.le),
    EReal.toENNReal_mul (EReal.coe_nonneg.2 hb.le),
    EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
variable {X : Type*} [MeasurableSpace X] {P₁ P₂ Q₁ Q₂ : Measure X}
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
  [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
private lemma map_snd_compProd_boolKernel (M₁ M₂ : Measure X)
    [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂] (a b : ℝ) :
    (boolMix a b ⊗ₘ boolKernel M₁ M₂).map Prod.snd =
      ENNReal.ofReal a • M₁ + ENNReal.ofReal b • M₂ := by
  rw [← Measure.snd, Measure.snd_compProd]; ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_fintype, Fintype.sum_bool]
  simp [boolMix, boolKernel, mul_comm]

private lemma compProd_boolKernel_apply (M₁ M₂ : Measure X)
    [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂] (a b : ℝ) {E : Set (Bool × X)}
    (hE : MeasurableSet E) :
    (boolMix a b ⊗ₘ boolKernel M₁ M₂) E =
      ENNReal.ofReal a * M₁ (Prod.mk true ⁻¹' E) + ENNReal.ofReal b * M₂ (Prod.mk false ⁻¹' E) := by
  rw [Measure.compProd_apply hE, lintegral_fintype, Fintype.sum_bool]
  simp [boolMix, boolKernel, mul_comm]

private lemma hellingerIntegral_compProd_boolKernel
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {α : ℝ} (hα : 0 ≤ α) :
    hellingerIntegral α (boolMix a b ⊗ₘ boolKernel P₁ P₂) (boolMix a b ⊗ₘ boolKernel Q₁ Q₂) =
      ENNReal.ofReal a * hellingerIntegral α P₁ Q₁ +
        ENNReal.ofReal b * hellingerIntegral α P₂ Q₂ := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  rcases hα.eq_or_lt with rfl | hα₀
  · rw [hellingerIntegral_zero, hellingerIntegral_zero, hellingerIntegral_zero]
    have hset_meas : MeasurableSet
        {p : Bool × X | 0 < (boolKernel P₁ P₂).rnDeriv (boolKernel Q₁ Q₂) p.1 p.2} :=
      measurableSet_lt measurable_const (Kernel.measurable_rnDeriv _ _)
    rw [measure_congr (t := {p | 0 < (boolKernel P₁ P₂).rnDeriv (boolKernel Q₁ Q₂) p.1 p.2})
      ((rnDeriv_measure_compProd_right (boolMix a b) (boolKernel P₁ P₂) (boolKernel Q₁ Q₂)).mono
        fun p hp ↦ by dsimp at hp ⊢; rw [hp]), compProd_boolKernel_apply Q₁ Q₂ a b hset_meas]
    have hz : ∀ z : Bool, (boolKernel Q₁ Q₂ z) (Prod.mk z ⁻¹'
        {p | 0 < (boolKernel P₁ P₂).rnDeriv (boolKernel Q₁ Q₂) p.1 p.2}) =
        (boolKernel Q₁ Q₂ z) {x | 0 < (boolKernel P₁ P₂ z).rnDeriv (boolKernel Q₁ Q₂ z) x} :=
      fun z ↦ measure_congr ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := boolKernel P₁ P₂)
        (η := boolKernel Q₁ Q₂) (a := z)).mono fun x hx ↦ by dsimp; rw [hx])
    simpa [boolKernel] using congrArg₂ (fun u v ↦ ENNReal.ofReal a * u + ENNReal.ofReal b * v)
      (hz true) (hz false)
  · have hl_eq : ∫⁻ p, (boolMix a b ⊗ₘ boolKernel P₁ P₂).rnDeriv
        (boolMix a b ⊗ₘ boolKernel Q₁ Q₂) p ^ α ∂(boolMix a b ⊗ₘ boolKernel Q₁ Q₂) =
        ENNReal.ofReal a * (∫⁻ x, P₁.rnDeriv Q₁ x ^ α ∂Q₁) +
          ENNReal.ofReal b * (∫⁻ x, P₂.rnDeriv Q₂ x ^ α ∂Q₂) := by
      have hcongr : ∫⁻ p, (boolMix a b ⊗ₘ boolKernel P₁ P₂).rnDeriv
          (boolMix a b ⊗ₘ boolKernel Q₁ Q₂) p ^ α ∂(boolMix a b ⊗ₘ boolKernel Q₁ Q₂) =
          ∫⁻ p, (boolKernel P₁ P₂).rnDeriv (boolKernel Q₁ Q₂) p.1 p.2 ^ α
            ∂(boolMix a b ⊗ₘ boolKernel Q₁ Q₂) :=
        lintegral_congr_ae
          ((rnDeriv_measure_compProd_right (boolMix a b) (boolKernel P₁ P₂) (boolKernel Q₁ Q₂)).mono
            fun p hp ↦ by dsimp at hp ⊢; rw [hp])
      rw [hcongr, Measure.lintegral_compProd ((Kernel.measurable_rnDeriv _ _).pow_const α),
        lintegral_fintype, Fintype.sum_bool]
      have hz : ∀ z : Bool, (∫⁻ x, (boolKernel P₁ P₂).rnDeriv (boolKernel Q₁ Q₂) z x ^ α
          ∂boolKernel Q₁ Q₂ z) =
          ∫⁻ x, (boolKernel P₁ P₂ z).rnDeriv (boolKernel Q₁ Q₂ z) x ^ α ∂boolKernel Q₁ Q₂ z :=
        fun z ↦ lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := boolKernel P₁ P₂)
          (η := boolKernel Q₁ Q₂) (a := z)).mono fun x hx ↦ by dsimp; rw [hx])
      rw [hz true, hz false]; simp [boolMix, boolKernel, mul_comm]
    rcases le_or_gt α 1 with hα₁ | hα₁
    · simp only [hellingerIntegral_of_pos_of_le_one hα₀ hα₁, hl_eq]
    · have hac_iff : boolMix a b ⊗ₘ boolKernel P₁ P₂ ≪ boolMix a b ⊗ₘ boolKernel Q₁ Q₂ ↔
          P₁ ≪ Q₁ ∧ P₂ ≪ Q₂ := by
        refine ⟨fun hac ↦ ⟨Measure.AbsolutelyContinuous.mk fun A hA hQ₁A ↦ ?_,
          Measure.AbsolutelyContinuous.mk fun A hA hQ₂A ↦ ?_⟩,
          fun ⟨h₁, h₂⟩ ↦ Measure.AbsolutelyContinuous.mk fun E hE hQE ↦ ?_⟩
        · have hP0 := hac (by rw [compProd_boolKernel_apply Q₁ Q₂ a b
            ((MeasurableSet.singleton true).prod hA)]; simp [hQ₁A])
          rw [compProd_boolKernel_apply P₁ P₂ a b ((MeasurableSet.singleton true).prod hA)] at hP0
          simpa [ha0] using hP0
        · have hP0 := hac (by rw [compProd_boolKernel_apply Q₁ Q₂ a b
            ((MeasurableSet.singleton false).prod hA)]; simp [hQ₂A])
          rw [compProd_boolKernel_apply P₁ P₂ a b ((MeasurableSet.singleton false).prod hA)] at hP0
          simpa [hb0] using hP0
        · rw [compProd_boolKernel_apply Q₁ Q₂ a b hE] at hQE
          rw [compProd_boolKernel_apply P₁ P₂ a b hE]
          simp only [add_eq_zero, mul_eq_zero, ha0, hb0, false_or] at hQE ⊢
          exact ⟨h₁ hQE.1, h₂ hQE.2⟩
      by_cases h₁₂ : P₁ ≪ Q₁ ∧ P₂ ≪ Q₂
      · rw [hellingerIntegral_of_one_lt_of_ac hα₁ (hac_iff.2 h₁₂),
          hellingerIntegral_of_one_lt_of_ac hα₁ h₁₂.1,
          hellingerIntegral_of_one_lt_of_ac hα₁ h₁₂.2, hl_eq]
      · rw [hellingerIntegral_of_one_lt_of_not_ac hα₁ (mt hac_iff.1 h₁₂)]
        by_cases h₁ : P₁ ≪ Q₁
        · rw [hellingerIntegral_of_one_lt_of_not_ac hα₁ (fun h₂ ↦ h₁₂ ⟨h₁, h₂⟩),
            ENNReal.mul_top hb0, add_top]
        · rw [hellingerIntegral_of_one_lt_of_not_ac hα₁ h₁, ENNReal.mul_top ha0, top_add]

/-- **Joint concavity of Hellinger integrals ($0 < \alpha < 1$)**: for probability measures
$P_1, P_2, Q_1, Q_2$, real weights $a, b \ge 0$ with $a + b = 1$, and $0 < \alpha < 1$,
$a H_\alpha(P_1 \Vert Q_1) + b H_\alpha(P_2 \Vert Q_2) \le
H_\alpha(a P_1 + b P_2 \Vert a Q_1 + b Q_2)$. -/
theorem add_hellingerIntegral_le_smul_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ENNReal.ofReal a * hellingerIntegral α P₁ Q₁ + ENNReal.ofReal b * hellingerIntegral α P₂ Q₂ ≤
        hellingerIntegral α (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂)
          (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  rw [← hellingerIntegral_compProd_boolKernel ha_pos hb_pos hα₀.le,
    ← map_snd_compProd_boolKernel P₁ P₂ a b, ← map_snd_compProd_boolKernel Q₁ Q₂ a b]
  exact hellingerIntegral_le_map hα₀.le hα₁.le measurable_snd

/-- **Joint convexity of Hellinger integrals ($\alpha > 1$)**: for probability measures
$P_1, P_2, Q_1, Q_2$, real weights $a, b \ge 0$ with $a + b = 1$, and $\alpha > 1$,
$H_\alpha(a P_1 + b P_2 \Vert a Q_1 + b Q_2) \le
a H_\alpha(P_1 \Vert Q_1) + b H_\alpha(P_2 \Vert Q_2)$. -/
theorem hellingerIntegral_smul_add_smul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {α : ℝ} (hα : 1 < α) :
    hellingerIntegral α (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂)
      (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) ≤
        ENNReal.ofReal a * hellingerIntegral α P₁ Q₁ +
          ENNReal.ofReal b * hellingerIntegral α P₂ Q₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  rw [← hellingerIntegral_compProd_boolKernel ha_pos hb_pos (zero_le_one.trans hα.le),
    ← map_snd_compProd_boolKernel P₁ P₂ a b, ← map_snd_compProd_boolKernel Q₁ Q₂ a b]
  exact hellingerIntegral_map_le hα measurable_snd

private lemma klDiv_joint_convex (a b : ℝ) :
    klDiv (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂)
      (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) ≤
        ENNReal.ofReal a * klDiv P₁ Q₁ + ENNReal.ofReal b * klDiv P₂ Q₂ := by
  rw [← map_snd_compProd_boolKernel P₁ P₂ a b, ← map_snd_compProd_boolKernel Q₁ Q₂ a b]
  refine (klDiv_map_le _ _ measurable_snd).trans_eq ?_
  rw [TauCeti.klDiv_compProd_right, lintegral_fintype, Fintype.sum_bool]
  simp [boolMix, boolKernel, mul_comm]

/-- **Joint convexity of extended-order Rényi divergence for $\alpha \in [0, 1]$**: for probability
measures $P_1, P_2, Q_1, Q_2$, real weights $a, b \ge 0$ with $a + b = 1$, and $\alpha \le 1$,
$D_\alpha(a P_1 + b P_2 \Vert a Q_1 + b Q_2) \le
a D_\alpha(P_1 \Vert Q_1) + b D_\alpha(P_2 \Vert Q_2)$. -/
theorem renyiDiv_smul_add_smul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {α : ℝ≥0∞} (hα : α ≤ 1) :
    renyiDiv α (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂)
      (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) ≤
        ENNReal.ofReal a * renyiDiv α P₁ Q₁ + ENNReal.ofReal b * renyiDiv α P₂ Q₂ := by
  rcases hα.eq_or_lt with rfl | hlt1
  · simp only [renyiDiv_one]; exact klDiv_joint_convex a b
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  rcases eq_or_ne α 0 with rfl | h0
  · have h0_le : ENNReal.ofReal a * hellingerIntegral 0 P₁ Q₁ +
        ENNReal.ofReal b * hellingerIntegral 0 P₂ Q₂ ≤
          hellingerIntegral 0 (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂)
            (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) := by
      rw [← hellingerIntegral_compProd_boolKernel ha_pos hb_pos le_rfl,
        ← map_snd_compProd_boolKernel P₁ P₂ a b, ← map_snd_compProd_boolKernel Q₁ Q₂ a b]
      exact hellingerIntegral_le_map le_rfl zero_le_one measurable_snd
    simp only [renyiDiv_zero]
    exact neg_log_le_of_arith_le h0_le (hellingerIntegral_le_one zero_le_one)
      (hellingerIntegral_le_one zero_le_one) ha_pos hb_pos hab
  have htop : α ≠ ∞ := (hlt1.trans ENNReal.one_lt_top).ne
  have hr₀ : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hr₁ : α.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal htop (by simp)).2 hlt1
  rw [renyiDiv_eq_of_lt_one h0 hlt1, renyiDiv_eq_of_lt_one h0 hlt1, renyiDiv_eq_of_lt_one h0 hlt1]
  have hlog := neg_log_le_of_arith_le
    (add_hellingerIntegral_le_smul_add_smul (P₁ := P₁) (P₂ := P₂) (Q₁ := Q₁) (Q₂ := Q₂)
      ha hb hab hr₀ hr₁)
    (hellingerIntegral_le_one hr₁.le) (hellingerIntegral_le_one hr₁.le) ha_pos hb_pos hab
  exact (mul_le_mul_right hlog _).trans_eq (by ring)

/-- **Global joint quasi-convexity of extended-order Rényi divergence**: for probability measures
$P_1, P_2, Q_1, Q_2$, real weights $a, b \ge 0$ with $a + b = 1$, and $\alpha \in [0, \infty]$,
$D_\alpha(a P_1 + b P_2 \Vert a Q_1 + b Q_2) \le
\max(D_\alpha(P_1 \Vert Q_1), D_\alpha(P_2 \Vert Q_2))$. -/
theorem renyiDiv_smul_add_smul_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (α : ℝ≥0∞) :
    renyiDiv α (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂)
      (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) ≤
        max (renyiDiv α P₁ Q₁) (renyiDiv α P₂ Q₂) := by
  have hconv_max : ∀ x y : ℝ≥0∞, ENNReal.ofReal a * x + ENNReal.ofReal b * y ≤ max x y :=
    fun x y ↦ (add_le_add (mul_le_mul_right (le_max_left x y) _)
      (mul_le_mul_right (le_max_right x y) _)).trans_eq
        (by rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul])
  rcases le_or_gt α 1 with hle1 | hgt1
  · exact (renyiDiv_smul_add_smul_le ha hb hab hle1).trans (hconv_max _ _)
  rcases eq_or_ne α ∞ with rfl | htop
  · rw [renyiDiv_top, renyiDiv_top, renyiDiv_top]
    set c := max (maxDiv P₁ Q₁) (maxDiv P₂ Q₂)
    rcases eq_or_ne c ∞ with hc | hc; · rw [hc]; exact le_top
    let := isProbabilityMeasure_smul_add_smul P₁ P₂ ha hb hab
    let := isProbabilityMeasure_smul_add_smul Q₁ Q₂ ha hb hab; rw [maxDiv_le_iff hc, Measure.le_iff]
    have hdom₁ := (maxDiv_le_iff hc).1 (le_max_left (maxDiv P₁ Q₁) (maxDiv P₂ Q₂))
    have hdom₂ := (maxDiv_le_iff hc).1 (le_max_right (maxDiv P₁ Q₁) (maxDiv P₂ Q₂))
    intro A _; have h₁A := hdom₁ A; have h₂A := hdom₂ A
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at h₁A h₂A ⊢
    exact (add_le_add (mul_le_mul_right h₁A _) (mul_le_mul_right h₂A _)).trans_eq (by ring)
  · have h0 : α ≠ 0 := (zero_lt_one.trans hgt1).ne'
    have hr₁ : 1 < α.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) htop).2 hgt1
    have hpos : 0 < (α.toReal - 1)⁻¹ := inv_pos.2 (sub_pos.2 hr₁)
    have hH_le := (hellingerIntegral_smul_add_smul_le (P₁ := P₁) (P₂ := P₂) (Q₁ := Q₁) (Q₂ := Q₂)
      ha hb hab hr₁).trans (hconv_max _ _)
    rw [renyiDiv_of_ne h0 hgt1.ne' htop, renyiDiv_of_ne h0 hgt1.ne' htop,
      renyiDiv_of_ne h0 hgt1.ne' htop]
    have hmono : ∀ {u v : ℝ≥0∞}, u ≤ v → (((α.toReal - 1)⁻¹ : ℝ) * ENNReal.log u).toENNReal ≤
          (((α.toReal - 1)⁻¹ : ℝ) * ENNReal.log v).toENNReal := fun hu ↦
      EReal.toENNReal_le_toENNReal
        (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hu) (EReal.coe_nonneg.2 hpos.le))
    rcases le_total (hellingerIntegral α.toReal P₁ Q₁) (hellingerIntegral α.toReal P₂ Q₂)
      with h12 | h21
    · rw [max_eq_right h12] at hH_le; exact (hmono hH_le).trans (le_max_right _ _)
    · rw [max_eq_left h21] at hH_le; exact (hmono hH_le).trans (le_max_left _ _)
end Convexity

section BoolWitness
private lemma renyiDiv_two_bool_eq_ofReal_log {μ Q : Measure Bool}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] (hQf : Q {false} ≠ 0) (hQt : Q {true} ≠ 0) :
    renyiDiv 2 μ Q = ENNReal.ofReal (Real.log ((μ {true}).toReal ^ 2 / (Q {true}).toReal +
      (μ {false}).toReal ^ 2 / (Q {false}).toReal)) := by
  have hμQ : μ ≪ Q := Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ by
    have hsf : false ∉ s := fun hf ↦ hQf (measure_mono_null (singleton_subset_iff.2 hf) hQs)
    have hst : true ∉ s := fun ht ↦ hQt (measure_mono_null (singleton_subset_iff.2 ht) hQs)
    have hs : s = ∅ := eq_empty_iff_forall_notMem.2 fun b : Bool ↦ by cases b <;> assumption
    rw [hs]; exact measure_empty
  have hterm : ∀ b : Bool, Q {b} ≠ 0 → μ.rnDeriv Q b ^ (2 : ℝ) * Q {b} =
      ENNReal.ofReal ((μ {b}).toReal ^ 2 / (Q {b}).toReal) := fun b hQb ↦ by
    have hQb_top : Q {b} ≠ ∞ := measure_ne_top Q {b}
    have hQb_pos : 0 < (Q {b}).toReal := ENNReal.toReal_pos hQb hQb_top
    have hdiv : μ.rnDeriv Q b = ENNReal.ofReal ((μ {b}).toReal / (Q {b}).toReal) := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hQb hQb_top, ENNReal.ofReal_div_of_pos hQb_pos,
        ENNReal.ofReal_toReal (measure_ne_top μ {b}), ENNReal.ofReal_toReal hQb_top]
    rw [hdiv, ENNReal.ofReal_rpow_of_nonneg (div_nonneg ENNReal.toReal_nonneg hQb_pos.le)
      zero_le_two, Real.rpow_two]
    conv_lhs => rhs; rw [← ENNReal.ofReal_toReal hQb_top]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; field_simp [hQb_pos.ne']
  have hH2 : hellingerIntegral 2 μ Q = ENNReal.ofReal ((μ {true}).toReal ^ 2 / (Q {true}).toReal +
        (μ {false}).toReal ^ 2 / (Q {false}).toReal) := by
    rw [hellingerIntegral_of_one_lt_of_ac one_lt_two hμQ, lintegral_fintype, Fintype.sum_bool,
      hterm true hQt, hterm false hQf,
      ← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
        (div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
  have hsum_pos : 0 < (μ {true}).toReal ^ 2 / (Q {true}).toReal +
      (μ {false}).toReal ^ 2 / (Q {false}).toReal := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal _ := hH2 ▸ one_le_hellingerIntegral one_lt_two
    by_contra hle; rw [ENNReal.ofReal_eq_zero.2 (not_lt.1 hle)] at h1
    exact not_le_of_gt zero_lt_one h1
  rw [renyiDiv_of_ne two_ne_zero (by norm_num) ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, hH2, show ((2 - 1)⁻¹ : ℝ) = 1 by norm_num,
    EReal.coe_one, one_mul, ENNReal.log_ofReal_of_pos hsum_pos, EReal.real_coe_toENNReal]

/-- **Failure of convexity at supercritical order $\alpha = 2$**: on `Bool`, the probability
measures $P_1 = \delta_{\mathrm{true}}$, $P_2 = \delta_{\mathrm{false}}$, and
$Q = \frac{1}{20}\delta_{\mathrm{false}} + \frac{19}{20}\delta_{\mathrm{true}}$ satisfy
$\frac{1}{2} D_2(P_1 \Vert Q) + \frac{1}{2} D_2(P_2 \Vert Q) <
D_2(\frac{1}{2} P_1 + \frac{1}{2} P_2 \Vert Q)$. -/
theorem exists_bool_renyiDiv_two_not_convex : ∃ P₁ P₂ Q : Measure Bool,
      P₁ = Measure.dirac true ∧ P₂ = Measure.dirac false ∧
      Q = (20⁻¹ : ℝ≥0∞) • Measure.dirac false + (19 / 20 : ℝ≥0∞) • Measure.dirac true ∧
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧ IsProbabilityMeasure Q ∧
      (2⁻¹ : ℝ≥0∞) * renyiDiv 2 P₁ Q + (2⁻¹ : ℝ≥0∞) * renyiDiv 2 P₂ Q <
        renyiDiv 2 ((2⁻¹ : ℝ≥0∞) • P₁ + (2⁻¹ : ℝ≥0∞) • P₂) Q := by
  let P₁ : Measure Bool := Measure.dirac true; let P₂ : Measure Bool := Measure.dirac false
  let Q : Measure Bool := (20⁻¹ : ℝ≥0∞) • P₂ + (19 / 20 : ℝ≥0∞) • P₁
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • P₁ + (2⁻¹ : ℝ≥0∞) • P₂
  have hQ_eq : Q = ENNReal.ofReal (1 / 20) • P₂ + ENNReal.ofReal (19 / 20) • P₁ := by
    dsimp [Q]; rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hQ_prob : IsProbabilityMeasure Q := hQ_eq ▸
    isProbabilityMeasure_smul_add_smul P₂ P₁ (by norm_num) (by norm_num) (by norm_num)
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P, P₁, P₂, ENNReal.inv_two_add_inv_two]⟩
  let := hQ_prob; let := hP_prob; have hQf_ne0 : Q {false} ≠ 0 := by simp [hQ_eq, P₁, P₂]
  have hQt_ne0 : Q {true} ≠ 0 := by simp [hQ_eq, P₁, P₂]
  have hQf_tr : (Q {false}).toReal = 1 / 20 := by simp [Q, P₁, P₂, one_div]
  have hQt_tr : (Q {true}).toReal = 19 / 20 := by simp [Q, P₁, P₂, ENNReal.toReal_div]
  have hd₁ : renyiDiv 2 P₁ Q = ENNReal.ofReal (Real.log (20 / 19)) := by
    rw [renyiDiv_two_bool_eq_ofReal_log hQf_ne0 hQt_ne0,
      show (P₁ {true}).toReal = 1 by simp [P₁], show (P₁ {false}).toReal = 0 by simp [P₁],
      hQt_tr, hQf_tr]; norm_num
  have hd₂ : renyiDiv 2 P₂ Q = ENNReal.ofReal (Real.log 20) := by
    rw [renyiDiv_two_bool_eq_ofReal_log hQf_ne0 hQt_ne0,
      show (P₂ {true}).toReal = 0 by simp [P₂], show (P₂ {false}).toReal = 1 by simp [P₂],
      hQt_tr, hQf_tr]; norm_num
  have hdP : renyiDiv 2 P Q = ENNReal.ofReal (Real.log (100 / 19)) := by
    rw [renyiDiv_two_bool_eq_ofReal_log hQf_ne0 hQt_ne0,
      show (P {true}).toReal = 1 / 2 by simp [P, P₁, P₂, one_div],
      show (P {false}).toReal = 1 / 2 by simp [P, P₁, P₂, one_div], hQt_tr, hQf_tr]; norm_num
  refine ⟨P₁, P₂, Q, rfl, rfl, rfl, inferInstance, inferInstance, hQ_prob, ?_⟩
  change (2⁻¹ : ℝ≥0∞) * renyiDiv 2 P₁ Q + (2⁻¹ : ℝ≥0∞) * renyiDiv 2 P₂ Q < renyiDiv 2 P Q
  rw [hd₁, hd₂, hdP, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
  have hlog₁_nn : 0 ≤ Real.log (20 / 19) := Real.log_nonneg (by norm_num)
  have hlog₂_nn : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))]
  have hmul := Real.log_mul (by norm_num : (20 / 19 : ℝ) ≠ 0) (by norm_num : (20 : ℝ) ≠ 0)
  rw [show (20 / 19 : ℝ) * 20 = 400 / 19 by norm_num] at hmul
  have hsq := Real.log_pow (100 / 19 : ℝ) 2
  rw [show (100 / 19 : ℝ) ^ (2 : ℕ) = 10000 / 361 by norm_num] at hsq
  linarith [Nat.cast_two (R := ℝ), Real.log_lt_log (by norm_num : (0 : ℝ) < 400 / 19)
    (by norm_num : (400 / 19 : ℝ) < 10000 / 361)]

/-- **Positive data-processing witness on `Bool`**: collapsing distinct probability measures along
a constant measurable map strictly decreases $D_\alpha$ to $0$ at every positive order
$\alpha \in (0, \infty]$. -/
theorem exists_bool_renyiDiv_map_lt :
    ∃ (μ ν : Measure Bool) (g : Bool → Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ Measurable g ∧
      ∀ α : ℝ≥0∞, α ≠ 0 → renyiDiv α (μ.map g) (ν.map g) < renyiDiv α μ ν := by
  let μ : Measure Bool := Measure.dirac true
  let ν : Measure Bool := Measure.dirac false
  let g : Bool → Bool := fun _ ↦ true
  have hmap_μ : μ.map g = Measure.dirac true := Measure.map_dirac (f := g) true
  have hmap_ν : ν.map g = Measure.dirac true := Measure.map_dirac (f := g) false
  have hne : μ ≠ ν := fun h ↦ by
    have h1 : μ {true} = ν {true} := congrArg (fun m : Measure Bool ↦ m {true}) h
    simp [μ, ν] at h1
  refine ⟨μ, ν, g, inferInstance, inferInstance, measurable_const, fun α hα ↦ ?_⟩
  rw [hmap_μ, hmap_ν, renyiDiv_self]
  exact pos_iff_ne_zero.2 (mt (renyiDiv_eq_zero_iff hα).1 hne)
end BoolWitness

end InformationTheory

end
