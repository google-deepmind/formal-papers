/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.SinkhornDivergence

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Pullback Invariance and Lipschitz Contraction of Entropic Optimal Transport

Measure-pushforward and cost-pullback identities, Lipschitz contraction estimates, and Sinkhorn
divergence bounds for `TauCeti.entropicTransportCost`, `TauCeti.entropicGibbsFactor`,
`TauCeti.entropicDualValue`, and `TauCeti.sinkhornDivergence`:

1. **Pullback invariance**: pushing finite marginals `(μ, ν)` forward along measurable `(f, g)`
   contracts regularized cost via Kullback–Leibler data processing
   (`MeasureTheory.entropicTransportCost_map_le`), achieves equality when `ε ≠ 0` and `c` is
   measurable on arbitrary measurable spaces (`MeasureTheory.entropicTransportCost_map_eq`,
   `MeasureTheory.sinkhornDivergence_map_eq`), and preserves the dual objective
   (`MeasureTheory.entropicDualValue_map_eq`).
2. **Lipschitz contraction**: under a measurable `K`-Lipschitz map, `edist ^ p` (`0 ≤ p`) and
   quadratic `dist ^ 2` entropic costs scale by at most `max (K ^ p) 1` and `max (K ^ 2) 1`.
3. **Sinkhorn divergence bounds**: debiasing bounds `TauCeti.sinkhornDivergence` above by
   `(TauCeti.entropicTransportCost c ε μ ν).toReal` and yields Lipschitz pushforward bounds.
4. **Dirac evaluations and sharpness**: Dirac formulas certify equality for `K ≥ 1` on `ℝ`, while
   `(δ_0 + δ_2) / 2` under `x ↦ x / 2` shows `max (K ^ 2) 1` cannot be weakened to `K ^ 2`.

## Main declarations

- `MeasureTheory.entropicTransportCost_map_le`, `MeasureTheory.entropicTransportCost_map_eq`,
  `MeasureTheory.sinkhornDivergence_map_eq`, `MeasureTheory.entropicGibbsFactor_comp_prodMap`,
  `MeasureTheory.entropicDualValue_map_eq`.
- `MeasureTheory.entropicTransportCost_le_max_mul_of_le_mul`,
  `MeasureTheory.entropicTransportCost_edist_rpow_map_le`,
  `MeasureTheory.entropicTransportCost_ofReal_dist_sq_map_le`.
- `MeasureTheory.sinkhornDivergence_le_toReal_entropicTransportCost`,
  `MeasureTheory.sinkhornDivergence_edist_rpow_map_le`,
  `MeasureTheory.sinkhornDivergence_ofReal_dist_sq_map_le`.
- `MeasureTheory.entropicTransportCost_dirac_left`,
  `MeasureTheory.entropicTransportCost_dirac_right`,
  `MeasureTheory.entropicTransportCost_dirac_dirac`, `MeasureTheory.sinkhornDivergence_dirac_dirac`,
  `MeasureTheory.entropicTransportCost_ofReal_dist_sq_dirac_mul_real`,
  `MeasureTheory.exists_lt_entropicTransportCost_ofReal_dist_sq_map_of_lt_one`.

## References

* Joonhun Lee, Myeongho Jeon, Myungjoo Kang, Kyunghyun Park, *Feature-aligned N-BEATS with
  Sinkhorn divergence*, arXiv:2305.15196 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open TauCeti InformationTheory Set
open scoped ENNReal NNReal

/-! ### 1. Pullback invariance of primal, debiased, and dual entropic transport -/

section PullbackInvariance

/-- **Pushforward contraction of entropic transport cost** under measurable maps `f` and `g`. -/
theorem entropicTransportCost_map_le {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : X' × Y' → ℝ≥0∞} {ε : ℝ≥0} {f : X → X'} (hf : Measurable f)
    {g : Y → Y'} (hg : Measurable g) :
    entropicTransportCost c ε (μ.map f) (ν.map g) ≤
      entropicTransportCost (fun p ↦ c (f p.1, g p.2)) ε μ ν := by
  refine le_entropicTransportCost fun π hπ ↦ ?_
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hF : Measurable (Prod.map f g) := hf.prodMap hg
  refine (entropicTransportCost_le (hπ.map hf hg) c ε).trans ?_
  rw [Measure.map_prod_map μ ν hf hg]
  exact add_le_add (lintegral_map_le c hF.aemeasurable)
    (mul_le_mul_of_nonneg_left (klDiv_map_le π (μ.prod ν) hF) zero_le)

private theorem isCoupling_withDensity_pullback_and_map_eq {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → X'} (hf : Measurable f) {g : Y → Y'} (hg : Measurable g)
    {π' : Measure (X' × Y')} (hπ' : IsCoupling π' (μ.map f) (ν.map g))
    (hac : π' ≪ (μ.map f).prod (ν.map g)) :
    let ρ' := π'.rnDeriv ((μ.map f).prod (ν.map g))
    let π := (μ.prod ν).withDensity (fun p ↦ ρ' (f p.1, g p.2))
    IsCoupling π μ ν ∧ π.map (Prod.map f g) = π' ∧
      klDiv π (μ.prod ν) = klDiv π' ((μ.map f).prod (ν.map g)) := by
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  have : IsFiniteMeasure (ν.map g) := Measure.isFiniteMeasure_map ν g
  have : IsFiniteMeasure π' := hπ'.isFiniteMeasure
  set R' : Measure (X' × Y') := (μ.map f).prod (ν.map g)
  set ρ' : X' × Y' → ℝ≥0∞ := π'.rnDeriv R'
  have hρ' : Measurable ρ' := π'.measurable_rnDeriv R'
  have hF : Measurable (Prod.map f g) := hf.prodMap hg
  have hR'_eq : R' = (μ.prod ν).map (Prod.map f g) := Measure.map_prod_map μ ν hf hg
  have hw_eq : R'.withDensity ρ' = π' := Measure.withDensity_rnDeriv_eq π' R' hac
  set π : Measure (X × Y) := (μ.prod ν).withDensity fun p ↦ ρ' (Prod.map f g p)
  have hμν : μ univ = ν univ := by
    have hm := hπ'.measure_univ_eq
    rwa [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hg MeasurableSet.univ,
      preimage_univ, preimage_univ] at hm
  have hrow' : ∀ᵐ x' ∂μ.map f, ∫⁻ y', ρ' (x', y') ∂ν.map g = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hρ'.lintegral_prod_right' measurable_const
      fun s hs _ ↦ ?_
    have hprod_eq : ∫⁻ z in s ×ˢ univ, ρ' z ∂R' =
        ∫⁻ x' in s, (∫⁻ y', ρ' (x', y') ∂ν.map g) ∂μ.map f := by
      rw [setLIntegral_prod _ hρ'.aemeasurable.restrict]; simp_rw [Measure.restrict_univ]
    rw [← hprod_eq, ← withDensity_apply _ (hs.prod MeasurableSet.univ), hw_eq,
      hπ'.measure_prod_univ hs]; simp
  have hcol' : ∀ᵐ y' ∂ν.map g, ∫⁻ x', ρ' (x', y') ∂μ.map f = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hρ'.lintegral_prod_left' measurable_const
      fun t ht _ ↦ ?_
    have hprod_eq : ∫⁻ z in univ ×ˢ t, ρ' z ∂R' =
        ∫⁻ y' in t, (∫⁻ x', ρ' (x', y') ∂μ.map f) ∂ν.map g := by
      rw [setLIntegral_prod_symm _ hρ'.aemeasurable.restrict]; simp_rw [Measure.restrict_univ]
    rw [← hprod_eq, ← withDensity_apply _ (MeasurableSet.univ.prod ht), hw_eq,
      hπ'.measure_univ_prod ht]; simp
  have hrow : ∀ᵐ x ∂μ, ∫⁻ y, ρ' (f x, g y) ∂ν = 1 := by
    have hm := hρ'.lintegral_prod_right' (ν := ν.map g) (measurableSet_singleton 1)
    filter_upwards [(ae_map_iff hf.aemeasurable hm).1 hrow'] with x hx
    rwa [← lintegral_map (f := fun y' ↦ ρ' (f x, y'))
      (hρ'.comp (measurable_const.prodMk measurable_id)) hg]
  have hcol : ∀ᵐ y ∂ν, ∫⁻ x, ρ' (f x, g y) ∂μ = 1 := by
    have hm := hρ'.lintegral_prod_left' (μ := μ.map f) (measurableSet_singleton 1)
    filter_upwards [(ae_map_iff hg.aemeasurable hm).1 hcol'] with y hy
    rwa [← lintegral_map (f := fun x' ↦ ρ' (x', g y))
      (hρ'.comp (measurable_id.prodMk measurable_const)) hf]
  have hπ : IsCoupling π μ ν :=
    isCoupling_withDensity_of_lintegral_eq hμν (hρ'.comp hF).aemeasurable hrow hcol
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hmap : π.map (Prod.map f g) = π' := by
    ext s hs
    rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs),
      ← setLIntegral_map hs hρ' hF, ← hR'_eq, ← withDensity_apply _ hs, hw_eq]
  have hkl : klDiv π (μ.prod ν) = klDiv π' R' := by
    rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _),
      klDiv_eq_lintegral_klFun_of_ac hac]
    change ∫⁻ p, ENNReal.ofReal (klFun (π.rnDeriv (μ.prod ν) p).toReal) ∂μ.prod ν =
      ∫⁻ z, ENNReal.ofReal (klFun (ρ' z).toReal) ∂R'
    rw [hR'_eq]
    have hrn := Measure.rnDeriv_withDensity (μ.prod ν) (f := fun p ↦ ρ' (Prod.map f g p))
      (hρ'.comp hF)
    have hcongr :
        (fun p ↦ ENNReal.ofReal (klFun (π.rnDeriv (μ.prod ν) p).toReal)) =ᵐ[μ.prod ν]
          fun p ↦ ENNReal.ofReal (klFun (ρ' (Prod.map f g p)).toReal) :=
      hrn.mono fun p hp ↦ by dsimp only [π]; rw [hp]
    rw [lintegral_congr_ae hcongr]
    exact (lintegral_map (f := fun z ↦ ENNReal.ofReal (klFun (ρ' z).toReal)) (by fun_prop) hF).symm
  exact ⟨hπ, hmap, hkl⟩

/-- **Exact pullback invariance of entropic transport cost at positive temperature `ε ≠ 0`.** -/
theorem entropicTransportCost_map_eq {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : X' × Y' → ℝ≥0∞} (hc : Measurable c) {ε : ℝ≥0} (hε : ε ≠ 0)
    {f : X → X'} (hf : Measurable f) {g : Y → Y'} (hg : Measurable g) :
    entropicTransportCost c ε (μ.map f) (ν.map g) =
      entropicTransportCost (fun p ↦ c (f p.1, g p.2)) ε μ ν := by
  refine le_antisymm (entropicTransportCost_map_le hf hg) (le_entropicTransportCost fun π' hπ' ↦ ?_)
  by_cases hac : π' ≪ (μ.map f).prod (ν.map g)
  · obtain ⟨hπ, hmap, hkl⟩ := isCoupling_withDensity_pullback_and_map_eq hf hg hπ' hac
    let π := (μ.prod ν).withDensity fun p ↦ π'.rnDeriv ((μ.map f).prod (ν.map g)) (f p.1, g p.2)
    have hcost : ∫⁻ p, c (f p.1, g p.2) ∂π = ∫⁻ z, c z ∂π' := by
      rw [← hmap, lintegral_map hc (hf.prodMap hg)]; rfl
    exact (entropicTransportCost_le hπ _ ε).trans_eq (by rw [hcost, hkl])
  · simp [klDiv_of_not_ac hac, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hε)]

/-- **Exact pullback invariance of the Sinkhorn divergence at positive temperature `ε ≠ 0`.** -/
theorem sinkhornDivergence_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : Y × Y → ℝ≥0∞} (hc : Measurable c) {ε : ℝ≥0} (hε : ε ≠ 0) {T : X → Y} (hT : Measurable T) :
    sinkhornDivergence c ε (μ.map T) (ν.map T) =
      sinkhornDivergence (fun p ↦ c (T p.1, T p.2)) ε μ ν := by
  simp only [sinkhornDivergence_def, entropicTransportCost_map_eq hc hε hT hT]

/-- Pulling back cost coordinates and potentials composes `TauCeti.entropicGibbsFactor`. -/
theorem entropicGibbsFactor_comp_prodMap {X Y X' Y' : Type*}
    (c : X' × Y' → ℝ≥0∞) (ε : ℝ≥0) (φ : X' → ℝ) (ψ : Y' → ℝ) (f : X → X') (g : Y → Y') :
    entropicGibbsFactor (fun p : X × Y ↦ c (f p.1, g p.2)) ε (φ ∘ f) (ψ ∘ g) =
      fun p ↦ entropicGibbsFactor c ε φ ψ (f p.1, g p.2) := by
  funext p; by_cases hz : c (f p.1, g p.2) = ∞ <;> simp [hz]

/-- **Pullback invariance of the entropic dual objective.** -/
theorem entropicDualValue_map_eq {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {c : X' × Y' → ℝ≥0∞} (hc : Measurable c)
    {ε : ℝ≥0} {f : X → X'} (hf : Measurable f) {g : Y → Y'} (hg : Measurable g)
    {φ : X' → ℝ} {ψ : Y' → ℝ}
    (hφ : AEStronglyMeasurable φ (μ.map f)) (hψ : AEStronglyMeasurable ψ (ν.map g)) :
    entropicDualValue c ε (μ.map f) (ν.map g) φ ψ =
      entropicDualValue (fun p ↦ c (f p.1, g p.2)) ε μ ν (φ ∘ f) (ψ ∘ g) := by
  let φ₀ : X' → ℝ := hφ.aemeasurable.mk φ
  let ψ₀ : Y' → ℝ := hψ.aemeasurable.mk ψ
  have hφ₀_meas : Measurable φ₀ := hφ.aemeasurable.measurable_mk
  have hψ₀_meas : Measurable ψ₀ := hψ.aemeasurable.measurable_mk
  have hφ₀_ae : φ =ᵐ[μ.map f] φ₀ := hφ.aemeasurable.ae_eq_mk
  have hψ₀_ae : ψ =ᵐ[ν.map g] ψ₀ := hψ.aemeasurable.ae_eq_mk
  have hφ_comp := (hf.measurePreserving μ).quasiMeasurePreserving.ae_eq_comp hφ₀_ae
  have hψ_comp := (hg.measurePreserving ν).quasiMeasurePreserving.ae_eq_comp hψ₀_ae
  have hint_gibbs :
      ∫ z, (entropicGibbsFactor c ε φ₀ ψ₀ z - 1) ∂(μ.prod ν).map (Prod.map f g) =
        ∫ p, (entropicGibbsFactor (fun p ↦ c (f p.1, g p.2)) ε (φ₀ ∘ f) (ψ₀ ∘ g) p - 1)
          ∂μ.prod ν := by
    rw [integral_map (hf.prodMap hg).aemeasurable
      (f := fun z ↦ entropicGibbsFactor c ε φ₀ ψ₀ z - 1)
      ((measurable_entropicGibbsFactor hc hφ₀_meas hψ₀_meas).sub
        measurable_const).aestronglyMeasurable]
    simp_rw [entropicGibbsFactor_comp_prodMap]; rfl
  rw [entropicDualValue_congr_ae hφ₀_ae hψ₀_ae, entropicDualValue_congr_ae hφ_comp hψ_comp,
    entropicDualValue_def, entropicDualValue_def, kantorovichDualValue_def,
    kantorovichDualValue_def, integral_map hf.aemeasurable hφ₀_meas.aestronglyMeasurable,
    integral_map hg.aemeasurable hψ₀_meas.aestronglyMeasurable, Measure.map_prod_map μ ν hf hg,
    hint_gibbs]
  rfl

end PullbackInvariance

/-! ### 2. Cost scaling and Lipschitz contraction of entropic transport -/

section LipschitzContraction

/-- Pointwise domination `c₁ ≤ a * c₂` (`a ≠ ∞`) scales `TauCeti.entropicTransportCost` by at most
`max a 1`. -/
theorem entropicTransportCost_le_max_mul_of_le_mul {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {c₁ c₂ : X × Y → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : a ≠ ∞) (hc : ∀ z, c₁ z ≤ a * c₂ z) (ε : ℝ≥0) (μ : Measure X) (ν : Measure Y) :
    entropicTransportCost c₁ ε μ ν ≤ max a 1 * entropicTransportCost c₂ ε μ ν := by
  set M : ℝ≥0∞ := max a 1
  have hM0 : M ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_right a 1))
  have hMtop : M ≠ ∞ := (max_lt_iff.2 ⟨ha.lt_top, ENNReal.one_lt_top⟩).ne
  rw [entropicTransportCost_def, entropicTransportCost_def, ENNReal.mul_iInf_of_ne hM0 hMtop]
  refine iInf_mono fun π ↦ ?_
  by_cases hπ : IsCoupling π μ ν
  · simp only [hπ, iInf_pos, mul_add]
    refine add_le_add ?_ (le_mul_of_one_le_left zero_le (le_max_right a 1))
    rw [← lintegral_const_mul' M _ hMtop]
    exact lintegral_mono fun z ↦ (hc z).trans (mul_le_mul_of_nonneg_right (le_max_left a 1) zero_le)
  · simp [hπ, ENNReal.mul_top hM0]

/-- **Lipschitz contraction of `p`-power extended-metric entropic transport.** -/
theorem entropicTransportCost_edist_rpow_map_le {X Y : Type*}
    [MeasurableSpace X] [PseudoEMetricSpace X] [MeasurableSpace Y] [PseudoEMetricSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : ℝ} (hp : 0 ≤ p)
    {ε K : ℝ≥0} {T : X → Y} (hT : Measurable T) (hLip : LipschitzWith K T) :
    entropicTransportCost (fun z : Y × Y ↦ edist z.1 z.2 ^ p) ε (μ.map T) (ν.map T) ≤
      max ((K : ℝ≥0∞) ^ p) 1 *
        entropicTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) ε μ ν := by
  refine (entropicTransportCost_map_le hT hT).trans
    (entropicTransportCost_le_max_mul_of_le_mul
      (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.coe_ne_top) (fun z ↦ ?_) ε μ ν)
  exact (ENNReal.rpow_le_rpow (hLip.edist_le_mul z.1 z.2) hp).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ hp)

/-- **Lipschitz contraction of quadratic metric entropic transport.** -/
theorem entropicTransportCost_ofReal_dist_sq_map_le {X Y : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [MeasurableSpace Y] [PseudoMetricSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε K : ℝ≥0} {T : X → Y}
    (hT : Measurable T) (hLip : LipschitzWith K T) :
    entropicTransportCost (fun z : Y × Y ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) ε
        (μ.map T) (ν.map T) ≤
      ENNReal.ofReal (max ((K : ℝ) ^ 2) 1) *
        entropicTransportCost (fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) ε μ ν := by
  have hmax : ENNReal.ofReal (max ((K : ℝ) ^ 2) 1) = max (ENNReal.ofReal ((K : ℝ) ^ 2)) 1 := by
    rcases le_total ((K : ℝ) ^ 2) 1 with hle | hge
    · rw [max_eq_right hle, ENNReal.ofReal_one,
        max_eq_right (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hle)]
    · rw [max_eq_left hge, max_eq_left (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hge)]
  rw [hmax]
  refine (entropicTransportCost_map_le hT hT).trans
    (entropicTransportCost_le_max_mul_of_le_mul ENNReal.ofReal_ne_top (fun z ↦ ?_) ε μ ν)
  rw [← ENNReal.ofReal_mul (sq_nonneg (K : ℝ))]
  exact ENNReal.ofReal_le_ofReal
    ((pow_le_pow_left₀ dist_nonneg (hLip.dist_le_mul z.1 z.2) 2).trans_eq (mul_pow _ _ 2))

end LipschitzContraction

/-! ### 3. Sinkhorn divergence upper bounds and Lipschitz stability -/

section SinkhornBounds

/-- The Sinkhorn divergence never exceeds the real part of `TauCeti.entropicTransportCost`. -/
theorem sinkhornDivergence_le_toReal_entropicTransportCost {X : Type*} [MeasurableSpace X]
    (c : X × X → ℝ≥0∞) (ε : ℝ≥0) (μ ν : Measure X) :
    sinkhornDivergence c ε μ ν ≤ (entropicTransportCost c ε μ ν).toReal := by
  rw [sinkhornDivergence_def]
  linarith [ENNReal.toReal_nonneg (a := entropicTransportCost c ε μ μ),
    ENNReal.toReal_nonneg (a := entropicTransportCost c ε ν ν)]

/-- **Lipschitz upper bound for the `p`-power Sinkhorn divergence.** -/
theorem sinkhornDivergence_edist_rpow_map_le {X Y : Type*}
    [MeasurableSpace X] [PseudoEMetricSpace X] [MeasurableSpace Y] [PseudoEMetricSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : ℝ} (hp : 0 ≤ p)
    {ε K : ℝ≥0} {T : X → Y} (hT : Measurable T) (hLip : LipschitzWith K T)
    (hfin : entropicTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) ε μ ν ≠ ∞) :
    sinkhornDivergence (fun z : Y × Y ↦ edist z.1 z.2 ^ p) ε (μ.map T) (ν.map T) ≤
      max ((K : ℝ) ^ p) 1 *
        (entropicTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) ε μ ν).toReal := by
  have hKp_top : (K : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp ENNReal.coe_ne_top
  have hMtop : max ((K : ℝ≥0∞) ^ p) 1 ≠ ∞ := (max_lt_iff.2 ⟨hKp_top.lt_top, ENNReal.one_lt_top⟩).ne
  have hK : ((K : ℝ≥0∞) ^ p).toReal = (K : ℝ) ^ p := by
    rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal]
  have htoReal : (max ((K : ℝ≥0∞) ^ p) 1).toReal = max ((K : ℝ) ^ p) 1 := by
    rcases le_total ((K : ℝ≥0∞) ^ p) 1 with hle | hge
    · rw [max_eq_right hle,
        max_eq_right (by simpa [hK] using ENNReal.toReal_mono ENNReal.one_ne_top hle),
        ENNReal.toReal_one]
    · rw [max_eq_left hge, max_eq_left (by simpa [hK] using ENNReal.toReal_mono hKp_top hge), hK]
  refine (sinkhornDivergence_le_toReal_entropicTransportCost _ ε _ _).trans ?_
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hMtop hfin)
    (entropicTransportCost_edist_rpow_map_le hp hT hLip)).trans_eq ?_
  rw [ENNReal.toReal_mul, htoReal]

/-- **Lipschitz upper bound for the quadratic Sinkhorn divergence.** -/
theorem sinkhornDivergence_ofReal_dist_sq_map_le {X Y : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [MeasurableSpace Y] [PseudoMetricSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε K : ℝ≥0} {T : X → Y}
    (hT : Measurable T) (hLip : LipschitzWith K T)
    (hfin :
      entropicTransportCost (fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) ε μ ν ≠ ∞) :
    sinkhornDivergence (fun z : Y × Y ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) ε
        (μ.map T) (ν.map T) ≤
      max ((K : ℝ) ^ 2) 1 *
        (entropicTransportCost
          (fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) ε μ ν).toReal := by
  refine (sinkhornDivergence_le_toReal_entropicTransportCost _ ε _ _).trans ?_
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (entropicTransportCost_ofReal_dist_sq_map_le hT hLip)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans (le_max_right _ _))]

end SinkhornBounds

/-! ### 4. Dirac evaluations and sharpness in both Lipschitz regimes (`K ≥ 1` and `0 < K < 1`) -/

section DiracAndSharpness

/-- For a Dirac source `δ_x` and probability target `ν`, `TauCeti.entropicTransportCost` equals
`∫⁻ y, c (x, y) ∂ν`. -/
theorem entropicTransportCost_dirac_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : Measurable c) (ε : ℝ≥0) (x : X) (ν : Measure Y)
    [IsProbabilityMeasure ν] :
    entropicTransportCost c ε (Measure.dirac x) ν = ∫⁻ y, c (x, y) ∂ν := by
  have hprod : (Measure.dirac x).prod ν = ν.map (Prod.mk x) := Measure.dirac_prod (ν := ν) x
  refine le_antisymm ((entropicTransportCost_le_lintegral_prod c ε).trans_eq
    (by rw [hprod, lintegral_map hc measurable_prodMk_left]))
    (le_entropicTransportCost fun π hπ ↦ ?_)
  rw [hπ.eq_map_prodMk, ← hprod, klDiv_self, mul_zero, add_zero, hprod,
    lintegral_map hc measurable_prodMk_left]

/-- For a probability source `μ` and Dirac target `δ_y`, `TauCeti.entropicTransportCost` equals
`∫⁻ x, c (x, y) ∂μ`. -/
theorem entropicTransportCost_dirac_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : Measurable c) (ε : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (y : Y) :
    entropicTransportCost c ε μ (Measure.dirac y) = ∫⁻ x, c (x, y) ∂μ := by
  have hprod : μ.prod (Measure.dirac y) = μ.map (fun x ↦ (x, y)) := Measure.prod_dirac (μ := μ) y
  refine le_antisymm ((entropicTransportCost_le_lintegral_prod c ε).trans_eq
    (by rw [hprod, lintegral_map hc measurable_prodMk_right]))
    (le_entropicTransportCost fun π hπ ↦ ?_)
  have hπeq : π = μ.map (fun x ↦ (x, y)) := by
    calc
      π = (π.map Prod.swap).map Prod.swap := by
        rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
      _ = (μ.map (Prod.mk y)).map Prod.swap := by rw [hπ.swap.eq_map_prodMk]
      _ = μ.map (fun x ↦ (x, y)) := by
        rw [Measure.map_map measurable_swap measurable_prodMk_left]; rfl
  rw [hπeq, ← hprod, klDiv_self, mul_zero, add_zero, hprod,
    lintegral_map hc measurable_prodMk_right]

/-- Between Dirac measures `δ_x` and `δ_y`, `TauCeti.entropicTransportCost` equals `c (x, y)`. -/
theorem entropicTransportCost_dirac_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : Measurable c) (ε : ℝ≥0) (x : X) (y : Y) :
    entropicTransportCost c ε (Measure.dirac x) (Measure.dirac y) = c (x, y) := by
  rw [entropicTransportCost_dirac_left hc ε x (Measure.dirac y),
    lintegral_dirac' y (f := fun y' ↦ c (x, y')) (hc.comp measurable_prodMk_left)]

/-- Between two Dirac measures `δ_x` and `δ_y`, `TauCeti.sinkhornDivergence` equals the debiased
pointwise cost `(c (x, y)).toReal - (c (x, x)).toReal / 2 - (c (y, y)).toReal / 2`. -/
theorem sinkhornDivergence_dirac_dirac {X : Type*} [MeasurableSpace X]
    {c : X × X → ℝ≥0∞} (hc : Measurable c) (ε : ℝ≥0) (x y : X) :
    sinkhornDivergence c ε (Measure.dirac x) (Measure.dirac y) =
      (c (x, y)).toReal - (c (x, x)).toReal / 2 - (c (y, y)).toReal / 2 := by
  simp only [sinkhornDivergence_def, entropicTransportCost_dirac_dirac hc ε]

/-- **Concrete evaluation and `K ≥ 1` sharpness on `ℝ`** for `δ_0`, `δ_1` under `x ↦ a * x`. -/
theorem entropicTransportCost_ofReal_dist_sq_dirac_mul_real (a : ℝ) (ε : ℝ≥0) :
    let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)
    let T : ℝ → ℝ := fun x ↦ a * x
    entropicTransportCost c ε (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) =
        ENNReal.ofReal 1 ∧
      entropicTransportCost c ε ((Measure.dirac (0 : ℝ)).map T) ((Measure.dirac (1 : ℝ)).map T) =
        ENNReal.ofReal (a ^ 2) ∧
      sinkhornDivergence c ε ((Measure.dirac (0 : ℝ)).map T) ((Measure.dirac (1 : ℝ)).map T) =
        a ^ 2 := by
  intro c T
  have hc : Measurable c := by fun_prop
  have hT : Measurable T := by fun_prop
  rw [Measure.map_dirac' hT, Measure.map_dirac' hT, entropicTransportCost_dirac_dirac hc,
    entropicTransportCost_dirac_dirac hc, sinkhornDivergence_dirac_dirac hc]
  simp only [c, T, mul_zero, mul_one, dist_zero_left, Real.norm_eq_abs, sq_abs, dist_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero,
    ENNReal.toReal_zero, zero_div, sub_zero, one_pow, ENNReal.toReal_ofReal (sq_nonneg a), and_self]

private def twoPointMeasure (b : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac b

private theorem isProbabilityMeasure_twoPointMeasure (b : ℝ) :
    IsProbabilityMeasure (twoPointMeasure b) :=
  ⟨by simp [twoPointMeasure, ENNReal.inv_two_add_inv_two]⟩

private theorem entropicTransportCost_twoPointMeasure_self_le_log_two {b : ℝ} (hb : b ≠ 0) :
    entropicTransportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) 1
      (twoPointMeasure b) (twoPointMeasure b) ≤ ENNReal.ofReal (Real.log 2) := by
  let μ := twoPointMeasure b
  have : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointMeasure b
  let f : ℝ × ℝ → ℝ≥0∞ := fun z ↦ if z.1 = z.2 then 2 else 0
  have hf_meas : Measurable f :=
    Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
      measurable_const measurable_const
  have hint_μ (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ x, g x ∂μ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * g 0 + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * g b := by
    simp [μ, twoPointMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hg,
      ENNReal.smul_def]
  have hsupp : ∀ᵐ x ∂μ, x = 0 ∨ x = b := by rw [ae_iff]; simp [μ, twoPointMeasure]
  have hrow : ∀ᵐ x ∂μ, ∫⁻ y, f (x, y) ∂μ = 1 := by
    filter_upwards [hsupp] with x hx
    rw [hint_μ (fun y ↦ f (x, y)) (hf_meas.comp (measurable_const.prodMk measurable_id))]
    rcases hx with rfl | rfl <;>
      simp [f, hb, hb.symm, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hcol : ∀ᵐ y ∂μ, ∫⁻ x, f (x, y) ∂μ = 1 := by simpa only [f, eq_comm] using hrow
  let π := (μ.prod μ).withDensity f
  have hπ : IsCoupling π μ μ :=
    isCoupling_withDensity_of_lintegral_eq rfl hf_meas.aemeasurable hrow hcol
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hcost : ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π = 0 := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hf_meas (by fun_prop)]
    refine (lintegral_eq_zero_iff (by fun_prop)).2 (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z.1 = z.2 <;> simp [f, hz]
  have hkl : klDiv π (μ.prod μ) = ENNReal.ofReal (Real.log 2) := by
    rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
    have hrn := Measure.rnDeriv_withDensity (μ.prod μ) hf_meas
    let g₀ : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (klFun (f z).toReal)
    have hg₀ : Measurable g₀ := by fun_prop
    have hcongr :
        (fun z ↦ ENNReal.ofReal (klFun (π.rnDeriv (μ.prod μ) z).toReal)) =ᵐ[μ.prod μ] g₀ :=
      hrn.mono fun z hz ↦ by dsimp only [π, g₀]; rw [hz]
    rw [lintegral_congr_ae hcongr, lintegral_prod g₀ hg₀.aemeasurable,
      hint_μ (fun x ↦ ∫⁻ y, g₀ (x, y) ∂μ) hg₀.lintegral_prod_right',
      hint_μ (fun y ↦ g₀ (0, y)) (hg₀.comp (measurable_const.prodMk measurable_id)),
      hint_μ (fun y ↦ g₀ (b, y)) (hg₀.comp (measurable_const.prodMk measurable_id))]
    have hkl2 : klFun 2 = 2 * Real.log 2 - 1 := by simp [klFun]; ring
    have hkl0 : klFun 0 = 1 := by simp [klFun]
    have hlog2 : 0 ≤ 2 * Real.log 2 - 1 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h
      have hexph : Real.exp (1 / 2) ≤ 2 :=
        (inv_le_inv₀ two_pos (Real.exp_pos _)).1 (by linarith)
      linarith [(Real.le_log_iff_exp_le two_pos).2 hexph]
    simp only [g₀, f, ↓reduceIte, hb, hb.symm, ENNReal.toReal_ofNat, ENNReal.toReal_zero, hkl2,
      hkl0]
    have h2inv : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num
    rw [h2inv, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact (entropicTransportCost_le hπ _ 1).trans_eq (by rw [hcost, hkl]; simp)

private theorem integral_twoPointMeasure (b : ℝ) {g : ℝ → ℝ} {M : ℝ} (hg : Measurable g)
    (hgM : ∀ x, ‖g x‖ ≤ M) :
    ∫ x, g x ∂twoPointMeasure b = (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g b := by
  have hi₀ : Integrable g ((2⁻¹ : ℝ≥0) • Measure.dirac 0) :=
    .of_bound hg.aestronglyMeasurable M (ae_of_all _ hgM)
  have hi₁ : Integrable g ((2⁻¹ : ℝ≥0) • Measure.dirac b) :=
    .of_bound hg.aestronglyMeasurable M (ae_of_all _ hgM)
  rw [twoPointMeasure, integral_add_measure hi₀ hi₁, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  norm_num [NNReal.smul_def]

/-- **Sharpness of `max ((K : ℝ) ^ 2) 1` in the contractive regime `0 < K < 1`.** -/
theorem exists_lt_entropicTransportCost_ofReal_dist_sq_map_of_lt_one :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (K : ℝ≥0) (T : ℝ → ℝ),
      0 < K ∧ K < 1 ∧ Measurable T ∧ LipschitzWith K T ∧
      entropicTransportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) 1 μ μ ≠ ∞ ∧
      ENNReal.ofReal ((K : ℝ) ^ 2) *
          entropicTransportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) 1 μ μ <
        entropicTransportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) 1
          (μ.map T) (μ.map T) := by
  let μ : Measure ℝ := twoPointMeasure 2
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointMeasure 2
  let K : ℝ≥0 := 2⁻¹
  let T : ℝ → ℝ := fun x ↦ (2⁻¹ : ℝ) * x
  let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)
  have hc_meas : Measurable c := by fun_prop
  have hT_meas : Measurable T := by fun_prop
  have hT_lip : LipschitzWith K T :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [K, T, dist_eq_norm, ← mul_sub, norm_mul]
  have hmap : μ.map T = twoPointMeasure 1 := by
    rw [show μ = twoPointMeasure 2 from rfl, twoPointMeasure, Measure.map_add _ _ hT_meas]
    simp only [Measure.map_smul _ hT_meas.aemeasurable, Measure.map_dirac' hT_meas, twoPointMeasure]
    norm_num [T]
  have hupper : entropicTransportCost c 1 μ μ ≤ ENNReal.ofReal (Real.log 2) :=
    entropicTransportCost_twoPointMeasure_self_le_log_two two_ne_zero
  let ν : Measure ℝ := twoPointMeasure 1
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPointMeasure 1
  let a : ℝ := Real.log (2 / (1 + Real.exp (-1))) / 2
  have hden_pos : 0 < 1 + Real.exp (-1) := by positivity
  have harg_pos : 0 < 2 / (1 + Real.exp (-1)) := div_pos two_pos hden_pos
  have hdual_le := ofReal_entropicDualValue_le_entropicTransportCost (μ := ν) (ν := ν) (c := c)
    (ε := 1) (φ := fun _ ↦ a) (ψ := fun _ ↦ a) hc_meas.aemeasurable one_ne_zero
    (integrable_const a) (integrable_const a)
    (integrable_entropicGibbsFactor_of_le hc_meas measurable_const measurable_const
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl))
  have hdual_val : entropicDualValue c 1 ν ν (fun _ ↦ a) (fun _ ↦ a) = 2 * a := by
    rw [entropicDualValue_def, kantorovichDualValue_def]
    have hexp_eq : ∫ z, (entropicGibbsFactor c 1 (fun _ ↦ a) (fun _ ↦ a) z - 1) ∂ν.prod ν = 0 := by
      have hgf_eq : entropicGibbsFactor c 1 (fun _ ↦ a) (fun _ ↦ a) =
          fun z : ℝ × ℝ ↦ Real.exp (a + a - dist z.1 z.2 ^ 2) := by
        rw [entropicGibbsFactor_eq_exp_of_forall_ne_top fun _ ↦ ENNReal.ofReal_ne_top]
        funext z; simp
      have hgf_bound (z : ℝ × ℝ) : ‖Real.exp (a + a - dist z.1 z.2 ^ 2) - 1‖ ≤
          Real.exp (a + a) + 1 := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (by norm_num))
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
        linarith [sq_nonneg (dist z.1 z.2)]
      have hint : Integrable (fun z : ℝ × ℝ ↦ Real.exp (a + a - dist z.1 z.2 ^ 2) - 1)
          (ν.prod ν) := .of_bound (by fun_prop) (Real.exp (a + a) + 1) (ae_of_all _ hgf_bound)
      simp_rw [hgf_eq]
      rw [integral_prod _ hint]
      have hslice (x : ℝ) :
          ∫ y, (Real.exp (a + a - dist x y ^ 2) - 1) ∂ν =
            (1 / 2 : ℝ) * (Real.exp (a + a - dist x 0 ^ 2) - 1) +
              (1 / 2 : ℝ) * (Real.exp (a + a - dist x 1 ^ 2) - 1) :=
        integral_twoPointMeasure 1 (by fun_prop) fun y ↦ hgf_bound (x, y)
      simp_rw [hslice]
      rw [integral_twoPointMeasure 1 (M := Real.exp (a + a) + 1) (by fun_prop) fun x ↦ by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h0 := hgf_bound (x, 0); have h1 := hgf_bound (x, 1); norm_num at *; linarith]
      norm_num [dist_self]
      have h2a : a + a = Real.log (2 / (1 + Real.exp (-1))) := by dsimp [a]; ring
      rw [h2a, Real.exp_sub, Real.exp_log harg_pos, Real.exp_neg]
      field_simp [hden_pos.ne', (Real.exp_pos 1).ne']; ring
    rw [hexp_eq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, NNReal.coe_one, mul_zero,
      sub_zero]
    ring
  have hstrict_real : ((K : ℝ) ^ 2) * Real.log 2 < 2 * a := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexpm1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact ((inv_le_inv₀ (Real.exp_pos 1) two_pos).2 hexp1).trans_eq (by norm_num)
    have h43 : (4 : ℝ) / 3 ≤ 2 / (1 + Real.exp (-1)) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
    have hpow : Real.exp (((K : ℝ) ^ 2) * Real.log 2) ^ 4 < Real.exp (2 * a) ^ 4 := by
      have h1 : Real.exp (((K : ℝ) ^ 2) * Real.log 2) ^ 4 = 2 := by
        rw [← Real.exp_natCast_mul, show (4 : ℕ) * (((K : ℝ) ^ 2) * Real.log 2) = Real.log 2 by
          simp [K]; ring, Real.exp_log two_pos]
      have h2 : (4 / 3 : ℝ) ^ 4 ≤ Real.exp (2 * a) ^ 4 := by
        rw [show 2 * a = Real.log (2 / (1 + Real.exp (-1))) by dsimp [a]; ring,
          Real.exp_log harg_pos]
        exact pow_le_pow_left₀ (by norm_num) h43 4
      linarith [show (2 : ℝ) < (4 / 3 : ℝ) ^ 4 by norm_num]
    have hexp_lt : Real.exp (((K : ℝ) ^ 2) * Real.log 2) < Real.exp (2 * a) := by
      by_contra! hge; exact hpow.not_ge (pow_le_pow_left₀ (Real.exp_pos _).le hge 4)
    exact Real.exp_lt_exp.1 hexp_lt
  refine ⟨μ, hμ_prob, K, T, by norm_num [K], by norm_num [K], hT_meas, hT_lip,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper, ?_⟩
  calc
    ENNReal.ofReal ((K : ℝ) ^ 2) * entropicTransportCost c 1 μ μ
        ≤ ENNReal.ofReal ((K : ℝ) ^ 2) * ENNReal.ofReal (Real.log 2) := by gcongr
    _ = ENNReal.ofReal (((K : ℝ) ^ 2) * Real.log 2) := (ENNReal.ofReal_mul (sq_nonneg _)).symm
    _ < ENNReal.ofReal (2 * a) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num)))).2 hstrict_real
    _ = ENNReal.ofReal (entropicDualValue c 1 ν ν (fun _ ↦ a) (fun _ ↦ a)) := by rw [hdual_val]
    _ ≤ entropicTransportCost c 1 (μ.map T) (μ.map T) := by rwa [hmap]

end DiracAndSharpness

end MeasureTheory
