module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Leg

import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.Prod.Lp
import TauCeti.MeasureTheory.Integral.Prod.MulLog
import TauCeti.MeasureTheory.Integral.Prod.Support
import TauCeti.MeasureTheory.Integral.Prod.Swap
import TauCeti.MeasureTheory.Integral.Prod.WeightedSeries

/-!
# Threefold Fubini Hilbert Tensor Unitary and Sweedler Leg Conjugation

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module constructs the right-associated
threefold Fubini Hilbert tensor unitary
`HilbertTensor 𝕜 (Lp 𝕜 2 μ) (HilbertTensor 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 κ)) ≃ₗᵢ[𝕜]`
`Lp 𝕜 2 (μ.prod (ν.prod κ))` on `SigmaFinite` measures, establishes its pure-tensor evaluations,
`swap23` coherence, and measure-preserving leg-action maps, and proves conjugation formulas for
`leg12`, `leg23`, and `leg13` (and their isometric equivalence counterparts `leg12Isometry`,
`leg23Isometry`, and `leg13Isometry`) of transported measure-preserving pullbacks.

## Main declarations

* `HilbertTensor.fubiniThreeIsometry`, `HilbertTensor.fubiniThreeIsometry_def`,
  `HilbertTensor.fubiniThreeIsometry_tmul`, `HilbertTensor.fubiniThreeIsometry_symm_prodMul`,
  `HilbertTensor.coeFn_fubiniThreeIsometry_tmul`: the right-associated threefold Fubini unitary,
  pure-tensor evaluations, inverse formula, and almost-everywhere representative.
* `HilbertTensor.measurePreserving_leg12Map`, `HilbertTensor.measurePreserving_leg23Map`,
  `HilbertTensor.measurePreserving_leg13Map`: measure-preserving threefold coordinate leg actions
  induced by binary measure-preserving maps on product spaces.
* `HilbertTensor.swap23_trans_fubiniThreeIsometry`: coherence of `HilbertTensor.swap23` with
  `fubiniThreeIsometry` and pullback along `Prod.map id Prod.swap`.
* `HilbertTensor.fubiniThreeIsometry_conj_leg12_compMeasurePreserving`,
  `HilbertTensor.fubiniThreeIsometry_conj_leg23_compMeasurePreserving`,
  `HilbertTensor.fubiniThreeIsometry_conj_leg13_compMeasurePreserving`: continuous linear operator
  conjugation formulas transporting `leg12`, `leg23`, and `leg13` of measure-preserving pullbacks
  into `Lp.compMeasurePreserving` along the corresponding threefold coordinate leg actions.
* `HilbertTensor.fubiniThreeIsometry_leg12Isometry_compMeasurePreservingEquiv`,
  `HilbertTensor.fubiniThreeIsometry_leg23Isometry_compMeasurePreservingEquiv`,
  `HilbertTensor.fubiniThreeIsometry_leg13Isometry_compMeasurePreservingEquiv`: linear isometric
  equivalence leg conjugation formulas for almost-everywhere invertible measure-preserving
  pullbacks.
-/

public section

open MeasureTheory

namespace HilbertTensor

/-! ### Right-associated threefold Fubini unitary and Sweedler leg conjugation -/

section ThreefoldFubini

variable (𝕜 : Type*) [RCLike 𝕜] {α β γ : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  (μ : Measure α) (ν : Measure β) (κ : Measure γ)
  [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite κ]

/-- The right-associated threefold Fubini Hilbert tensor unitary
$\mathcal{F}_{\mu, \nu, \kappa} = \mathcal{F}_{\mu, \nu \otimes \kappa} \circ
(\mathrm{id} \mathbin{\widehat{\otimes}}_{\mathrm{iso}} \mathcal{F}_{\nu, \kappa})$ identifying
`HilbertTensor 𝕜 (Lp 𝕜 2 μ) (HilbertTensor 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 κ))` with
`Lp 𝕜 2 (μ.prod (ν.prod κ))`. -/
noncomputable def fubiniThreeIsometry :
    HilbertTensor 𝕜 (Lp 𝕜 2 μ) (HilbertTensor 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 κ)) ≃ₗᵢ[𝕜]
      Lp 𝕜 2 (μ.prod (ν.prod κ)) :=
  (congrIsometry (.refl 𝕜 (Lp 𝕜 2 μ)) (fubiniIsometry 𝕜 ν κ)).trans
    (fubiniIsometry 𝕜 μ (ν.prod κ))

/-- Definitional unfolding of `fubiniThreeIsometry` as the composition of
`congrIsometry (.refl 𝕜 (Lp 𝕜 2 μ)) (fubiniIsometry 𝕜 ν κ)` and `fubiniIsometry 𝕜 μ (ν.prod κ)`. -/
theorem fubiniThreeIsometry_def :
    fubiniThreeIsometry 𝕜 μ ν κ =
      (congrIsometry (.refl 𝕜 (Lp 𝕜 2 μ)) (fubiniIsometry 𝕜 ν κ)).trans
        (fubiniIsometry 𝕜 μ (ν.prod κ)) := by
  rfl

variable {𝕜 μ ν κ}

/-- On right-associated completed pure tensors, `fubiniThreeIsometry` evaluates to the iterated
pointwise product `Lp.prodMul f₁ (Lp.prodMul f₂ f₃)`. -/
@[simp, grind =]
theorem fubiniThreeIsometry_tmul (f₁ : Lp 𝕜 2 μ) (f₂ : Lp 𝕜 2 ν) (f₃ : Lp 𝕜 2 κ) :
    fubiniThreeIsometry 𝕜 μ ν κ (tmul 𝕜 f₁ (tmul 𝕜 f₂ f₃)) =
      Lp.prodMul f₁ (Lp.prodMul f₂ f₃) := by
  simp [fubiniThreeIsometry_def, LinearIsometryEquiv.coe_refl]

/-- Inverse of `fubiniThreeIsometry` on iterated pointwise products. -/
@[simp, grind =]
theorem fubiniThreeIsometry_symm_prodMul (f₁ : Lp 𝕜 2 μ) (f₂ : Lp 𝕜 2 ν) (f₃ : Lp 𝕜 2 κ) :
    (fubiniThreeIsometry 𝕜 μ ν κ).symm (Lp.prodMul f₁ (Lp.prodMul f₂ f₃)) =
      tmul 𝕜 f₁ (tmul 𝕜 f₂ f₃) := by
  apply (fubiniThreeIsometry 𝕜 μ ν κ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, fubiniThreeIsometry_tmul]

/-- Almost-everywhere representative of `fubiniThreeIsometry` on iterated pure tensors. -/
theorem coeFn_fubiniThreeIsometry_tmul (f₁ : Lp 𝕜 2 μ) (f₂ : Lp 𝕜 2 ν) (f₃ : Lp 𝕜 2 κ) :
    ⇑(fubiniThreeIsometry 𝕜 μ ν κ (tmul 𝕜 f₁ (tmul 𝕜 f₂ f₃))) =ᵐ[μ.prod (ν.prod κ)]
      fun p : α × (β × γ) ↦ f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2) := by
  rw [fubiniThreeIsometry_tmul]
  have hgh : ∀ᵐ p : α × (β × γ) ∂μ.prod (ν.prod κ),
      Lp.prodMul f₂ f₃ p.2 = f₂ p.2.1 * f₃ p.2.2 :=
    TauCeti.ae_of_ae_snd (α := α) (μ := μ)
      (p := fun q : β × γ ↦ Lp.prodMul f₂ f₃ q = f₂ q.1 * f₃ q.2) (Lp.coeFn_prodMul f₂ f₃)
  filter_upwards [Lp.coeFn_prodMul f₁ (Lp.prodMul f₂ f₃), hgh] with p hp1 hp2
  rw [hp1, hp2]

/-- Measure-preserving action of `(a, (b, c)) ↦ ((σ₁₂ (a, b)).1, ((σ₁₂ (a, b)).2, c))` induced by
a measure-preserving map `σ₁₂ : α × β → α' × β'`. -/
theorem measurePreserving_leg12Map {α' β' : Type*}
    [MeasurableSpace α'] [MeasurableSpace β'] {μ' : Measure α'} {ν' : Measure β'}
    [SFinite ν'] {σ₁₂ : α × β → α' × β'}
    (hσ₁₂ : MeasurePreserving σ₁₂ (μ.prod ν) (μ'.prod ν')) :
    MeasurePreserving
      (fun p : α × (β × γ) ↦ ((σ₁₂ (p.1, p.2.1)).1, ((σ₁₂ (p.1, p.2.1)).2, p.2.2)))
      (μ.prod (ν.prod κ)) (μ'.prod (ν'.prod κ)) := by
  have heq :
      (fun p : α × (β × γ) ↦ ((σ₁₂ (p.1, p.2.1)).1, ((σ₁₂ (p.1, p.2.1)).2, p.2.2))) =
        (MeasurableEquiv.prodAssoc : (α' × β') × γ ≃ᵐ α' × (β' × γ)) ∘
          Prod.map σ₁₂ id ∘
          (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × (β × γ)).symm := by
    funext ⟨a, b, c⟩
    rfl
  rw [heq]
  exact (measurePreserving_prodAssoc μ' ν' κ).comp
    ((hσ₁₂.prod (MeasurePreserving.id κ)).comp
      ((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc))

/-- Measure-preserving action of `Prod.map id σ₂₃ : (a, (b, c)) ↦ (a, σ₂₃ (b, c))` induced by a
measure-preserving map `σ₂₃ : β × γ → β' × γ'`. -/
theorem measurePreserving_leg23Map {β' γ' : Type*}
    [MeasurableSpace β'] [MeasurableSpace γ'] {ν' : Measure β'} {κ' : Measure γ'}
    {σ₂₃ : β × γ → β' × γ'} (hσ₂₃ : MeasurePreserving σ₂₃ (ν.prod κ) (ν'.prod κ')) :
    MeasurePreserving (fun p : α × (β × γ) ↦ (p.1, σ₂₃ p.2))
      (μ.prod (ν.prod κ)) (μ.prod (ν'.prod κ')) :=
  (MeasurePreserving.id μ).prod hσ₂₃

/-- Measure-preserving action of `(a, (b, c)) ↦ ((σ₁₃ (a, c)).1, (b, (σ₁₃ (a, c)).2))` induced by
a measure-preserving map `σ₁₃ : α × γ → α' × γ'`. -/
theorem measurePreserving_leg13Map {α' γ' : Type*}
    [MeasurableSpace α'] [MeasurableSpace γ'] {μ' : Measure α'} {κ' : Measure γ'}
    [SFinite κ'] {σ₁₃ : α × γ → α' × γ'}
    (hσ₁₃ : MeasurePreserving σ₁₃ (μ.prod κ) (μ'.prod κ')) :
    MeasurePreserving
      (fun p : α × (β × γ) ↦ ((σ₁₃ (p.1, p.2.2)).1, (p.2.1, (σ₁₃ (p.1, p.2.2)).2)))
      (μ.prod (ν.prod κ)) (μ'.prod (ν.prod κ')) := by
  have heq :
      (fun p : α × (β × γ) ↦ ((σ₁₃ (p.1, p.2.2)).1, (p.2.1, (σ₁₃ (p.1, p.2.2)).2))) =
        Prod.map id Prod.swap ∘
          (fun p : α × (γ × β) ↦ ((σ₁₃ (p.1, p.2.1)).1, ((σ₁₃ (p.1, p.2.1)).2, p.2.2))) ∘
          Prod.map id Prod.swap := by
    funext ⟨a, b, c⟩
    rfl
  rw [heq]
  have hswap₁ : MeasurePreserving (Prod.map (id : α → α) (Prod.swap : β × γ → γ × β))
      (μ.prod (ν.prod κ)) (μ.prod (κ.prod ν)) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ))
  have hswap₂ : MeasurePreserving (Prod.map (id : α' → α') (Prod.swap : γ' × β → β × γ'))
      (μ'.prod (κ'.prod ν)) (μ'.prod (ν.prod κ')) := by
    have hswap_inner : MeasurePreserving (Prod.swap : γ' × β → β × γ') (κ'.prod ν) (ν.prod κ') :=
      Measure.measurePreserving_swap
    have hmeas : Measurable (Prod.map (id : α' → α') (Prod.swap : γ' × β → β × γ')) :=
      measurable_id.prodMap measurable_swap
    refine ⟨hmeas, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs), Measure.prod_apply hs]
    refine lintegral_congr fun a ↦ ?_
    have hsec : Prod.mk a ⁻¹' (Prod.map id Prod.swap ⁻¹' s) =
        Prod.swap ⁻¹' (Prod.mk a ⁻¹' s) := rfl
    rw [hsec, ← Measure.map_apply measurable_swap (measurable_prodMk_left hs), hswap_inner.map_eq]
  exact hswap₂.comp ((measurePreserving_leg12Map (κ := ν) hσ₁₃).comp hswap₁)

end ThreefoldFubini

section ThreefoldHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem conj_threefold_eq_of_tmul {E₁ F₁ G₁ E₂ F₂ G₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂]
    [NormedAddCommGroup M₁] [NormedSpace 𝕜 M₁]
    [NormedAddCommGroup M₂] [NormedSpace 𝕜 M₂]
    (e₂ : HilbertTensor 𝕜 E₂ (HilbertTensor 𝕜 F₂ G₂) ≃ₗᵢ[𝕜] M₂)
    (e₁ : HilbertTensor 𝕜 E₁ (HilbertTensor 𝕜 F₁ G₁) ≃ₗᵢ[𝕜] M₁)
    (L : HilbertTensor 𝕜 E₁ (HilbertTensor 𝕜 F₁ G₁) →L[𝕜]
      HilbertTensor 𝕜 E₂ (HilbertTensor 𝕜 F₂ G₂))
    (P : M₁ →L[𝕜] M₂)
    (h : ∀ (x : E₁) (y : F₁) (z : G₁),
      e₂ (L (tmul 𝕜 x (tmul 𝕜 y z))) = P (e₁ (tmul 𝕜 x (tmul 𝕜 y z)))) :
    e₂.toLinearIsometry.toContinuousLinearMap ∘L L ∘L
        e₁.symm.toLinearIsometry.toContinuousLinearMap = P := by
  have hext :
      e₂.toLinearIsometry.toContinuousLinearMap ∘L L =
        P ∘L e₁.toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold fun x y z ↦ by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      exact h x y z
  ext m
  have hm := DFunLike.congr_fun hext (e₁.symm m)
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] using hm

private theorem symm_trans_trans_eq_of_conj {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : X ≃ₗᵢ[𝕜] Y) (L : X ≃ₗᵢ[𝕜] X) (L' : X →L[𝕜] X)
    (E : Y ≃ₗᵢ[𝕜] Y) (P : Y →L[𝕜] Y)
    (hL : ∀ w, L w = L' w) (hE : ∀ g, E g = P g)
    (hconj : F.toLinearIsometry.toContinuousLinearMap ∘L L' ∘L
        F.symm.toLinearIsometry.toContinuousLinearMap = P) :
    F.symm.trans (L.trans F) = E := by
  ext g
  have hc := DFunLike.congr_fun hconj g
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] at hc
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hL, hc, ← hE]

private theorem conj_fubiniIsometry_clm_tmul {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    {μX : Measure X} {μY : Measure Y} {μX' : Measure X'} {μY' : Measure Y'}
    [SigmaFinite μX] [SigmaFinite μY] [SigmaFinite μX'] [SigmaFinite μY']
    {σ : X × Y → X' × Y'} (hσ : MeasurePreserving σ (μX.prod μY) (μX'.prod μY'))
    (f₁ : Lp 𝕜 2 μX') (f₂ : Lp 𝕜 2 μY') :
    ((fubiniIsometry 𝕜 μX μY).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (Lp.compMeasurePreservingₗᵢ 𝕜 σ hσ).toContinuousLinearMap ∘L
        (fubiniIsometry 𝕜 μX' μY').toLinearIsometry.toContinuousLinearMap)
        (tmul 𝕜 f₁ f₂) =
      (fubiniIsometry 𝕜 μX μY).symm
        (Lp.compMeasurePreserving σ hσ (Lp.prodMul f₁ f₂)) := by
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, fubiniIsometry_tmul,
    Lp.compMeasurePreservingₗᵢ_apply]

private theorem conj_fubiniIsometry_toContinuousLinearMap {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    [SigmaFinite μX] [SigmaFinite μY] {φ ψ : X × Y → X × Y}
    (hφ : MeasurePreserving φ (μX.prod μY) (μX.prod μY))
    (hψ : MeasurePreserving ψ (μX.prod μY) (μX.prod μY))
    (hφψ : φ ∘ ψ =ᵐ[μX.prod μY] id) :
    (((fubiniIsometry 𝕜 μX μY).trans
        ((Lp.compMeasurePreservingₗᵢEquiv 𝕜 hφ hψ hφψ).trans
          (fubiniIsometry 𝕜 μX μY).symm)) :
        HilbertTensor 𝕜 (Lp 𝕜 2 μX) (Lp 𝕜 2 μY) →L[𝕜]
          HilbertTensor 𝕜 (Lp 𝕜 2 μX) (Lp 𝕜 2 μY)) =
      (fubiniIsometry 𝕜 μX μY).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (Lp.compMeasurePreservingₗᵢ 𝕜 φ hφ).toContinuousLinearMap ∘L
        (fubiniIsometry 𝕜 μX μY).toLinearIsometry.toContinuousLinearMap := by
  ext u
  simp [fubiniIsometry_apply_eq_fubiniTensorEmbedding]

end ThreefoldHelpers

section ThreefoldLegConjugation

variable {𝕜 α β γ : Type*} [RCLike 𝕜]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {κ : Measure γ}
  [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite κ]

private theorem fubiniThreeIsometry_assocIsometry_tmul_symm
    (u : Lp 𝕜 2 (μ.prod ν)) (f₃ : Lp 𝕜 2 κ) :
    fubiniThreeIsometry 𝕜 μ ν κ
        (assocIsometry 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) (Lp 𝕜 2 κ)
          (tmul 𝕜 ((fubiniIsometry 𝕜 μ ν).symm u) f₃)) =
      Lp.compMeasurePreserving (MeasurableEquiv.prodAssoc).symm
        ((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc)
        (Lp.prodMul u f₃) := by
  have hu := DFunLike.congr_fun
    (assocIsometry_fubiniIsometry (𝕜 := 𝕜) (μ := μ) (ν := ν) (κ := κ))
    (tmul 𝕜 ((fubiniIsometry 𝕜 μ ν).symm u) f₃)
  simp only [fubiniThreeIsometry_def, LinearIsometryEquiv.trans_apply, congrIsometry_tmul,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.coe_refl, id_eq,
    fubiniIsometry_tmul, Lp.compMeasurePreservingₗᵢEquiv_apply] at hu ⊢
  exact hu

private theorem fubiniThreeIsometry_tmul_symm
    (f₁ : Lp 𝕜 2 μ) (v : Lp 𝕜 2 (ν.prod κ)) :
    fubiniThreeIsometry 𝕜 μ ν κ (tmul 𝕜 f₁ ((fubiniIsometry 𝕜 ν κ).symm v)) =
      Lp.prodMul f₁ v := by
  simp only [fubiniThreeIsometry_def, LinearIsometryEquiv.trans_apply, congrIsometry_tmul,
    LinearIsometryEquiv.coe_refl, id_eq, LinearIsometryEquiv.apply_symm_apply,
    fubiniIsometry_tmul]

/-- Threefold `(1, 2)`-leg conjugation: `fubiniThreeIsometry` conjugates `leg12` of a transported
measure-preserving pullback on `Lp 𝕜 2 (μ.prod ν)` into `Lp.compMeasurePreserving` along
`(a, (b, c)) ↦ ((σ₁₂ (a, b)).1, ((σ₁₂ (a, b)).2, c))`. -/
theorem fubiniThreeIsometry_conj_leg12_compMeasurePreserving {α' β' : Type*}
    [MeasurableSpace α'] [MeasurableSpace β'] {μ' : Measure α'} {ν' : Measure β'}
    [SigmaFinite μ'] [SigmaFinite ν'] {σ₁₂ : α × β → α' × β'}
    (hσ₁₂ : MeasurePreserving σ₁₂ (μ.prod ν) (μ'.prod ν')) :
    (fubiniThreeIsometry 𝕜 μ ν κ).toLinearIsometry.toContinuousLinearMap ∘L
        leg12 (Lp 𝕜 2 κ)
          ((fubiniIsometry 𝕜 μ ν).symm.toLinearIsometry.toContinuousLinearMap ∘L
            (Lp.compMeasurePreservingₗᵢ 𝕜 σ₁₂ hσ₁₂).toContinuousLinearMap ∘L
            (fubiniIsometry 𝕜 μ' ν').toLinearIsometry.toContinuousLinearMap) ∘L
        (fubiniThreeIsometry 𝕜 μ' ν' κ).symm.toLinearIsometry.toContinuousLinearMap =
      (Lp.compMeasurePreservingₗᵢ 𝕜
        (fun p : α × (β × γ) ↦ ((σ₁₂ (p.1, p.2.1)).1, ((σ₁₂ (p.1, p.2.1)).2, p.2.2)))
        (measurePreserving_leg12Map hσ₁₂)).toContinuousLinearMap := by
  refine conj_threefold_eq_of_tmul (fubiniThreeIsometry 𝕜 μ ν κ)
    (fubiniThreeIsometry 𝕜 μ' ν' κ) _ _ fun f₁ f₂ f₃ ↦ ?_
  have h1 :
      fubiniThreeIsometry 𝕜 μ ν κ
          (leg12 (Lp 𝕜 2 κ)
            ((fubiniIsometry 𝕜 μ ν).symm.toLinearIsometry.toContinuousLinearMap ∘L
              (Lp.compMeasurePreservingₗᵢ 𝕜 σ₁₂ hσ₁₂).toContinuousLinearMap ∘L
              (fubiniIsometry 𝕜 μ' ν').toLinearIsometry.toContinuousLinearMap)
            (tmul 𝕜 f₁ (tmul 𝕜 f₂ f₃))) =
        Lp.compMeasurePreserving (MeasurableEquiv.prodAssoc).symm
          ((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc)
          (Lp.prodMul (Lp.compMeasurePreserving σ₁₂ hσ₁₂ (Lp.prodMul f₁ f₂)) f₃) :=
    (congrArg (fubiniThreeIsometry 𝕜 μ ν κ) (leg12_tmul _ f₁ f₂ f₃)).trans <|
      (congrArg (fun w ↦ fubiniThreeIsometry 𝕜 μ ν κ
        (assocIsometry 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) (Lp 𝕜 2 κ) (tmul 𝕜 w f₃)))
        (conj_fubiniIsometry_clm_tmul hσ₁₂ f₁ f₂)).trans <|
      fubiniThreeIsometry_assocIsometry_tmul_symm _ f₃
  have hid : Lp.compMeasurePreserving id (MeasurePreserving.id κ) f₃ = f₃ := by
    rw [Lp.compMeasurePreserving_id]; rfl
  have hpm :
      Lp.prodMul (Lp.compMeasurePreserving σ₁₂ hσ₁₂ (Lp.prodMul f₁ f₂)) f₃ =
        Lp.compMeasurePreserving (Prod.map σ₁₂ id) (hσ₁₂.prod (MeasurePreserving.id κ))
          (Lp.prodMul (Lp.prodMul f₁ f₂) f₃) :=
    (congrArg (Lp.prodMul _) hid.symm).trans
      (MeasureTheory.L2.compMeasurePreserving_prodMap_prodMul hσ₁₂
        (MeasurePreserving.id κ) (Lp.prodMul f₁ f₂) f₃).symm
  have hcomp1 := Lp.compMeasurePreserving_comp_apply
    (Lp.prodMul f₁ (Lp.prodMul f₂ f₃)) (measurePreserving_prodAssoc μ' ν' κ)
    (hσ₁₂.prod (MeasurePreserving.id κ))
  have hcomp2 := Lp.compMeasurePreserving_comp_apply
    (Lp.prodMul f₁ (Lp.prodMul f₂ f₃))
    ((measurePreserving_prodAssoc μ' ν' κ).comp (hσ₁₂.prod (MeasurePreserving.id κ)))
    ((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc)
  have hmid :
      Lp.prodMul (Lp.compMeasurePreserving σ₁₂ hσ₁₂ (Lp.prodMul f₁ f₂)) f₃ =
        Lp.compMeasurePreserving
          ((MeasurableEquiv.prodAssoc : (α' × β') × γ ≃ᵐ α' × (β' × γ)) ∘ Prod.map σ₁₂ id)
          ((measurePreserving_prodAssoc μ' ν' κ).comp (hσ₁₂.prod (MeasurePreserving.id κ)))
          (Lp.prodMul f₁ (Lp.prodMul f₂ f₃)) :=
    hpm.trans <|
      (congrArg (Lp.compMeasurePreserving (Prod.map σ₁₂ id) (hσ₁₂.prod (MeasurePreserving.id κ)))
        (MeasureTheory.L2.compMeasurePreserving_prodAssoc_prodMul f₁ f₂ f₃).symm).trans
      hcomp1.symm
  have hrhs :
      ((Lp.compMeasurePreservingₗᵢ 𝕜
          (fun p : α × (β × γ) ↦ ((σ₁₂ (p.1, p.2.1)).1, ((σ₁₂ (p.1, p.2.1)).2, p.2.2)))
          (measurePreserving_leg12Map hσ₁₂)).toContinuousLinearMap)
          (fubiniThreeIsometry 𝕜 μ' ν' κ (tmul 𝕜 f₁ (tmul 𝕜 f₂ f₃))) =
        Lp.compMeasurePreserving
          (fun p : α × (β × γ) ↦ ((σ₁₂ (p.1, p.2.1)).1, ((σ₁₂ (p.1, p.2.1)).2, p.2.2)))
          (measurePreserving_leg12Map hσ₁₂) (Lp.prodMul f₁ (Lp.prodMul f₂ f₃)) :=
    congrArg (Lp.compMeasurePreserving _ (measurePreserving_leg12Map hσ₁₂))
      (fubiniThreeIsometry_tmul f₁ f₂ f₃)
  refine h1.trans ((congrArg (Lp.compMeasurePreserving (MeasurableEquiv.prodAssoc).symm
    ((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc)) hmid).trans ?_)
  exact hcomp2.symm.trans <|
    (Lp.compMeasurePreserving_congr_eq _ _ (by funext ⟨a, b, c⟩; rfl) _).trans hrhs.symm

/-- Threefold `(2, 3)`-leg conjugation: `fubiniThreeIsometry` conjugates `leg23` of a transported
measure-preserving pullback on `Lp 𝕜 2 (ν.prod κ)` into `Lp.compMeasurePreserving` along
`(a, (b, c)) ↦ (a, σ₂₃ (b, c))`. -/
theorem fubiniThreeIsometry_conj_leg23_compMeasurePreserving {β' γ' : Type*}
    [MeasurableSpace β'] [MeasurableSpace γ'] {ν' : Measure β'} {κ' : Measure γ'}
    [SigmaFinite ν'] [SigmaFinite κ'] {σ₂₃ : β × γ → β' × γ'}
    (hσ₂₃ : MeasurePreserving σ₂₃ (ν.prod κ) (ν'.prod κ')) :
    (fubiniThreeIsometry 𝕜 μ ν κ).toLinearIsometry.toContinuousLinearMap ∘L
        leg23 (Lp 𝕜 2 μ)
          ((fubiniIsometry 𝕜 ν κ).symm.toLinearIsometry.toContinuousLinearMap ∘L
            (Lp.compMeasurePreservingₗᵢ 𝕜 σ₂₃ hσ₂₃).toContinuousLinearMap ∘L
            (fubiniIsometry 𝕜 ν' κ').toLinearIsometry.toContinuousLinearMap) ∘L
        (fubiniThreeIsometry 𝕜 μ ν' κ').symm.toLinearIsometry.toContinuousLinearMap =
      (Lp.compMeasurePreservingₗᵢ 𝕜
        (fun p : α × (β × γ) ↦ (p.1, σ₂₃ p.2))
        (measurePreserving_leg23Map hσ₂₃)).toContinuousLinearMap := by
  refine conj_threefold_eq_of_tmul (fubiniThreeIsometry 𝕜 μ ν κ)
    (fubiniThreeIsometry 𝕜 μ ν' κ') _ _ fun f₁ f₂ f₃ ↦ ?_
  have h1 :
      fubiniThreeIsometry 𝕜 μ ν κ
          (leg23 (Lp 𝕜 2 μ)
            ((fubiniIsometry 𝕜 ν κ).symm.toLinearIsometry.toContinuousLinearMap ∘L
              (Lp.compMeasurePreservingₗᵢ 𝕜 σ₂₃ hσ₂₃).toContinuousLinearMap ∘L
              (fubiniIsometry 𝕜 ν' κ').toLinearIsometry.toContinuousLinearMap)
            (tmul 𝕜 f₁ (tmul 𝕜 f₂ f₃))) =
        Lp.prodMul f₁ (Lp.compMeasurePreserving σ₂₃ hσ₂₃ (Lp.prodMul f₂ f₃)) :=
    (congrArg (fubiniThreeIsometry 𝕜 μ ν κ) (leg23_tmul _ f₁ (tmul 𝕜 f₂ f₃))).trans <|
      (congrArg (fun w ↦ fubiniThreeIsometry 𝕜 μ ν κ (tmul 𝕜 f₁ w))
        (conj_fubiniIsometry_clm_tmul hσ₂₃ f₂ f₃)).trans <|
      fubiniThreeIsometry_tmul_symm f₁ _
  have hid : Lp.compMeasurePreserving id (MeasurePreserving.id μ) f₁ = f₁ := by
    rw [Lp.compMeasurePreserving_id]; rfl
  have hpm :
      Lp.prodMul f₁ (Lp.compMeasurePreserving σ₂₃ hσ₂₃ (Lp.prodMul f₂ f₃)) =
        Lp.compMeasurePreserving (Prod.map id σ₂₃) ((MeasurePreserving.id μ).prod hσ₂₃)
          (Lp.prodMul f₁ (Lp.prodMul f₂ f₃)) :=
    (congrArg (fun u ↦ Lp.prodMul u _) hid.symm).trans
      (MeasureTheory.L2.compMeasurePreserving_prodMap_prodMul
        (MeasurePreserving.id μ) hσ₂₃ f₁ (Lp.prodMul f₂ f₃)).symm
  have hrhs :
      ((Lp.compMeasurePreservingₗᵢ 𝕜 (fun p : α × (β × γ) ↦ (p.1, σ₂₃ p.2))
          (measurePreserving_leg23Map hσ₂₃)).toContinuousLinearMap)
          (fubiniThreeIsometry 𝕜 μ ν' κ' (tmul 𝕜 f₁ (tmul 𝕜 f₂ f₃))) =
        Lp.compMeasurePreserving (fun p : α × (β × γ) ↦ (p.1, σ₂₃ p.2))
          (measurePreserving_leg23Map hσ₂₃) (Lp.prodMul f₁ (Lp.prodMul f₂ f₃)) :=
    congrArg (Lp.compMeasurePreserving _ (measurePreserving_leg23Map hσ₂₃))
      (fubiniThreeIsometry_tmul f₁ f₂ f₃)
  exact h1.trans <| hpm.trans <|
    (Lp.compMeasurePreserving_congr_eq _ _ (by funext ⟨a, bc⟩; rfl) _).trans hrhs.symm

/-- Swap23 coherence with `fubiniThreeIsometry`: swapping factors `2` and `3` intertwines with
pullback along `Prod.map id Prod.swap`. -/
theorem swap23_trans_fubiniThreeIsometry :
    (swap23 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) (Lp 𝕜 2 κ)).trans (fubiniThreeIsometry 𝕜 μ κ ν) =
      (fubiniThreeIsometry 𝕜 μ ν κ).trans
        (Lp.compMeasurePreservingₗᵢEquiv 𝕜
          ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := κ) (ν := ν)))
          ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ)))
          (Filter.EventuallyEq.of_eq
            (funext fun p : α × (β × γ) ↦ Prod.ext rfl (Prod.swap_swap p.2)))) :=
  isometryEquiv_ext_threefold fun f₁ f₂ f₃ ↦ by
    simp only [LinearIsometryEquiv.trans_apply, swap23_tmul, fubiniThreeIsometry_tmul,
      Lp.compMeasurePreservingₗᵢEquiv_apply]
    have hpm := MeasureTheory.L2.compMeasurePreserving_prodMap_prodMul
      (MeasurePreserving.id μ) (Measure.measurePreserving_swap (μ := κ) (ν := ν))
      f₁ (Lp.prodMul f₂ f₃)
    rw [Lp.compMeasurePreserving_id, AddMonoidHom.id_apply,
      MeasureTheory.L2.compMeasurePreserving_swap_prodMul] at hpm
    exact hpm.symm

private theorem fubiniThreeIsometry_swap23_apply
    (w : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (HilbertTensor 𝕜 (Lp 𝕜 2 κ) (Lp 𝕜 2 ν))) :
    fubiniThreeIsometry 𝕜 μ ν κ (swap23 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 κ) (Lp 𝕜 2 ν) w) =
      Lp.compMeasurePreserving (Prod.map id Prod.swap)
        ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ)))
        (fubiniThreeIsometry 𝕜 μ κ ν w) := by
  have hw := DFunLike.congr_fun
    (swap23_trans_fubiniThreeIsometry (𝕜 := 𝕜) (μ := μ) (ν := κ) (κ := ν)) w
  simpa only [LinearIsometryEquiv.trans_apply, Lp.compMeasurePreservingₗᵢEquiv_apply] using hw

/-- Threefold `(1, 3)`-leg conjugation: `fubiniThreeIsometry` conjugates `leg13` of a transported
measure-preserving pullback on `Lp 𝕜 2 (μ.prod κ)` into `Lp.compMeasurePreserving` along
`(a, (b, c)) ↦ ((σ₁₃ (a, c)).1, (b, (σ₁₃ (a, c)).2))`. -/
theorem fubiniThreeIsometry_conj_leg13_compMeasurePreserving {α' γ' : Type*}
    [MeasurableSpace α'] [MeasurableSpace γ'] {μ' : Measure α'} {κ' : Measure γ'}
    [SigmaFinite μ'] [SigmaFinite κ'] {σ₁₃ : α × γ → α' × γ'}
    (hσ₁₃ : MeasurePreserving σ₁₃ (μ.prod κ) (μ'.prod κ')) :
    (fubiniThreeIsometry 𝕜 μ ν κ).toLinearIsometry.toContinuousLinearMap ∘L
        leg13 (Lp 𝕜 2 ν)
          ((fubiniIsometry 𝕜 μ κ).symm.toLinearIsometry.toContinuousLinearMap ∘L
            (Lp.compMeasurePreservingₗᵢ 𝕜 σ₁₃ hσ₁₃).toContinuousLinearMap ∘L
            (fubiniIsometry 𝕜 μ' κ').toLinearIsometry.toContinuousLinearMap) ∘L
        (fubiniThreeIsometry 𝕜 μ' ν κ').symm.toLinearIsometry.toContinuousLinearMap =
      (Lp.compMeasurePreservingₗᵢ 𝕜
        (fun p : α × (β × γ) ↦ ((σ₁₃ (p.1, p.2.2)).1, (p.2.1, (σ₁₃ (p.1, p.2.2)).2)))
        (measurePreserving_leg13Map hσ₁₃)).toContinuousLinearMap := by
  refine conj_threefold_eq_of_tmul (fubiniThreeIsometry 𝕜 μ ν κ)
    (fubiniThreeIsometry 𝕜 μ' ν κ') _ _ fun f₁ f₂ f₃ ↦ ?_
  have h12 :
      fubiniThreeIsometry 𝕜 μ κ ν
          (leg12 (Lp 𝕜 2 ν)
            ((fubiniIsometry 𝕜 μ κ).symm.toLinearIsometry.toContinuousLinearMap ∘L
              (Lp.compMeasurePreservingₗᵢ 𝕜 σ₁₃ hσ₁₃).toContinuousLinearMap ∘L
              (fubiniIsometry 𝕜 μ' κ').toLinearIsometry.toContinuousLinearMap)
            (tmul 𝕜 f₁ (tmul 𝕜 f₃ f₂))) =
        Lp.compMeasurePreserving
          (fun p : α × (γ × β) ↦ ((σ₁₃ (p.1, p.2.1)).1, ((σ₁₃ (p.1, p.2.1)).2, p.2.2)))
          (measurePreserving_leg12Map hσ₁₃) (Lp.prodMul f₁ (Lp.prodMul f₃ f₂)) := by
    have h := DFunLike.congr_fun
      (fubiniThreeIsometry_conj_leg12_compMeasurePreserving (𝕜 := 𝕜) (κ := ν) hσ₁₃)
      (Lp.prodMul f₁ (Lp.prodMul f₃ f₂))
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, fubiniThreeIsometry_symm_prodMul,
      Lp.compMeasurePreservingₗᵢ_apply] using h
  have h1 :
      fubiniThreeIsometry 𝕜 μ ν κ
          (leg13 (Lp 𝕜 2 ν)
            ((fubiniIsometry 𝕜 μ κ).symm.toLinearIsometry.toContinuousLinearMap ∘L
              (Lp.compMeasurePreservingₗᵢ 𝕜 σ₁₃ hσ₁₃).toContinuousLinearMap ∘L
              (fubiniIsometry 𝕜 μ' κ').toLinearIsometry.toContinuousLinearMap)
            (tmul 𝕜 f₁ (tmul 𝕜 f₂ f₃))) =
        Lp.compMeasurePreserving (Prod.map id Prod.swap)
          ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ)))
          (Lp.compMeasurePreserving
            (fun p : α × (γ × β) ↦ ((σ₁₃ (p.1, p.2.1)).1, ((σ₁₃ (p.1, p.2.1)).2, p.2.2)))
            (measurePreserving_leg12Map hσ₁₃) (Lp.prodMul f₁ (Lp.prodMul f₃ f₂))) :=
    (congrArg (fubiniThreeIsometry 𝕜 μ ν κ) (leg13_tmul _ f₁ f₂ f₃)).trans <|
      (fubiniThreeIsometry_swap23_apply _).trans <|
      congrArg (Lp.compMeasurePreserving (Prod.map id Prod.swap)
        ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ)))) h12
  have hid : Lp.compMeasurePreserving id (MeasurePreserving.id μ') f₁ = f₁ := by
    rw [Lp.compMeasurePreserving_id]; rfl
  have hinit :
      Lp.prodMul f₁ (Lp.prodMul f₃ f₂) =
        Lp.compMeasurePreserving (Prod.map id Prod.swap)
          ((MeasurePreserving.id μ').prod (Measure.measurePreserving_swap (μ := κ') (ν := ν)))
          (Lp.prodMul f₁ (Lp.prodMul f₂ f₃)) :=
    (congrArg (fun u ↦ Lp.prodMul u _) hid.symm).trans <|
      (congrArg (Lp.prodMul _)
        (MeasureTheory.L2.compMeasurePreserving_swap_prodMul f₂ f₃).symm).trans
      (MeasureTheory.L2.compMeasurePreserving_prodMap_prodMul
        (MeasurePreserving.id μ') (Measure.measurePreserving_swap (μ := κ') (ν := ν))
        f₁ (Lp.prodMul f₂ f₃)).symm
  have hc1 := Lp.compMeasurePreserving_comp_apply (Lp.prodMul f₁ (Lp.prodMul f₂ f₃))
    ((MeasurePreserving.id μ').prod (Measure.measurePreserving_swap (μ := κ') (ν := ν)))
    (measurePreserving_leg12Map hσ₁₃)
  have hc2 := Lp.compMeasurePreserving_comp_apply (Lp.prodMul f₁ (Lp.prodMul f₂ f₃))
    (((MeasurePreserving.id μ').prod (Measure.measurePreserving_swap (μ := κ') (ν := ν))).comp
      (measurePreserving_leg12Map hσ₁₃))
    ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ)))
  have hmid :
      Lp.compMeasurePreserving
          (fun p : α × (γ × β) ↦ ((σ₁₃ (p.1, p.2.1)).1, ((σ₁₃ (p.1, p.2.1)).2, p.2.2)))
          (measurePreserving_leg12Map hσ₁₃) (Lp.prodMul f₁ (Lp.prodMul f₃ f₂)) =
        Lp.compMeasurePreserving
          (Prod.map (id : α' → α') (Prod.swap : γ' × β → β × γ') ∘
            fun p : α × (γ × β) ↦ ((σ₁₃ (p.1, p.2.1)).1, ((σ₁₃ (p.1, p.2.1)).2, p.2.2)))
          (((MeasurePreserving.id μ').prod
            (Measure.measurePreserving_swap (μ := κ') (ν := ν))).comp
            (measurePreserving_leg12Map hσ₁₃))
          (Lp.prodMul f₁ (Lp.prodMul f₂ f₃)) :=
    (congrArg (Lp.compMeasurePreserving _ (measurePreserving_leg12Map hσ₁₃)) hinit).trans hc1.symm
  have hrhs :
      ((Lp.compMeasurePreservingₗᵢ 𝕜
          (fun p : α × (β × γ) ↦ ((σ₁₃ (p.1, p.2.2)).1, (p.2.1, (σ₁₃ (p.1, p.2.2)).2)))
          (measurePreserving_leg13Map hσ₁₃)).toContinuousLinearMap)
          (fubiniThreeIsometry 𝕜 μ' ν κ' (tmul 𝕜 f₁ (tmul 𝕜 f₂ f₃))) =
        Lp.compMeasurePreserving
          (fun p : α × (β × γ) ↦ ((σ₁₃ (p.1, p.2.2)).1, (p.2.1, (σ₁₃ (p.1, p.2.2)).2)))
          (measurePreserving_leg13Map hσ₁₃) (Lp.prodMul f₁ (Lp.prodMul f₂ f₃)) :=
    congrArg (Lp.compMeasurePreserving _ (measurePreserving_leg13Map hσ₁₃))
      (fubiniThreeIsometry_tmul f₁ f₂ f₃)
  refine h1.trans ((congrArg (Lp.compMeasurePreserving (Prod.map id Prod.swap)
    ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ))))
    hmid).trans ?_)
  exact hc2.symm.trans <|
    (Lp.compMeasurePreserving_congr_eq _ _ (by funext ⟨a, b, c⟩; rfl) _).trans hrhs.symm

/-- Isometric equivalence `(1, 2)`-leg conjugation under `fubiniThreeIsometry`. -/
theorem fubiniThreeIsometry_leg12Isometry_compMeasurePreservingEquiv
    {σ₁₂ τ₁₂ : α × β → α × β}
    (hσ₁₂ : MeasurePreserving σ₁₂ (μ.prod ν) (μ.prod ν))
    (hτ₁₂ : MeasurePreserving τ₁₂ (μ.prod ν) (μ.prod ν))
    (hστ : σ₁₂ ∘ τ₁₂ =ᵐ[μ.prod ν] id) :
    (fubiniThreeIsometry 𝕜 μ ν κ).symm.trans
        ((leg12Isometry (Lp 𝕜 2 κ)
            ((fubiniIsometry 𝕜 μ ν).trans
              ((Lp.compMeasurePreservingₗᵢEquiv 𝕜 hσ₁₂ hτ₁₂ hστ).trans
                (fubiniIsometry 𝕜 μ ν).symm))).trans
          (fubiniThreeIsometry 𝕜 μ ν κ)) =
      Lp.compMeasurePreservingₗᵢEquiv 𝕜
        (measurePreserving_leg12Map hσ₁₂) (measurePreserving_leg12Map hτ₁₂) (by
          have hpull : ∀ᵐ p : (α × β) × γ ∂(μ.prod ν).prod κ, σ₁₂ (τ₁₂ p.1) = p.1 :=
            TauCeti.ae_of_ae_fst (β := γ) (ν := κ) (p := fun q ↦ σ₁₂ (τ₁₂ q) = q) hστ
          have hpush := ((measurePreserving_prodAssoc μ ν κ).symm
            MeasurableEquiv.prodAssoc).quasiMeasurePreserving.tendsto_ae.eventually hpull
          refine Filter.EventuallyEq.trans (Filter.Eventually.mono hpush ?_)
            (Filter.EventuallyEq.rfl)
          rintro ⟨a, b, c⟩ hp
          have hpair : σ₁₂ (τ₁₂ (a, b)) = (a, b) := hp
          change ((σ₁₂ (τ₁₂ (a, b))).1, ((σ₁₂ (τ₁₂ (a, b))).2, c)) = (a, (b, c))
          rw [hpair]) :=
  symm_trans_trans_eq_of_conj (fubiniThreeIsometry 𝕜 μ ν κ) _ _ _ _
    (fun w ↦ by
      rw [← conj_fubiniIsometry_toContinuousLinearMap hσ₁₂ hτ₁₂ hστ]
      exact DFunLike.congr_fun (toContinuousLinearMap_leg12Isometry _) w)
    (fun g ↦ by simp only [Lp.compMeasurePreservingₗᵢEquiv_apply,
      LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply])
    (fubiniThreeIsometry_conj_leg12_compMeasurePreserving (𝕜 := 𝕜) (κ := κ) hσ₁₂)

/-- Isometric equivalence `(2, 3)`-leg conjugation under `fubiniThreeIsometry`. -/
theorem fubiniThreeIsometry_leg23Isometry_compMeasurePreservingEquiv
    {σ₂₃ τ₂₃ : β × γ → β × γ}
    (hσ₂₃ : MeasurePreserving σ₂₃ (ν.prod κ) (ν.prod κ))
    (hτ₂₃ : MeasurePreserving τ₂₃ (ν.prod κ) (ν.prod κ))
    (hστ : σ₂₃ ∘ τ₂₃ =ᵐ[ν.prod κ] id) :
    (fubiniThreeIsometry 𝕜 μ ν κ).symm.trans
        ((leg23Isometry (Lp 𝕜 2 μ)
            ((fubiniIsometry 𝕜 ν κ).trans
              ((Lp.compMeasurePreservingₗᵢEquiv 𝕜 hσ₂₃ hτ₂₃ hστ).trans
                (fubiniIsometry 𝕜 ν κ).symm))).trans
          (fubiniThreeIsometry 𝕜 μ ν κ)) =
      Lp.compMeasurePreservingₗᵢEquiv 𝕜
        (measurePreserving_leg23Map hσ₂₃) (measurePreserving_leg23Map hτ₂₃) (by
          refine Filter.EventuallyEq.trans
            (Filter.Eventually.mono
              (TauCeti.ae_of_ae_snd (α := α) (μ := μ)
                (p := fun q ↦ σ₂₃ (τ₂₃ q) = q) hστ) ?_)
            Filter.EventuallyEq.rfl
          rintro ⟨a, bc⟩ hp
          exact Prod.ext rfl hp) :=
  symm_trans_trans_eq_of_conj (fubiniThreeIsometry 𝕜 μ ν κ) _ _ _ _
    (fun w ↦ by
      rw [← conj_fubiniIsometry_toContinuousLinearMap hσ₂₃ hτ₂₃ hστ]
      exact DFunLike.congr_fun (toContinuousLinearMap_leg23Isometry _) w)
    (fun g ↦ by simp only [Lp.compMeasurePreservingₗᵢEquiv_apply,
      LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply])
    (fubiniThreeIsometry_conj_leg23_compMeasurePreserving (𝕜 := 𝕜) (μ := μ) hσ₂₃)

/-- Isometric equivalence `(1, 3)`-leg conjugation under `fubiniThreeIsometry`. -/
theorem fubiniThreeIsometry_leg13Isometry_compMeasurePreservingEquiv
    {σ₁₃ τ₁₃ : α × γ → α × γ}
    (hσ₁₃ : MeasurePreserving σ₁₃ (μ.prod κ) (μ.prod κ))
    (hτ₁₃ : MeasurePreserving τ₁₃ (μ.prod κ) (μ.prod κ))
    (hστ : σ₁₃ ∘ τ₁₃ =ᵐ[μ.prod κ] id) :
    (fubiniThreeIsometry 𝕜 μ ν κ).symm.trans
        ((leg13Isometry (Lp 𝕜 2 ν)
            ((fubiniIsometry 𝕜 μ κ).trans
              ((Lp.compMeasurePreservingₗᵢEquiv 𝕜 hσ₁₃ hτ₁₃ hστ).trans
                (fubiniIsometry 𝕜 μ κ).symm))).trans
          (fubiniThreeIsometry 𝕜 μ ν κ)) =
      Lp.compMeasurePreservingₗᵢEquiv 𝕜
        (measurePreserving_leg13Map hσ₁₃) (measurePreserving_leg13Map hτ₁₃) (by
          have hpull₁ : ∀ᵐ p : (α × γ) × β ∂(μ.prod κ).prod ν, σ₁₃ (τ₁₃ p.1) = p.1 :=
            TauCeti.ae_of_ae_fst (β := β) (ν := ν) (p := fun q ↦ σ₁₃ (τ₁₃ q) = q) hστ
          have hpull₂ := ((measurePreserving_prodAssoc μ κ ν).symm
            MeasurableEquiv.prodAssoc).quasiMeasurePreserving.tendsto_ae.eventually hpull₁
          have hsw :=
            (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ))
          have hpull₃ := hsw.quasiMeasurePreserving.tendsto_ae.eventually hpull₂
          refine Filter.EventuallyEq.trans (Filter.Eventually.mono hpull₃ ?_)
            Filter.EventuallyEq.rfl
          rintro ⟨a, b, c⟩ hp
          have hpair : σ₁₃ (τ₁₃ (a, c)) = (a, c) := hp
          change ((σ₁₃ (τ₁₃ (a, c))).1, (b, (σ₁₃ (τ₁₃ (a, c))).2)) = (a, (b, c))
          rw [hpair]) :=
  symm_trans_trans_eq_of_conj (fubiniThreeIsometry 𝕜 μ ν κ) _ _ _ _
    (fun w ↦ by
      rw [← conj_fubiniIsometry_toContinuousLinearMap hσ₁₃ hτ₁₃ hστ]
      exact DFunLike.congr_fun (toContinuousLinearMap_leg13Isometry _) w)
    (fun g ↦ by simp only [Lp.compMeasurePreservingₗᵢEquiv_apply,
      LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply])
    (fubiniThreeIsometry_conj_leg13_compMeasurePreserving (𝕜 := 𝕜) (ν := ν) hσ₁₃)

end ThreefoldLegConjugation

end HilbertTensor
