module

public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Product

import TauCeti.Analysis.InnerProductSpace.L2.Product

/-!
# Fubini Hilbert Tensor Unitary and Product-Measure Functoriality

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module constructs the canonical Fubini Hilbert
tensor unitary identifying the completed Hilbert tensor product
`HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)` with `Lp 𝕜 2 (μ.prod ν)` on `SigmaFinite` measures,
establishes density of elementary pointwise products, proves measure-preserving pullback
functoriality, swap coherence, and monoidal associator coherence, and provides a `[Nontrivial]`
entangled witness on `Fin 2`.

## Main declarations

* `MeasureTheory.L2.prodMul_indicatorConstLp_one`,
  `MeasureTheory.L2.eq_zero_of_forall_inner_prodMul_eq_zero`,
  `MeasureTheory.L2.topologicalClosure_span_range_prodMul`,
  `MeasureTheory.L2.dense_span_range_prodMul`,
  `HilbertTensor.denseRange_fubiniTensorAlgebraicIsometry`: indicator rectangle products,
  vanishing of the orthogonal complement of elementary tensors, and norm density of the pure-tensor
  span on `SigmaFinite` measures.
* `MeasureTheory.L2.compMeasurePreserving_prodMap_prodMul`,
  `MeasureTheory.L2.compMeasurePreserving_swap_prodMul`,
  `MeasureTheory.L2.compMeasurePreserving_prodAssoc_prodMul`,
  `MeasureTheory.Lp.compMeasurePreserving_congr_eq`: measure-preserving pullback identities for
  elementary pointwise products and congruence under equality of measure-preserving maps.
* `MeasureTheory.L2.exists_entangled_not_prodMul_fin_two`: `[Nontrivial]` entangled witness on
  `Fin 2` with counting measure demonstrating that `fubiniIsometry` requires span and completion
  beyond elementary pointwise products.
* `HilbertTensor.fubiniTensorAlgebraicIsometry`, `HilbertTensor.fubiniTensorEmbedding`: the
  algebraic tensor linear isometry `(Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) →ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν)` and its
  completed linear isometric embedding on `SFinite` measures.
* `HilbertTensor.fubiniIsometry`, `HilbertTensor.fubiniIsometry_tmul`,
  `HilbertTensor.fubiniIsometry_symm_prodMul`, `HilbertTensor.coeFn_fubiniIsometry_tmul`,
  `HilbertTensor.eq_fubiniIsometry_of_tmul`,
  `HilbertTensor.eq_toContinuousLinearMap_fubiniIsometry_of_tmul`: the Fubini Hilbert tensor
  unitary `HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) ≃ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν)` and its uniqueness.
* `HilbertTensor.fubiniIsometry_comp_mapL_compMeasurePreserving`,
  `HilbertTensor.fubiniIsometry_congrIsometry_compMeasurePreservingEquiv`,
  `HilbertTensor.commIsometry_trans_fubiniIsometry`,
  `HilbertTensor.assocIsometry_fubiniIsometry`: measure-preserving pullback functoriality, swap
  coherence, and associator coherence with `MeasurableEquiv.prodAssoc`.
-/

public section

open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct

namespace MeasureTheory.L2

/-! ### Pointwise product indicator and density properties on `Lp 𝕜 2` -/

section IndicatorAndDensity

variable {𝕜 α β : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- When `ν` is `SFinite`, the pointwise product of unit `L²` indicators of finite-measure
measurable sets `s` and `t` is the unit `L²` indicator of the measurable rectangle `s ×ˢ t`. -/
theorem prodMul_indicatorConstLp_one [SFinite ν] {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t) (hνt : ν t ≠ ∞) :
    Lp.prodMul (indicatorConstLp 2 hs hμs (1 : 𝕜)) (indicatorConstLp 2 ht hνt (1 : 𝕜)) =
      indicatorConstLp 2 (hs.prod ht)
        (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hμs.lt_top hνt.lt_top).ne)
        (1 : 𝕜) := by
  have hfin : (μ.prod ν) (s ×ˢ t) ≠ ∞ := by
    rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hμs.lt_top hνt.lt_top).ne
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_prodMul (indicatorConstLp 2 hs hμs (1 : 𝕜))
      (indicatorConstLp 2 ht hνt (1 : 𝕜)),
    TauCeti.ae_of_ae_fst (β := β) (ν := ν)
      (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : 𝕜))),
    TauCeti.ae_of_ae_snd (α := α) (μ := μ)
      (indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hνt) (c := (1 : 𝕜))),
    indicatorConstLp_coeFn (p := 2) (hs := hs.prod ht) (hμs := hfin) (c := (1 : 𝕜))]
    with p hp hp₁ hp₂ hp₁₂
  rw [hp, hp₁, hp₂, hp₁₂]
  by_cases h1 : p.1 ∈ s <;> by_cases h2 : p.2 ∈ t <;> simp [Set.mem_prod, h1, h2]

section SigmaFinite

variable [SigmaFinite μ] [SigmaFinite ν]

/-- On `SigmaFinite` factor measures, any vector in `Lp 𝕜 2 (μ.prod ν)` orthogonal to all
elementary pointwise products `Lp.prodMul f g` vanishes. -/
theorem eq_zero_of_forall_inner_prodMul_eq_zero {h : Lp 𝕜 2 (μ.prod ν)}
    (horth : ∀ (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν), inner 𝕜 (Lp.prodMul f g) h = 0) :
    h = 0 :=
  Lp.ext <|
    (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero h (by norm_num)
      (fun _ _ hs' ↦ integrableOn_Lp_of_measure_ne_top h one_le_two hs'.ne)
      (fun s hs hs' ↦ TauCeti.setIntegral_eq_zero_of_forall_inner horth s hs hs')).trans
      (Lp.coeFn_zero 𝕜 2 (μ.prod ν)).symm

/-- On `SigmaFinite` factor measures, the `𝕜`-linear span of elementary pointwise products
`Lp.prodMul f g` has topological closure `⊤` in `Lp 𝕜 2 (μ.prod ν)`. -/
theorem topologicalClosure_span_range_prodMul :
    (Submodule.span 𝕜
      {h : Lp 𝕜 2 (μ.prod ν) | ∃ (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν),
        Lp.prodMul f g = h}).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  refine (Submodule.eq_bot_iff _).mpr fun h hh ↦ ?_
  refine eq_zero_of_forall_inner_prodMul_eq_zero fun f g ↦ ?_
  exact (Submodule.mem_orthogonal _ h).mp hh (Lp.prodMul f g)
    (Submodule.subset_span ⟨f, g, rfl⟩)

/-- On `SigmaFinite` factor measures, the `𝕜`-linear span of elementary pointwise products
`Lp.prodMul f g` is norm-dense in `Lp 𝕜 2 (μ.prod ν)`. -/
theorem dense_span_range_prodMul :
    Dense (Submodule.span 𝕜
      {h : Lp 𝕜 2 (μ.prod ν) | ∃ (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν),
        Lp.prodMul f g = h} : Set (Lp 𝕜 2 (μ.prod ν))) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    topologicalClosure_span_range_prodMul, Submodule.top_coe]

end SigmaFinite

end IndicatorAndDensity

/-! ### Measure-preserving pullbacks of pointwise products -/

section Pullbacks

variable {𝕜 α β γ : Type*} [RCLike 𝕜]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {κ : Measure γ}

/-- Pulling back a pointwise product along `Prod.map φ₁ φ₂` for measure-preserving maps `φ₁` and
`φ₂` distributes across the two factors. -/
theorem compMeasurePreserving_prodMap_prodMul {α' β' : Type*}
    [MeasurableSpace α'] [MeasurableSpace β'] {μ' : Measure α'} {ν' : Measure β'}
    [SFinite μ'] [SFinite ν'] {φ₁ : α' → α} {φ₂ : β' → β}
    (hφ₁ : MeasurePreserving φ₁ μ' μ) (hφ₂ : MeasurePreserving φ₂ ν' ν)
    (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    Lp.compMeasurePreserving (Prod.map φ₁ φ₂) (hφ₁.prod hφ₂) (Lp.prodMul f g) =
      Lp.prodMul (Lp.compMeasurePreserving φ₁ hφ₁ f)
        (Lp.compMeasurePreserving φ₂ hφ₂ g) := by
  refine Lp.ext ?_
  have h1 := Lp.coeFn_compMeasurePreserving (Lp.prodMul f g) (hφ₁.prod hφ₂)
  have h2 := (hφ₁.prod hφ₂).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul f g)
  have h3 := Lp.coeFn_prodMul (Lp.compMeasurePreserving φ₁ hφ₁ f)
    (Lp.compMeasurePreserving φ₂ hφ₂ g)
  have h4 := TauCeti.ae_of_ae_fst (β := β') (ν := ν') (Lp.coeFn_compMeasurePreserving f hφ₁)
  have h5 := TauCeti.ae_of_ae_snd (α := α') (μ := μ') (Lp.coeFn_compMeasurePreserving g hφ₂)
  filter_upwards [h1, h2, h3, h4, h5] with p hp1 hp2 hp3 hp4 hp5
  simp only [Function.comp_apply] at hp1 hp2 hp4 hp5
  rw [hp1, hp2, hp3, hp4, hp5]
  rfl

/-- Pulling back `Lp.prodMul f g` along `Prod.swap` yields `Lp.prodMul g f`. -/
theorem compMeasurePreserving_swap_prodMul [SFinite μ] [SFinite ν]
    (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := ν) (ν := μ))
        (Lp.prodMul f g) = Lp.prodMul g f := by
  have hswap : MeasurePreserving (Prod.swap : β × α → α × β) (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.prodMul f g) hswap,
    hswap.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul f g),
    Lp.coeFn_prodMul g f] with p hp1 hp2 hp3
  rw [hp1, hp2, hp3]
  exact mul_comm (f p.2) (g p.1)

/-- Pulling back `Lp.prodMul f (Lp.prodMul g h)` along `MeasurableEquiv.prodAssoc` yields
`Lp.prodMul (Lp.prodMul f g) h`. -/
theorem compMeasurePreserving_prodAssoc_prodMul [SFinite ν] [SFinite κ]
    (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) (h : Lp 𝕜 2 κ) :
    Lp.compMeasurePreserving MeasurableEquiv.prodAssoc
        (measurePreserving_prodAssoc μ ν κ) (Lp.prodMul f (Lp.prodMul g h)) =
      Lp.prodMul (Lp.prodMul f g) h := by
  have hmp := measurePreserving_prodAssoc μ ν κ
  have hgh : ∀ᵐ q : α × (β × γ) ∂μ.prod (ν.prod κ),
      Lp.prodMul g h q.2 = g q.2.1 * h q.2.2 :=
    TauCeti.ae_of_ae_snd (α := α) (μ := μ)
      (p := fun r : β × γ ↦ Lp.prodMul g h r = g r.1 * h r.2) (Lp.coeFn_prodMul g h)
  have hfg : ∀ᵐ p : (α × β) × γ ∂(μ.prod ν).prod κ,
      Lp.prodMul f g p.1 = f p.1.1 * g p.1.2 :=
    TauCeti.ae_of_ae_fst (β := γ) (ν := κ)
      (p := fun r : α × β ↦ Lp.prodMul f g r = f r.1 * g r.2) (Lp.coeFn_prodMul f g)
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.prodMul f (Lp.prodMul g h)) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul f (Lp.prodMul g h)),
    hmp.quasiMeasurePreserving.tendsto_ae.eventually hgh,
    Lp.coeFn_prodMul (Lp.prodMul f g) h, hfg] with p hp1 hp2 hpgh hp3 hpfg
  simp only [Function.comp_apply] at hp1 hp2
  rw [hp1, hp2, hpgh, hp3, hpfg]
  have ha : (MeasurableEquiv.prodAssoc p) = (p.1.1, (p.1.2, p.2)) := rfl
  rw [ha, mul_assoc]

end Pullbacks

/-! ### Non-degeneracy and entanglement witnesses on `Fin 2` -/

section Witnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- On `Fin 2` with counting measure `Measure.count`, the diagonal indicator
$\mathbf{1}_{\{(0, 0)\}} + \mathbf{1}_{\{(1, 1)\}}$ in `Lp 𝕜 2 (Measure.count.prod Measure.count)`
is nonzero and cannot be written as a single elementary tensor `Lp.prodMul f g`, demonstrating
that `fubiniIsometry` genuinely requires linear span and completion beyond pure products. -/
theorem exists_entangled_not_prodMul_fin_two :
    let μ2 : Measure (Fin 2) := Measure.count
    ∃ h : Lp 𝕜 2 (μ2.prod μ2), h ≠ 0 ∧ ∀ (f g : Lp 𝕜 2 μ2), Lp.prodMul f g ≠ h := by
  intro μ2
  have hfin₀₀ : (μ2.prod μ2) ({(0, 0)} : Set (Fin 2 × Fin 2)) ≠ ∞ := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp [μ2]
  have hfin₁₁ : (μ2.prod μ2) ({(1, 1)} : Set (Fin 2 × Fin 2)) ≠ ∞ := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp [μ2]
  let e₀₀ : Lp 𝕜 2 (μ2.prod μ2) :=
    indicatorConstLp 2 (measurableSet_singleton (0, 0)) hfin₀₀ (1 : 𝕜)
  let e₁₁ : Lp 𝕜 2 (μ2.prod μ2) :=
    indicatorConstLp 2 (measurableSet_singleton (1, 1)) hfin₁₁ (1 : 𝕜)
  let h : Lp 𝕜 2 (μ2.prod μ2) := e₀₀ + e₁₁
  have hsingle (a b : Fin 2) : (μ2.prod μ2) ({(a, b)} : Set (Fin 2 × Fin 2)) = 1 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp [μ2]
  have heval {u v : Lp 𝕜 2 (μ2.prod μ2)} (huv : u = v) (a b : Fin 2) :
      u (a, b) = v (a, b) := by
    have hae : (u : Fin 2 × Fin 2 → 𝕜) =ᵐ[μ2.prod μ2] v := huv ▸ Filter.EventuallyEq.rfl
    by_contra hne
    have hsub : ({(a, b)} : Set (Fin 2 × Fin 2)) ⊆ {p | u p ≠ v p} := by
      intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      exact hne
    have hnull : (μ2.prod μ2) ({(a, b)} : Set (Fin 2 × Fin 2)) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    rw [hsingle a b] at hnull
    exact one_ne_zero hnull
  have hae_point {u : Lp 𝕜 2 (μ2.prod μ2)} {φ : Fin 2 × Fin 2 → 𝕜}
      (hu : (u : Fin 2 × Fin 2 → 𝕜) =ᵐ[μ2.prod μ2] φ) (a b : Fin 2) :
      u (a, b) = φ (a, b) := by
    by_contra hne
    have hsub : ({(a, b)} : Set (Fin 2 × Fin 2)) ⊆ {p | u p ≠ φ p} := by
      intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      exact hne
    have hnull : (μ2.prod μ2) ({(a, b)} : Set (Fin 2 × Fin 2)) = 0 :=
      measure_mono_null hsub (ae_iff.mp hu)
    rw [hsingle a b] at hnull
    exact one_ne_zero hnull
  have hh_val (a b : Fin 2) :
      h (a, b) = (if a = 0 ∧ b = 0 then (1 : 𝕜) else 0) +
        (if a = 1 ∧ b = 1 then (1 : 𝕜) else 0) := by
    have hsum := hae_point (Lp.coeFn_add e₀₀ e₁₁) a b
    have h0 := hae_point (indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_singleton (0, 0)) (hμs := hfin₀₀) (c := (1 : 𝕜))) a b
    have h1 := hae_point (indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_singleton (1, 1)) (hμs := hfin₁₁) (c := (1 : 𝕜))) a b
    simp only [Pi.add_apply, Set.indicator_apply, Set.mem_singleton_iff, Prod.mk.injEq]
      at hsum h0 h1
    rw [hsum, h0, h1]
  refine ⟨h, ?_, fun f g hfg ↦ ?_⟩
  · intro hh0
    have hv := heval hh0 0 0
    have hz := hae_point (Lp.coeFn_zero 𝕜 2 (μ2.prod μ2)) 0 0
    rw [hh_val 0 0, hz] at hv
    simp at hv
  · have hprod (a b : Fin 2) : f a * g b = h (a, b) := by
      have hp := hae_point (Lp.coeFn_prodMul f g) a b
      rw [← hp]
      exact heval hfg a b
    have h00 : f 0 * g 0 = 1 := by simpa [hh_val 0 0] using hprod 0 0
    have h11 : f 1 * g 1 = 1 := by simpa [hh_val 1 1] using hprod 1 1
    have h01 : f 0 * g 1 = 0 := by simpa [hh_val 0 1] using hprod 0 1
    have hf0 : f 0 ≠ 0 := left_ne_zero_of_mul_eq_one h00
    have hg1 : g 1 ≠ 0 := right_ne_zero_of_mul_eq_one h11
    exact mul_ne_zero hf0 hg1 h01

end Witnesses

end MeasureTheory.L2

namespace MeasureTheory.Lp

/-- Congruence of `MeasureTheory.Lp.compMeasurePreserving` under equality of measure-preserving
maps. -/
theorem compMeasurePreserving_congr_eq {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    {μX : Measure X} {μY : Measure Y} {p : ℝ≥0∞}
    {φ₁ φ₂ : X → Y} (hφ₁ : MeasurePreserving φ₁ μX μY) (hφ₂ : MeasurePreserving φ₂ μX μY)
    (h : φ₁ = φ₂) (f : Lp E p μY) :
    compMeasurePreserving φ₁ hφ₁ f = compMeasurePreserving φ₂ hφ₂ f := by
  subst h
  rfl

end MeasureTheory.Lp

namespace HilbertTensor

/-! ### Algebraic tensor isometry and completed Fubini embedding -/

section SFiniteEmbedding

variable (𝕜 : Type*) [RCLike 𝕜] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]

/-- The algebraic tensor linear isometry `(Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) →ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν)`
sending `f ⊗ₜ[𝕜] g` to `Lp.prodMul f g`. -/
noncomputable def fubiniTensorAlgebraicIsometry :
    (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) →ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  (TensorProduct.lift (Lp.prodMulL (𝕜 := 𝕜) (μ := μ) (ν := ν)).toLinearMap₁₂).isometryOfInner
    fun u v ↦ TensorProduct.inductionOn u
      (fun f₁ g₁ ↦ TensorProduct.inductionOn v
        (fun f₂ g₂ ↦ by simp [MeasureTheory.Lp.inner_prodMul])
        (fun a b ha hb ↦ by rw [map_add, inner_add_right, inner_add_right, ha, hb]))
      (fun a b ha hb ↦ by rw [map_add, inner_add_left, inner_add_left, ha, hb])

variable {𝕜 μ ν}

/-- Definitional unfolding of `fubiniTensorAlgebraicIsometry` via `TensorProduct.lift` and
`LinearMap.isometryOfInner`. -/
theorem fubiniTensorAlgebraicIsometry_def :
    fubiniTensorAlgebraicIsometry 𝕜 μ ν =
      (TensorProduct.lift (Lp.prodMulL (𝕜 := 𝕜) (μ := μ) (ν := ν)).toLinearMap₁₂).isometryOfInner
        (fun u v ↦ TensorProduct.inductionOn u
          (fun f₁ g₁ ↦ TensorProduct.inductionOn v
            (fun f₂ g₂ ↦ by simp [MeasureTheory.Lp.inner_prodMul])
            (fun a b ha hb ↦ by rw [map_add, inner_add_right, inner_add_right, ha, hb]))
          (fun a b ha hb ↦ by rw [map_add, inner_add_left, inner_add_left, ha, hb])) := by
  rfl

/-- On algebraic pure tensors `f ⊗ₜ[𝕜] g`, `fubiniTensorAlgebraicIsometry` evaluates to the
pointwise product `Lp.prodMul f g`. -/
@[simp, grind =]
theorem fubiniTensorAlgebraicIsometry_tmul (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    fubiniTensorAlgebraicIsometry 𝕜 μ ν (f ⊗ₜ[𝕜] g) = Lp.prodMul f g := by
  simp [fubiniTensorAlgebraicIsometry_def]

variable (𝕜 μ ν)

/-- The continuous linear isometric embedding of `HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)` into
`Lp 𝕜 2 (μ.prod ν)` on `SFinite` measures, extending `fubiniTensorAlgebraicIsometry` to the
uniform completion. -/
noncomputable def fubiniTensorEmbedding :
    HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) →ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  (fubiniTensorAlgebraicIsometry 𝕜 μ ν).fromCompletion

variable {𝕜 μ ν}

/-- On elements of the algebraic tensor product embedded in the completion, `fubiniTensorEmbedding`
agrees with `fubiniTensorAlgebraicIsometry`. -/
@[simp, grind =]
theorem fubiniTensorEmbedding_coe (t : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) :
    fubiniTensorEmbedding 𝕜 μ ν (t : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)) =
      fubiniTensorAlgebraicIsometry 𝕜 μ ν t :=
  (fubiniTensorAlgebraicIsometry 𝕜 μ ν).fromCompletion_apply_coe t

/-- On completed pure tensors, `fubiniTensorEmbedding` evaluates to `Lp.prodMul`. -/
@[simp, grind =]
theorem fubiniTensorEmbedding_tmul (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    fubiniTensorEmbedding 𝕜 μ ν (tmul 𝕜 f g) = Lp.prodMul f g := by
  rw [tmul_def, fubiniTensorEmbedding_coe, fubiniTensorAlgebraicIsometry_tmul]

end SFiniteEmbedding

/-! ### The Fubini Hilbert tensor unitary on `SigmaFinite` measures -/

section FubiniUnitary

variable (𝕜 : Type*) [RCLike 𝕜] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]

/-- On `SigmaFinite` factor measures, `fubiniTensorAlgebraicIsometry` has norm-dense range in
`Lp 𝕜 2 (μ.prod ν)`. -/
theorem denseRange_fubiniTensorAlgebraicIsometry :
    DenseRange (fubiniTensorAlgebraicIsometry 𝕜 μ ν) := by
  rw [denseRange_iff_closure_range]
  have hsub :
      (Submodule.span 𝕜
        {h : Lp 𝕜 2 (μ.prod ν) | ∃ (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν),
          Lp.prodMul f g = h} : Set (Lp 𝕜 2 (μ.prod ν))) ⊆
        Set.range (fubiniTensorAlgebraicIsometry 𝕜 μ ν) := by
    intro h hh
    refine Submodule.span_induction
      (fun x hx ↦ by
        rcases hx with ⟨f, g, rfl⟩
        exact ⟨f ⊗ₜ[𝕜] g, fubiniTensorAlgebraicIsometry_tmul f g⟩)
      ⟨0, map_zero _⟩
      (fun a b _ _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by rw [map_add, hu, hv]⟩)
      (fun c a _ ⟨u, hu⟩ ↦ ⟨c • u, by rw [map_smul, hu]⟩) hh
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  calc
    (Set.univ : Set (Lp 𝕜 2 (μ.prod ν)))
        = closure (Submodule.span 𝕜
            {h : Lp 𝕜 2 (μ.prod ν) | ∃ (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν),
              Lp.prodMul f g = h} : Set (Lp 𝕜 2 (μ.prod ν))) :=
          MeasureTheory.L2.dense_span_range_prodMul.closure_eq.symm
    _ ⊆ closure (Set.range (fubiniTensorAlgebraicIsometry 𝕜 μ ν)) := closure_mono hsub

/-- On `SigmaFinite` factor measures, `fubiniTensorEmbedding` is surjective onto
`Lp 𝕜 2 (μ.prod ν)`. -/
theorem surjective_fubiniTensorEmbedding :
    Function.Surjective (fubiniTensorEmbedding 𝕜 μ ν) := by
  have hclosed : IsClosed (Set.range (fubiniTensorEmbedding 𝕜 μ ν)) :=
    (fubiniTensorEmbedding 𝕜 μ ν).isometry.isUniformInducing.isComplete_range.isClosed
  have hsub : Set.range (fubiniTensorAlgebraicIsometry 𝕜 μ ν) ⊆
      Set.range (fubiniTensorEmbedding 𝕜 μ ν) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(t : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)), fubiniTensorEmbedding_coe t⟩
  rw [← Set.range_eq_univ]
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  calc
    (Set.univ : Set (Lp 𝕜 2 (μ.prod ν)))
        = closure (Set.range (fubiniTensorAlgebraicIsometry 𝕜 μ ν)) :=
          (denseRange_fubiniTensorAlgebraicIsometry 𝕜 μ ν).closure_eq.symm
    _ ⊆ closure (Set.range (fubiniTensorEmbedding 𝕜 μ ν)) := closure_mono hsub
    _ = Set.range (fubiniTensorEmbedding 𝕜 μ ν) := hclosed.closure_eq

/-- The Fubini Hilbert tensor unitary
$\mathcal{F}_{\mu, \nu} : L^2(\mu; \mathbb{K}) \mathbin{\widehat{\otimes}}_{\mathbb{K}}
L^2(\nu; \mathbb{K}) \simeq_{\ell^2} L^2(\mu \otimes \nu; \mathbb{K})$ for `SigmaFinite` measures
`μ` and `ν`, uniquely determined on completed pure tensors by
`tmul 𝕜 f g ↦ Lp.prodMul f g`. -/
noncomputable def fubiniIsometry :
    HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) ≃ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  LinearIsometryEquiv.ofSurjective (fubiniTensorEmbedding 𝕜 μ ν)
    (surjective_fubiniTensorEmbedding 𝕜 μ ν)

/-- Definitional unfolding of `fubiniIsometry` as `LinearIsometryEquiv.ofSurjective` applied to
`fubiniTensorEmbedding`. -/
theorem fubiniIsometry_def :
    fubiniIsometry 𝕜 μ ν =
      LinearIsometryEquiv.ofSurjective (fubiniTensorEmbedding 𝕜 μ ν)
        (surjective_fubiniTensorEmbedding 𝕜 μ ν) := by
  rfl

variable {𝕜 μ ν}

/-- Pointwise evaluation of `fubiniIsometry` agrees with `fubiniTensorEmbedding`. -/
theorem fubiniIsometry_apply_eq_fubiniTensorEmbedding
    (w : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)) :
    fubiniIsometry 𝕜 μ ν w = fubiniTensorEmbedding 𝕜 μ ν w := by
  rw [fubiniIsometry_def]
  exact congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) w

/-- The underlying linear isometry of `fubiniIsometry` is `fubiniTensorEmbedding`. -/
@[simp, grind =]
theorem toLinearIsometry_fubiniIsometry :
    (fubiniIsometry 𝕜 μ ν).toLinearIsometry = fubiniTensorEmbedding 𝕜 μ ν :=
  LinearIsometry.ext fubiniIsometry_apply_eq_fubiniTensorEmbedding

/-- On completed pure tensors, `fubiniIsometry` evaluates to the pointwise product `Lp.prodMul`. -/
@[simp, grind =]
theorem fubiniIsometry_tmul (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    fubiniIsometry 𝕜 μ ν (tmul 𝕜 f g) = Lp.prodMul f g := by
  rw [fubiniIsometry_apply_eq_fubiniTensorEmbedding, fubiniTensorEmbedding_tmul]

/-- The inverse of `fubiniIsometry` sends every pointwise product `Lp.prodMul f g` to the completed
pure tensor `tmul 𝕜 f g`. -/
@[simp, grind =]
theorem fubiniIsometry_symm_prodMul (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    (fubiniIsometry 𝕜 μ ν).symm (Lp.prodMul f g) = tmul 𝕜 f g := by
  apply (fubiniIsometry 𝕜 μ ν).injective
  rw [LinearIsometryEquiv.apply_symm_apply, fubiniIsometry_tmul]

/-- Almost-everywhere representative of `fubiniIsometry 𝕜 μ ν (tmul 𝕜 f g)` as the pointwise
product `p ↦ f p.1 * g p.2`. -/
theorem coeFn_fubiniIsometry_tmul (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    ⇑(fubiniIsometry 𝕜 μ ν (tmul 𝕜 f g)) =ᵐ[μ.prod ν] fun p : α × β ↦ f p.1 * g p.2 := by
  rw [fubiniIsometry_tmul]
  exact Lp.coeFn_prodMul f g

/-- Uniqueness of `fubiniIsometry`: any linear isometric equivalence from
`HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)` to `Lp 𝕜 2 (μ.prod ν)` sending `tmul 𝕜 f g` to
`Lp.prodMul f g` equals `fubiniIsometry 𝕜 μ ν`. -/
theorem eq_fubiniIsometry_of_tmul
    (e : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) ≃ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν))
    (h : ∀ (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν), e (tmul 𝕜 f g) = Lp.prodMul f g) :
    e = fubiniIsometry 𝕜 μ ν :=
  isometryEquiv_ext fun f g ↦ by rw [h f g, fubiniIsometry_tmul]

/-- A continuous linear map out of `HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)` into `Lp 𝕜 2 (μ.prod ν)`
agreeing with `Lp.prodMul` on completed pure tensors coincides with `fubiniIsometry`. -/
theorem eq_toContinuousLinearMap_fubiniIsometry_of_tmul
    (T : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) →L[𝕜] Lp 𝕜 2 (μ.prod ν))
    (h : ∀ (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν), T (tmul 𝕜 f g) = Lp.prodMul f g) :
    T = (fubiniIsometry 𝕜 μ ν).toLinearIsometry.toContinuousLinearMap :=
  hom_ext fun f g ↦ by
    simp only [h f g, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, fubiniIsometry_tmul]

end FubiniUnitary

/-! ### Functoriality, swap coherence, and associator coherence -/

section FunctorialityAndCoherence

variable {𝕜 α β γ : Type*} [RCLike 𝕜]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {κ : Measure γ}

/-- Measure-preserving pullback compatibility: `fubiniIsometry` intertwines `mapL` of
factorwise `Lp.compMeasurePreserving` pullbacks with `Lp.compMeasurePreserving` along
`Prod.map φ₁ φ₂`. -/
theorem fubiniIsometry_comp_mapL_compMeasurePreserving {α' β' : Type*}
    [MeasurableSpace α'] [MeasurableSpace β'] {μ' : Measure α'} {ν' : Measure β'}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite μ'] [SigmaFinite ν']
    {φ₁ : α' → α} {φ₂ : β' → β}
    (hφ₁ : MeasurePreserving φ₁ μ' μ) (hφ₂ : MeasurePreserving φ₂ ν' ν) :
    (fubiniIsometry 𝕜 μ' ν').toLinearIsometry.toContinuousLinearMap ∘L
        mapL (Lp.compMeasurePreservingₗᵢ 𝕜 φ₁ hφ₁).toContinuousLinearMap
          (Lp.compMeasurePreservingₗᵢ 𝕜 φ₂ hφ₂).toContinuousLinearMap =
      (Lp.compMeasurePreservingₗᵢ 𝕜 (Prod.map φ₁ φ₂) (hφ₁.prod hφ₂)).toContinuousLinearMap ∘L
        (fubiniIsometry 𝕜 μ ν).toLinearIsometry.toContinuousLinearMap :=
  hom_ext fun f g ↦ by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, mapL_tmul, Lp.compMeasurePreservingₗᵢ_apply,
      fubiniIsometry_tmul]
    exact (MeasureTheory.L2.compMeasurePreserving_prodMap_prodMul hφ₁ hφ₂ f g).symm

/-- Isometric equivalence functoriality: `fubiniIsometry` intertwines `congrIsometry` of
almost-everywhere invertible measure-preserving pullbacks with `Lp.compMeasurePreservingₗᵢEquiv`
along `Prod.map φ₁ φ₂`. -/
theorem fubiniIsometry_congrIsometry_compMeasurePreservingEquiv {α' β' : Type*}
    [MeasurableSpace α'] [MeasurableSpace β'] {μ' : Measure α'} {ν' : Measure β'}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite μ'] [SigmaFinite ν']
    {φ₁ : α' → α} {ψ₁ : α → α'} {φ₂ : β' → β} {ψ₂ : β → β'}
    (hφ₁ : MeasurePreserving φ₁ μ' μ) (hψ₁ : MeasurePreserving ψ₁ μ μ')
    (hφψ₁ : φ₁ ∘ ψ₁ =ᵐ[μ] id)
    (hφ₂ : MeasurePreserving φ₂ ν' ν) (hψ₂ : MeasurePreserving ψ₂ ν ν')
    (hφψ₂ : φ₂ ∘ ψ₂ =ᵐ[ν] id) :
    (congrIsometry (Lp.compMeasurePreservingₗᵢEquiv 𝕜 hφ₁ hψ₁ hφψ₁)
        (Lp.compMeasurePreservingₗᵢEquiv 𝕜 hφ₂ hψ₂ hφψ₂)).trans (fubiniIsometry 𝕜 μ' ν') =
      (fubiniIsometry 𝕜 μ ν).trans
        (Lp.compMeasurePreservingₗᵢEquiv 𝕜 (hφ₁.prod hφ₂) (hψ₁.prod hψ₂) (by
          filter_upwards [TauCeti.ae_of_ae_fst (β := β) (ν := ν) hφψ₁,
            TauCeti.ae_of_ae_snd (α := α) (μ := μ) hφψ₂] with p hp₁ hp₂
          exact Prod.ext hp₁ hp₂)) :=
  isometryEquiv_ext fun f g ↦ by
    simp only [LinearIsometryEquiv.trans_apply, congrIsometry_tmul,
      Lp.compMeasurePreservingₗᵢEquiv_apply, fubiniIsometry_tmul]
    exact (MeasureTheory.L2.compMeasurePreserving_prodMap_prodMul hφ₁ hφ₂ f g).symm

/-- Braiding / swap coherence: `fubiniIsometry` intertwines `HilbertTensor.commIsometry` with
the coordinate-swap pullback equivalence on `Lp 𝕜 2`. -/
theorem commIsometry_trans_fubiniIsometry [SigmaFinite μ] [SigmaFinite ν] :
    (commIsometry 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)).trans (fubiniIsometry 𝕜 ν μ) =
      (fubiniIsometry 𝕜 μ ν).trans
        (Lp.compMeasurePreservingₗᵢEquiv 𝕜
          (Measure.measurePreserving_swap (μ := ν) (ν := μ))
          (Measure.measurePreserving_swap (μ := μ) (ν := ν))
          (Filter.EventuallyEq.of_eq (funext Prod.swap_swap))) :=
  isometryEquiv_ext fun f g ↦ by
    simp only [LinearIsometryEquiv.trans_apply, commIsometry_tmul, fubiniIsometry_tmul,
      Lp.compMeasurePreservingₗᵢEquiv_apply]
    exact (MeasureTheory.L2.compMeasurePreserving_swap_prodMul f g).symm

/-- Monoidal associator coherence: `HilbertTensor.assocIsometry` intertwines the left-associated
and right-associated iterated Fubini unitaries via pullback along `MeasurableEquiv.prodAssoc`. -/
theorem assocIsometry_fubiniIsometry [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite κ] :
    (assocIsometry 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) (Lp 𝕜 2 κ)).trans
        ((congrIsometry (.refl 𝕜 (Lp 𝕜 2 μ)) (fubiniIsometry 𝕜 ν κ)).trans
          (fubiniIsometry 𝕜 μ (ν.prod κ))) =
      ((congrIsometry (fubiniIsometry 𝕜 μ ν) (.refl 𝕜 (Lp 𝕜 2 κ))).trans
          (fubiniIsometry 𝕜 (μ.prod ν) κ)).trans
        (Lp.compMeasurePreservingₗᵢEquiv 𝕜
          ((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc)
          (measurePreserving_prodAssoc μ ν κ)
          (Filter.EventuallyEq.of_eq
            (funext (MeasurableEquiv.symm_apply_apply MeasurableEquiv.prodAssoc)))) := by
  have hc :
      ((assocIsometry 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) (Lp 𝕜 2 κ)).trans
          ((congrIsometry (.refl 𝕜 (Lp 𝕜 2 μ)) (fubiniIsometry 𝕜 ν κ)).trans
            (fubiniIsometry 𝕜 μ (ν.prod κ)))).toLinearIsometry.toContinuousLinearMap =
        (((congrIsometry (fubiniIsometry 𝕜 μ ν) (.refl 𝕜 (Lp 𝕜 2 κ))).trans
            (fubiniIsometry 𝕜 (μ.prod ν) κ)).trans
          (Lp.compMeasurePreservingₗᵢEquiv 𝕜
            ((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc)
            (measurePreserving_prodAssoc μ ν κ)
            (Filter.EventuallyEq.of_eq
              (funext (MeasurableEquiv.symm_apply_apply
                MeasurableEquiv.prodAssoc))))).toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold_left fun f g h ↦ by
      apply (Lp.compMeasurePreservingₗᵢEquiv 𝕜
        ((measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc)
        (measurePreserving_prodAssoc μ ν κ)
        (Filter.EventuallyEq.of_eq
          (funext (MeasurableEquiv.symm_apply_apply MeasurableEquiv.prodAssoc)))).symm.injective
      simp only [LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply,
        assocIsometry_tmul, congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq,
        fubiniIsometry_tmul, LinearIsometryEquiv.symm_apply_apply,
        Lp.compMeasurePreservingₗᵢEquiv_symm_apply]
      exact MeasureTheory.L2.compMeasurePreserving_prodAssoc_prodMul f g h
  exact LinearIsometryEquiv.ext fun w ↦ DFunLike.congr_fun hc w

end FunctorialityAndCoherence

end HilbertTensor
