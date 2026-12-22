module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Riesz-Weighted Product `L²` Spaces and Bilinear Riesz Exchange Pairings

Let `E` be a finite-dimensional real normed space of dimension `N = Module.finrank ℝ E` equipped
with its Borel `σ`-algebra and an additive Haar measure `ν`, and let `0 ≤ μ < N`. This module
develops the Riesz-weighted product Hilbert space `RieszProductL2 ν μ = L²(E × E, ν_μ)` and the
bilinear Riesz exchange pairing on `L^{4N / (2N - μ)}(E, ν)`.

## Main declarations

* `MeasureTheory.rieszProductWeight`, `MeasureTheory.rieszProductWeight_def`,
  `MeasureTheory.rieszProductWeight_nonneg`, `MeasureTheory.rieszProductWeight_pos`,
  `MeasureTheory.rieszProductWeight_zero`, `MeasureTheory.rieszProductWeight_swap`,
  `MeasureTheory.measurable_rieszProductWeight`, `MeasureTheory.ae_fst_ne_snd_prod`,
  `MeasureTheory.ae_rieszProductWeight_pos`.
* `MeasureTheory.rieszProdMeasure`, `MeasureTheory.rieszProdMeasure_def`,
  `MeasureTheory.rieszProdMeasure_zero`, `MeasureTheory.rieszProdMeasure_absolutelyContinuous`,
  `MeasureTheory.prod_absolutelyContinuous_rieszProdMeasure`,
  `MeasureTheory.map_swap_rieszProdMeasure`,
  `MeasureTheory.measurePreserving_swap_rieszProdMeasure`.
* `MeasureTheory.RieszProductL2`, `MeasureTheory.integrable_rieszProdMeasure_iff`,
  `MeasureTheory.integral_rieszProdMeasure_eq_integral_prod`,
  `MeasureTheory.rieszProductL2Isometry`, `MeasureTheory.rieszProductL2Isometry_def`,
  `MeasureTheory.coeFn_rieszProductL2Isometry`, `MeasureTheory.coeFn_rieszProductL2Isometry_symm`,
  `MeasureTheory.integrable_sq_mul_rieszProductWeight`,
  `MeasureTheory.norm_sq_rieszProductL2_eq_integral`,
  `MeasureTheory.inner_rieszProductL2_eq_integral`, `MeasureTheory.rieszProductL2Swap`,
  `MeasureTheory.coeFn_rieszProductL2Swap`, `MeasureTheory.IsSymmRieszKernel`,
  `MeasureTheory.isSymmRieszKernel_iff_swap_eq`, `MeasureTheory.isSymmRieszKernel_iff_ae_prod`.
* `MeasureTheory.bilinearRieszExp`, `MeasureTheory.bilinearRieszExp_def`,
  `MeasureTheory.bilinearRieszExp_zero`, `MeasureTheory.one_le_bilinearRieszExp`,
  `MeasureTheory.two_le_bilinearRieszExp`, `MeasureTheory.two_lt_bilinearRieszExp`,
  `MeasureTheory.bilinearRieszExp_lt_four`, `MeasureTheory.exists_rieszProd_rankOne_const`,
  `MeasureTheory.memLp_prod_mul_rieszProdMeasure`, `MeasureTheory.rankOneRieszKernel`,
  `MeasureTheory.norm_sq_rankOneRieszKernel`,
  `MeasureTheory.isSymmRieszKernel_rankOneRieszKernel_self`,
  `MeasureTheory.memLp_weightedRankOne_rieszProdMeasure`,
  `MeasureTheory.weightedRankOneRieszKernel`, `MeasureTheory.norm_sq_weightedRankOneRieszKernel`.
* `MeasureTheory.rieszExchangeOp`, `MeasureTheory.bilinearRieszPairing`,
  `MeasureTheory.integrable_bilinearRieszIntegrand`,
  `MeasureTheory.inner_rankOneRieszKernel_eq_bilinearRieszPairing`,
  `MeasureTheory.abs_bilinearRieszPairing_le_norm_mul_rankOne`,
  `MeasureTheory.exists_bilinearRieszPairing_const`,
  `MeasureTheory.abs_bilinearRieszPairing_zero_le`, `MeasureTheory.bilinearRieszPairing_symm`,
  `MeasureTheory.bilinearRieszPairing_eq_integral_mul_rieszExchangeOp`,
  `MeasureTheory.bilinearRieszPairing_weightedRankOne`, `MeasureTheory.bilinearRieszFormCLM`,
  `MeasureTheory.exists_norm_bilinearRieszFormCLM_le`.
* `MeasureTheory.bilinearRieszPairing_witness_half`,
  `MeasureTheory.bilinearRieszPairing_weightedRankOne_witness_half`,
  `MeasureTheory.bilinearRieszPairing_witness_zero`,
  `MeasureTheory.exists_isSymmRieszKernel_half`,
  `MeasureTheory.exists_not_isSymmRieszKernel_half`,
  `MeasureTheory.exists_isSymmRieszKernel_zero`,
  `MeasureTheory.exists_not_isSymmRieszKernel_zero`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Metric Set Module
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Riesz product weight, weighted product measure, and `RieszProductL2` -/

section WeightAndMeasure

variable {E : Type*} [NormedAddCommGroup E]

/-- The Riesz product weight `z ↦ ‖z.1 - z.2‖ ^ (-μ)` on `E × E`. -/
def rieszProductWeight (μ : ℝ) (z : E × E) : ℝ :=
  ‖z.1 - z.2‖ ^ (-μ)

/-- Unfolded formula for `rieszProductWeight`. -/
theorem rieszProductWeight_def (μ : ℝ) (z : E × E) :
    rieszProductWeight μ z = ‖z.1 - z.2‖ ^ (-μ) :=
  rfl

/-- `rieszProductWeight` is everywhere nonnegative. -/
theorem rieszProductWeight_nonneg (μ : ℝ) (z : E × E) : 0 ≤ rieszProductWeight μ z :=
  Real.rpow_nonneg (norm_nonneg _) _

/-- `rieszProductWeight` is strictly positive off the diagonal. -/
theorem rieszProductWeight_pos {μ : ℝ} {z : E × E} (h : z.1 ≠ z.2) :
    0 < rieszProductWeight μ z :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _

/-- At `μ = 0`, the Riesz product weight is identically `1`. -/
@[simp, grind =]
theorem rieszProductWeight_zero (z : E × E) : rieszProductWeight (0 : ℝ) z = 1 := by
  simp [rieszProductWeight_def]

/-- The Riesz product weight is symmetric under coordinate swap. -/
@[simp, grind =]
theorem rieszProductWeight_swap (μ : ℝ) (z : E × E) :
    rieszProductWeight μ z.swap = rieszProductWeight μ z := by
  simp [rieszProductWeight_def, norm_sub_rev]

/-- `rieszProductWeight` is Borel measurable on `E × E`. -/
theorem measurable_rieszProductWeight [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : ℝ) :
    Measurable (rieszProductWeight (E := E) μ) := by
  unfold rieszProductWeight
  fun_prop

/-- The Riesz-weighted product measure `‖x - y‖ ^ (-μ) d(ν × ν)(x, y)` on `E × E`. -/
def rieszProdMeasure [MeasurableSpace E] (ν : Measure E) (μ : ℝ) : Measure (E × E) :=
  (ν.prod ν).withDensity fun z ↦ ENNReal.ofReal (rieszProductWeight μ z)

/-- Unfolded formula for `rieszProdMeasure`. -/
theorem rieszProdMeasure_def [MeasurableSpace E] (ν : Measure E) (μ : ℝ) :
    rieszProdMeasure ν μ = (ν.prod ν).withDensity fun z ↦ ENNReal.ofReal (rieszProductWeight μ z) :=
  rfl

/-- At `μ = 0`, the Riesz-weighted product measure coincides with `ν.prod ν`. -/
@[simp, grind =]
theorem rieszProdMeasure_zero [MeasurableSpace E] (ν : Measure E) :
    rieszProdMeasure ν 0 = ν.prod ν := by
  simp [rieszProdMeasure_def]

/-- `rieszProdMeasure ν μ` is absolutely continuous with respect to `ν.prod ν`. -/
theorem rieszProdMeasure_absolutelyContinuous [MeasurableSpace E] (ν : Measure E) (μ : ℝ) :
    rieszProdMeasure ν μ ≪ ν.prod ν :=
  withDensity_absolutelyContinuous _ _

/-- Swapping coordinates preserves `rieszProdMeasure ν μ` for any `s`-finite measure `ν`. -/
theorem map_swap_rieszProdMeasure [MeasurableSpace E] (ν : Measure E) [SFinite ν] (μ : ℝ) :
    (rieszProdMeasure ν μ).map Prod.swap = rieszProdMeasure ν μ := by
  rw [rieszProdMeasure_def]
  change ((ν.prod ν).withDensity _).map (MeasurableEquiv.prodComm : E × E ≃ᵐ E × E) = _
  rw [MeasurableEquiv.map_withDensity]
  have hmap : (ν.prod ν).map (MeasurableEquiv.prodComm : E × E ≃ᵐ E × E) = ν.prod ν :=
    Measure.prod_swap
  rw [hmap]
  congr 1
  funext z
  exact congrArg ENNReal.ofReal (rieszProductWeight_swap μ z)

/-- Coordinate swap is measure-preserving on `(E × E, rieszProdMeasure ν μ)`. -/
theorem measurePreserving_swap_rieszProdMeasure [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    (μ : ℝ) :
    MeasurePreserving (Prod.swap : E × E → E × E) (rieszProdMeasure ν μ) (rieszProdMeasure ν μ) :=
  ⟨measurable_swap, map_swap_rieszProdMeasure ν μ⟩

section HaarDiagonal

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a nontrivial finite-dimensional real normed space with an additive Haar measure `ν`, the
diagonal `{z : E × E | z.1 = z.2}` has `(ν.prod ν)`-measure zero. -/
theorem ae_fst_ne_snd_prod (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∀ᵐ z : E × E ∂(ν.prod ν), z.1 ≠ z.2 := by
  have hmeas : MeasurableSet {z : E × E | z.1 = z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [ae_iff]
  change (ν.prod ν) {z : E × E | ¬ z.1 ≠ z.2} = 0
  simp only [not_not]
  rw [Measure.prod_apply hmeas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas)]
  refine .of_forall fun x ↦ ?_
  dsimp only [Pi.zero_apply]
  have hpre : Prod.mk x ⁻¹' {z : E × E | z.1 = z.2} = {x} := by ext y; simp [eq_comm]
  rw [hpre, measure_singleton]

/-- On a nontrivial finite-dimensional real normed space with Haar measure `ν`, the Riesz product
weight is strictly positive `(ν.prod ν)`-almost everywhere. -/
theorem ae_rieszProductWeight_pos (ν : Measure E) [ν.IsAddHaarMeasure] (μ : ℝ) :
    ∀ᵐ z : E × E ∂(ν.prod ν), 0 < rieszProductWeight μ z :=
  (ae_fst_ne_snd_prod ν).mono fun _ hz ↦ rieszProductWeight_pos hz

/-- On a nontrivial finite-dimensional real normed space with Haar measure `ν`, `ν.prod ν` is
absolutely continuous with respect to `rieszProdMeasure ν μ`. -/
theorem prod_absolutelyContinuous_rieszProdMeasure (ν : Measure E) [ν.IsAddHaarMeasure] (μ : ℝ) :
    ν.prod ν ≪ rieszProdMeasure ν μ :=
  absolutelyContinuous_withDensity_ofReal (measurable_rieszProductWeight μ).aemeasurable
    (ae_rieszProductWeight_pos ν μ)

end HaarDiagonal

/-- The Riesz-weighted product Hilbert space `L²_μ(E × E) := Lp ℝ 2 (rieszProdMeasure ν μ)`. -/
abbrev RieszProductL2 [MeasurableSpace E] (ν : Measure E) (μ : ℝ) : Type _ :=
  Lp ℝ 2 (rieszProdMeasure ν μ)

section WeightedIntegrals

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- `g` is integrable with respect to `rieszProdMeasure ν μ` iff `z ↦ g z * ‖z.1 - z.2‖ ^ (-μ)`
is integrable with respect to `ν.prod ν`. -/
theorem integrable_rieszProdMeasure_iff {ν : Measure E} {μ : ℝ} {g : E × E → ℝ} :
    Integrable g (rieszProdMeasure ν μ) ↔
      Integrable (fun z : E × E ↦ g z * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) := by
  rw [rieszProdMeasure_def,
    integrable_withDensity_iff (measurable_rieszProductWeight μ).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (rieszProductWeight_nonneg μ z), rieszProductWeight_def]

/-- Bochner integration against `rieszProdMeasure ν μ` equals weighted integration against
`ν.prod ν`. -/
theorem integral_rieszProdMeasure_eq_integral_prod (ν : Measure E) (μ : ℝ) (g : E × E → ℝ) :
    ∫ z : E × E, g z ∂(rieszProdMeasure ν μ) =
      ∫ z : E × E, g z * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) := by
  rw [rieszProdMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_rieszProductWeight μ).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (rieszProductWeight_nonneg μ z), smul_eq_mul, mul_comm,
    rieszProductWeight_def]

/-- For every `ρ ∈ RieszProductL2 ν μ`, `z ↦ (ρ z) ^ 2 * ‖z.1 - z.2‖ ^ (-μ)` is `(ν.prod ν)`-
integrable. -/
theorem integrable_sq_mul_rieszProductWeight {ν : Measure E} {μ : ℝ} (ρ : RieszProductL2 ν μ) :
    Integrable (fun z : E × E ↦ (ρ z) ^ 2 * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) := by
  rw [← integrable_rieszProdMeasure_iff]
  exact ((Lp.memLp ρ).integrable_mul (Lp.memLp ρ)).congr (.of_forall fun z ↦ by simp [sq])

/-- Squared `RieszProductL2` norm identity:
`‖ρ‖ ^ 2 = ∫ z, (ρ z) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν)`. -/
theorem norm_sq_rieszProductL2_eq_integral {ν : Measure E} {μ : ℝ} (ρ : RieszProductL2 ν μ) :
    ‖ρ‖ ^ 2 = ∫ z : E × E, (ρ z) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_rieszProdMeasure_eq_integral_prod]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Hilbert inner product identity on `RieszProductL2`:
`⟪ρ₁, ρ₂⟫ = ∫ z, ρ₁ z * ρ₂ z * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν)`. -/
theorem inner_rieszProductL2_eq_integral {ν : Measure E} {μ : ℝ} (ρ₁ ρ₂ : RieszProductL2 ν μ) :
    ⟪ρ₁, ρ₂⟫ = ∫ z : E × E, ρ₁ z * ρ₂ z * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) := by
  rw [L2.inner_def, integral_rieszProdMeasure_eq_integral_prod]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm (ρ₂ z)]

end WeightedIntegrals

section Isometry

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linear isometric equivalence `RieszProductL2 ν μ ≃ₗᵢ[ℝ] Lp ℝ 2 (ν.prod ν)` given by
multiplying by `√(‖x - y‖ ^ (-μ))`, built directly on `TauCeti.weightL2Isometry`. -/
def rieszProductL2Isometry (ν : Measure E) [ν.IsAddHaarMeasure] (μ : ℝ) :
    RieszProductL2 ν μ ≃ₗᵢ[ℝ] Lp ℝ 2 (ν.prod ν) :=
  TauCeti.weightL2Isometry ℝ (ν.prod ν) (rieszProductWeight μ)
    (ae_rieszProductWeight_pos ν μ) (measurable_rieszProductWeight μ).aemeasurable

/-- Unfolded formula for `rieszProductL2Isometry`. -/
theorem rieszProductL2Isometry_def (ν : Measure E) [ν.IsAddHaarMeasure] (μ : ℝ) :
    rieszProductL2Isometry ν μ =
      TauCeti.weightL2Isometry ℝ (ν.prod ν) (rieszProductWeight μ)
        (ae_rieszProductWeight_pos ν μ) (measurable_rieszProductWeight μ).aemeasurable :=
  rfl

/-- Pointwise a.e. action of `rieszProductL2Isometry`. -/
theorem coeFn_rieszProductL2Isometry (ν : Measure E) [ν.IsAddHaarMeasure] (μ : ℝ)
    (ρ : RieszProductL2 ν μ) :
    (rieszProductL2Isometry ν μ ρ : E × E → ℝ) =ᵐ[ν.prod ν]
      fun z ↦ √(rieszProductWeight μ z) * ρ z :=
  TauCeti.coeFn_weightL2Isometry ℝ (ν.prod ν) (rieszProductWeight μ)
    (ae_rieszProductWeight_pos ν μ) (measurable_rieszProductWeight μ).aemeasurable ρ

/-- Pointwise a.e. action of `(rieszProductL2Isometry ν μ).symm`. -/
theorem coeFn_rieszProductL2Isometry_symm (ν : Measure E) [ν.IsAddHaarMeasure] (μ : ℝ)
    (g : Lp ℝ 2 (ν.prod ν)) :
    ((rieszProductL2Isometry ν μ).symm g : E × E → ℝ) =ᵐ[ν.prod ν]
      fun z ↦ (√(rieszProductWeight μ z))⁻¹ * g z :=
  TauCeti.coeFn_weightL2Isometry_symm ℝ (ν.prod ν) (rieszProductWeight μ)
    (ae_rieszProductWeight_pos ν μ) (measurable_rieszProductWeight μ).aemeasurable g

end Isometry

section SwapSymmetry

variable [MeasurableSpace E]

/-- The involutive coordinate-swap linear isometry `(x, y) ↦ (y, x)` on `RieszProductL2 ν μ`. -/
def rieszProductL2Swap (ν : Measure E) [SFinite ν] (μ : ℝ) :
    RieszProductL2 ν μ ≃ₗᵢ[ℝ] RieszProductL2 ν μ where
  toFun := Lp.compMeasurePreserving Prod.swap (measurePreserving_swap_rieszProdMeasure ν μ)
  invFun := Lp.compMeasurePreserving Prod.swap (measurePreserving_swap_rieszProdMeasure ν μ)
  map_add' :=
    (Lp.compMeasurePreserving Prod.swap (measurePreserving_swap_rieszProdMeasure ν μ)).map_add
  map_smul' c ρ := by
    have hmp := measurePreserving_swap_rieszProdMeasure (E := E) ν μ
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • ρ) hmp,
      Lp.coeFn_smul c (Lp.compMeasurePreserving Prod.swap hmp ρ),
      Lp.coeFn_compMeasurePreserving ρ hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c ρ)] with z h1 h2 h3 h4
    simp only [RingHom.id_apply] at *
    rw [h1, h2, Pi.smul_apply, h3]
    simpa only [Function.comp_apply, Pi.smul_apply] using h4
  left_inv ρ := by
    have hmp := measurePreserving_swap_rieszProdMeasure (E := E) ν μ
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving Prod.swap hmp ρ) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving ρ hmp)] with z h1 h2
    simpa only [Function.comp_apply, Prod.swap_swap] using h1.trans h2
  right_inv ρ := by
    have hmp := measurePreserving_swap_rieszProdMeasure (E := E) ν μ
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving Prod.swap hmp ρ) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving ρ hmp)] with z h1 h2
    simpa only [Function.comp_apply, Prod.swap_swap] using h1.trans h2
  norm_map' ρ := Lp.norm_compMeasurePreserving ρ (measurePreserving_swap_rieszProdMeasure ν μ)

/-- Pointwise a.e. action of `rieszProductL2Swap`. -/
theorem coeFn_rieszProductL2Swap (ν : Measure E) [SFinite ν] (μ : ℝ) (ρ : RieszProductL2 ν μ) :
    (rieszProductL2Swap ν μ ρ : E × E → ℝ) =ᵐ[rieszProdMeasure ν μ] fun z ↦ ρ z.swap :=
  Lp.coeFn_compMeasurePreserving ρ (measurePreserving_swap_rieszProdMeasure ν μ)

/-- `rieszProductL2Swap ν μ` is its own inverse. -/
@[simp, grind =]
theorem rieszProductL2Swap_symm (ν : Measure E) [SFinite ν] (μ : ℝ) :
    (rieszProductL2Swap ν μ).symm = rieszProductL2Swap ν μ :=
  rfl

/-- Applying `rieszProductL2Swap ν μ` twice is the identity. -/
@[simp, grind =]
theorem rieszProductL2Swap_apply_swap (ν : Measure E) [SFinite ν] (μ : ℝ)
    (ρ : RieszProductL2 ν μ) :
    rieszProductL2Swap ν μ (rieszProductL2Swap ν μ ρ) = ρ :=
  (rieszProductL2Swap ν μ).left_inv ρ

/-- A kernel `ρ ∈ RieszProductL2 ν μ` is symmetric if `ρ (x, y) = ρ (y, x)` for
`(rieszProdMeasure ν μ)`-almost every `(x, y)`. -/
def IsSymmRieszKernel {ν : Measure E} {μ : ℝ} (ρ : RieszProductL2 ν μ) : Prop :=
  (ρ : E × E → ℝ) =ᵐ[rieszProdMeasure ν μ] fun z ↦ ρ z.swap

/-- Unfolded formula for `IsSymmRieszKernel`. -/
theorem isSymmRieszKernel_def {ν : Measure E} {μ : ℝ} (ρ : RieszProductL2 ν μ) :
    IsSymmRieszKernel ρ ↔ (ρ : E × E → ℝ) =ᵐ[rieszProdMeasure ν μ] fun z ↦ ρ z.swap :=
  Iff.rfl

/-- Symmetry of a kernel is equivalent to being fixed by `rieszProductL2Swap`. -/
@[simp, grind =]
theorem isSymmRieszKernel_iff_swap_eq {ν : Measure E} [SFinite ν] {μ : ℝ}
    (ρ : RieszProductL2 ν μ) :
    IsSymmRieszKernel ρ ↔ rieszProductL2Swap ν μ ρ = ρ := by
  rw [isSymmRieszKernel_def]
  refine ⟨fun h ↦ Lp.ext ((coeFn_rieszProductL2Swap ν μ ρ).trans h.symm), fun h ↦ ?_⟩
  have h' := coeFn_rieszProductL2Swap ν μ ρ
  rwa [h] at h'

/-- On a nontrivial finite-dimensional space with Haar measure `ν`, `IsSymmRieszKernel ρ` is
equivalent to `(ν.prod ν)`-a.e. symmetry `ρ (x, y) = ρ (y, x)`. -/
theorem isSymmRieszKernel_iff_ae_prod [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ} (ρ : RieszProductL2 ν μ) :
    IsSymmRieszKernel ρ ↔ (ρ : E × E → ℝ) =ᵐ[ν.prod ν] fun z ↦ ρ z.swap :=
  ⟨fun h ↦ (prod_absolutelyContinuous_rieszProdMeasure ν μ).ae_eq h,
    fun h ↦ (rieszProdMeasure_absolutelyContinuous ν μ).ae_eq h⟩

/-- The zero kernel in `RieszProductL2 ν μ` is symmetric. -/
theorem isSymmRieszKernel_zero {ν : Measure E} [SFinite ν] {μ : ℝ} :
    IsSymmRieszKernel (0 : RieszProductL2 ν μ) := by
  rw [isSymmRieszKernel_iff_swap_eq, map_zero]

/-- The sum of two symmetric kernels in `RieszProductL2 ν μ` is symmetric. -/
theorem isSymmRieszKernel_add {ν : Measure E} [SFinite ν] {μ : ℝ} {ρ₁ ρ₂ : RieszProductL2 ν μ}
    (h₁ : IsSymmRieszKernel ρ₁) (h₂ : IsSymmRieszKernel ρ₂) :
    IsSymmRieszKernel (ρ₁ + ρ₂) := by
  rw [isSymmRieszKernel_iff_swap_eq] at h₁ h₂ ⊢
  rw [map_add, h₁, h₂]

/-- Real scalar multiples of a symmetric kernel in `RieszProductL2 ν μ` are symmetric. -/
theorem isSymmRieszKernel_smul {ν : Measure E} [SFinite ν] {μ : ℝ} (c : ℝ)
    {ρ : RieszProductL2 ν μ} (h : IsSymmRieszKernel ρ) :
    IsSymmRieszKernel (c • ρ) := by
  rw [isSymmRieszKernel_iff_swap_eq] at h ⊢
  rw [map_smul, h]

/-- The negation of a symmetric kernel in `RieszProductL2 ν μ` is symmetric. -/
theorem isSymmRieszKernel_neg {ν : Measure E} [SFinite ν] {μ : ℝ} {ρ : RieszProductL2 ν μ}
    (h : IsSymmRieszKernel ρ) :
    IsSymmRieszKernel (-ρ) := by
  rw [isSymmRieszKernel_iff_swap_eq] at h ⊢
  rw [map_neg, h]

end SwapSymmetry

end WeightAndMeasure

/-! ### 2. Bilinear Riesz exponent, HLS rank-one bounds, and rank-one kernels -/

section ExponentAndRankOne

/-- The Lebesgue exponent `4 N / (2 N - μ)` in `ℝ≥0∞` for the bilinear Riesz exchange pairing
with kernel weight `‖x - y‖ ^ (-μ)`, where `N = Module.finrank ℝ E`. -/
def bilinearRieszExp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * (finrank ℝ E : ℝ) / (2 * (finrank ℝ E : ℝ) - μ))

/-- Unfolded formula for `bilinearRieszExp`. -/
theorem bilinearRieszExp_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ℝ) :
    bilinearRieszExp E μ =
      ENNReal.ofReal (4 * (finrank ℝ E : ℝ) / (2 * (finrank ℝ E : ℝ) - μ)) :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At `μ = 0`, the bilinear Riesz exponent equals `2`. -/
@[simp, grind =]
theorem bilinearRieszExp_zero [FiniteDimensional ℝ E] [Nontrivial E] :
    bilinearRieszExp E 0 = 2 := by
  have hN : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [bilinearRieszExp_def, sub_zero, show 4 * (finrank ℝ E : ℝ) / (2 * (finrank ℝ E : ℝ)) = 2 by
    field_simp [hN]; ring]
  norm_num

/-- For `0 ≤ μ < finrank ℝ E`, `2 ≤ bilinearRieszExp E μ`. -/
theorem two_le_bilinearRieszExp {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    (2 : ℝ≥0∞) ≤ bilinearRieszExp E μ := by
  have hden : 0 < 2 * (finrank ℝ E : ℝ) - μ := by linarith [hμ₀.trans_lt hμN]
  rw [bilinearRieszExp_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hden).mpr (by linarith))

/-- For `0 ≤ μ < finrank ℝ E`, `1 ≤ bilinearRieszExp E μ`. -/
theorem one_le_bilinearRieszExp {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    (1 : ℝ≥0∞) ≤ bilinearRieszExp E μ :=
  one_le_two.trans (two_le_bilinearRieszExp hμ₀ hμN)

/-- For `0 < μ < finrank ℝ E`, `2 < bilinearRieszExp E μ`. -/
theorem two_lt_bilinearRieszExp {μ : ℝ} (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) :
    (2 : ℝ≥0∞) < bilinearRieszExp E μ := by
  have hN : (0 : ℝ) < finrank ℝ E := hμ₀.trans hμN
  have hden : 0 < 2 * (finrank ℝ E : ℝ) - μ := by linarith
  rw [bilinearRieszExp_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) hden)).mpr
    ((lt_div_iff₀ hden).mpr (by linarith))

/-- For `0 ≤ μ < finrank ℝ E`, `bilinearRieszExp E μ < 4`. -/
theorem bilinearRieszExp_lt_four {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    bilinearRieszExp E μ < 4 := by
  have hden : 0 < 2 * (finrank ℝ E : ℝ) - μ := by linarith [hμ₀.trans_lt hμN]
  rw [bilinearRieszExp_def, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ((div_lt_iff₀ hden).mpr (by linarith))

/-- For `0 ≤ μ < finrank ℝ E`, `bilinearRieszExp E μ` is nonzero. -/
theorem bilinearRieszExp_ne_zero {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    bilinearRieszExp E μ ≠ 0 :=
  (zero_lt_two.trans_le (two_le_bilinearRieszExp hμ₀ hμN)).ne'

/-- `bilinearRieszExp E μ` is always finite (not equal to `∞`). -/
theorem bilinearRieszExp_ne_top {μ : ℝ} : bilinearRieszExp E μ ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- For `0 ≤ μ < finrank ℝ E`, `(bilinearRieszExp E μ).toReal = 4 N / (2 N - μ)`. -/
theorem bilinearRieszExp_toReal {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    (bilinearRieszExp E μ).toReal = 4 * (finrank ℝ E : ℝ) / (2 * (finrank ℝ E : ℝ) - μ) := by
  have hN : (0 : ℝ) < finrank ℝ E := hμ₀.trans_lt hμN
  have hden : 0 < 2 * (finrank ℝ E : ℝ) - μ := by linarith
  rw [bilinearRieszExp_def, ENNReal.toReal_ofReal (div_nonneg (by positivity) hden.le)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma eLpNorm_sq_eq_eLpNorm_two_mul_sq [MeasurableSpace E] {ν : Measure E} {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqt : q ≠ ∞) {ψ : E → ℝ} (hψ : AEStronglyMeasurable ψ ν) :
    eLpNorm (fun x ↦ (ψ x) ^ 2) q ν = (eLpNorm ψ (2 * q) ν) ^ 2 := by
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have h2qr : (2 * q).toReal = 2 * q.toReal := by rw [ENNReal.toReal_mul]; norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun x ↦ (ψ x) ^ 2) hq0 hqt (hψ.pow 2),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (mul_ne_zero two_ne_zero hq0)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hqt) hψ]
  have hint : ∫⁻ x, ‖(ψ x) ^ 2‖ₑ ^ q.toReal ∂ν = ∫⁻ x, ‖ψ x‖ₑ ^ (2 * q).toReal ∂ν :=
    lintegral_congr fun x ↦ by
      rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, h2qr, Nat.cast_ofNat]
  rw [hint, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, h2qr, Nat.cast_ofNat]
  congr 1
  field_simp [hqpos.ne']

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma integral_sq_eq_eLpNorm_two_sq [MeasurableSpace E] {ν : Measure E} {f : E → ℝ}
    (hf : MemLp f 2 ν) : ∫ x, (f x) ^ 2 ∂ν = (eLpNorm f 2 ν).toReal ^ 2 := by
  have h1 := integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ sq_nonneg (f x))
    (hf.aestronglyMeasurable.pow 2)
  have h2 := eLpNorm_sq_eq_eLpNorm_two_mul_sq one_ne_zero ENNReal.one_ne_top
    hf.aestronglyMeasurable
  rw [mul_one, eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ (f x) ^ 2)
    (hf.aestronglyMeasurable.pow 2)] at h2
  rw [h1, show (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂ν) = ∫⁻ x, ‖(f x) ^ 2‖ₑ ∂ν from
    lintegral_congr fun x ↦ (Real.eNorm_of_nonneg (sq_nonneg (f x))).symm, h2, ENNReal.toReal_pow]

omit [NormedSpace ℝ E] in
private lemma enorm_rpow_neg_mul_le (μ : ℝ) (x y : E) (a : ℝ) :
    ‖‖x - y‖ ^ (-μ) * a‖ₑ ≤ ‖x - y‖ₑ ^ (-μ) * ‖a‖ₑ := by
  rw [eNorm_mul]
  gcongr
  rw [← eNorm_norm (x - y)]
  rcases lt_or_ge (-μ) 0 with hγ | hγ
  · rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, eNorm_zero, ENNReal.zero_rpow_of_neg hγ]; exact le_top
    · rw [Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg hpos.le,
        ENNReal.ofReal_rpow_of_pos hpos]
  · exact (Real.eNorm_rpow_of_nonneg (norm_nonneg _) hγ).le

private lemma exists_rieszProd_rankOne_const_pos [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] {μ : ℝ} (hμ₀ : 0 < μ)
    (hμN : μ < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ φ : E → ℝ,
      MemLp ψ (bilinearRieszExp E μ) ν → MemLp φ (bilinearRieszExp E μ) ν →
      Integrable (fun z : E × E ↦ (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) ∧
      ∫ z : E × E, (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) ≤
        C ^ 2 * (eLpNorm ψ (bilinearRieszExp E μ) ν).toReal ^ 2 *
          (eLpNorm φ (bilinearRieszExp E μ) ν).toReal ^ 2 := by
  set N : ℝ := (finrank ℝ E : ℝ)
  have hN : 0 < N := hμ₀.trans hμN
  set α : ℝ := N - μ
  have hα₀ : 0 < α := sub_pos.mpr hμN
  have hden : 0 < 2 * N - μ := by linarith
  set r : ℝ≥0 := Real.toNNReal (2 * N / (2 * N - μ))
  set r' : ℝ≥0 := Real.toNNReal (2 * N / μ)
  have hr_val : (r : ℝ) = 2 * N / (2 * N - μ) :=
    Real.coe_toNNReal _ (div_nonneg (by positivity) hden.le)
  have hr'_val : (r' : ℝ) = 2 * N / μ :=
    Real.coe_toNNReal _ (div_nonneg (by positivity) hμ₀.le)
  have hr_gt_one : (1 : ℝ≥0) < r := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hr_val, one_lt_div hden]; linarith
  have hr_conj : (r : ℝ).HolderConjugate (r' : ℝ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by exact_mod_cast hr_gt_one, ?_⟩
    rw [hr_val, hr'_val]; field_simp [hN.ne', hden.ne', hμ₀.ne']; ring
  have hr_hls : (r' : ℝ)⁻¹ = (r : ℝ)⁻¹ - α / N := by
    rw [hr_val, hr'_val]; dsimp only [α]; field_simp [hN.ne', hden.ne', hμ₀.ne']; ring
  have h2r : 2 * (r : ℝ≥0∞) = bilinearRieszExp E μ := by
    rw [bilinearRieszExp_def, ← ENNReal.ofReal_coe_nnreal,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), hr_val]
    congr 1; dsimp only [N]; ring
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (F := ℝ) ν hα₀ hr_gt_one hr_hls
  refine ⟨Real.sqrt ((C₀ : ℝ) + 1), Real.sqrt_pos.mpr (by positivity), fun ψ φ hψ hφ ↦ ?_⟩
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hr_gt_one).ne'
  have hψ2_eLp : eLpNorm (fun x ↦ (ψ x) ^ 2) r ν = (eLpNorm ψ (bilinearRieszExp E μ) ν) ^ 2 := by
    rw [← h2r]
    exact eLpNorm_sq_eq_eLpNorm_two_mul_sq hr0 ENNReal.coe_ne_top hψ.aestronglyMeasurable
  have hφ2_eLp : eLpNorm (fun x ↦ (φ x) ^ 2) r ν = (eLpNorm φ (bilinearRieszExp E μ) ν) ^ 2 := by
    rw [← h2r]
    exact eLpNorm_sq_eq_eLpNorm_two_mul_sq hr0 ENNReal.coe_ne_top hφ.aestronglyMeasurable
  have hψ2 : MemLp (fun x ↦ (ψ x) ^ 2) r ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero hr0, hψ2_eLp]; exact ENNReal.pow_lt_top hψ.eLpNorm_lt_top
  have hφ2 : MemLp (fun x ↦ (φ x) ^ 2) r ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero hr0, hφ2_eLp]; exact ENNReal.pow_lt_top hφ.eLpNorm_lt_top
  have hpot_meas : AEMeasurable (TauCeti.rieszPotential ν α fun y ↦ (φ y) ^ 2) ν :=
    TauCeti.aemeasurable_rieszPotential hφ2.aestronglyMeasurable.eNorm
  have hholder :
      ∫⁻ x, ‖(ψ x) ^ 2‖ₑ * TauCeti.rieszPotential ν α (fun y ↦ (φ y) ^ 2) x ∂ν ≤
        eLpNorm (fun x ↦ (ψ x) ^ 2) r ν *
          eLpNorm (TauCeti.rieszPotential ν α fun y ↦ (φ y) ^ 2) r' ν := by
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hr_conj
      hψ2.aestronglyMeasurable.eNorm hpot_meas
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.coe_ne_top hψ2.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr_conj.symm.pos.ne')
        ENNReal.coe_ne_top hpot_meas.aestronglyMeasurable]
    simpa only [Pi.mul_apply, eNorm_eq_self, ENNReal.coe_toReal] using hmul
  have htonelli :
      ∫⁻ z : E × E, ‖(ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ)‖ₑ ∂(ν.prod ν) ≤
        (C₀ : ℝ≥0∞) * (eLpNorm ψ (bilinearRieszExp E μ) ν) ^ 2 *
          (eLpNorm φ (bilinearRieszExp E μ) ν) ^ 2 := by
    have hk_e : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-μ) := by fun_prop
    have hpm : AEMeasurable
        (fun z : E × E ↦ ‖(ψ z.1) ^ 2‖ₑ * (‖z.1 - z.2‖ₑ ^ (-μ) * ‖(φ z.2) ^ 2‖ₑ)) (ν.prod ν) :=
      hψ2.aestronglyMeasurable.eNorm.comp_fst.mul
        (hk_e.aemeasurable.mul hφ2.aestronglyMeasurable.eNorm.comp_snd)
    calc ∫⁻ z : E × E, ‖(ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ)‖ₑ ∂(ν.prod ν)
        ≤ ∫⁻ z : E × E, ‖(ψ z.1) ^ 2‖ₑ * (‖z.1 - z.2‖ₑ ^ (-μ) * ‖(φ z.2) ^ 2‖ₑ) ∂(ν.prod ν) :=
          lintegral_mono fun z ↦ by
            rw [show (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) =
                (ψ z.1) ^ 2 * (‖z.1 - z.2‖ ^ (-μ) * (φ z.2) ^ 2) by ring, eNorm_mul]
            exact mul_le_mul_right (enorm_rpow_neg_mul_le μ z.1 z.2 ((φ z.2) ^ 2)) _
      _ = ∫⁻ x, ∫⁻ y, ‖(ψ x) ^ 2‖ₑ * (‖x - y‖ₑ ^ (-μ) * ‖(φ y) ^ 2‖ₑ) ∂ν ∂ν :=
          lintegral_prod _ hpm
      _ = ∫⁻ x, ‖(ψ x) ^ 2‖ₑ * TauCeti.rieszPotential ν α (fun y ↦ (φ y) ^ 2) x ∂ν :=
          lintegral_congr fun x ↦ by
            rw [lintegral_const_mul' _ _ eNorm_ne_top, TauCeti.rieszPotential_def,
              show α - (finrank ℝ E : ℝ) = -μ by dsimp only [α, N]; ring]
      _ ≤ eLpNorm (fun x ↦ (ψ x) ^ 2) r ν *
            eLpNorm (TauCeti.rieszPotential ν α fun y ↦ (φ y) ^ 2) r' ν := hholder
      _ ≤ eLpNorm (fun x ↦ (ψ x) ^ 2) r ν * ((C₀ : ℝ≥0∞) * eLpNorm (fun y ↦ (φ y) ^ 2) r ν) := by
          gcongr; exact hC₀ _
      _ = (C₀ : ℝ≥0∞) * (eLpNorm ψ (bilinearRieszExp E μ) ν) ^ 2 *
            (eLpNorm φ (bilinearRieszExp E μ) ν) ^ 2 := by rw [hψ2_eLp, hφ2_eLp]; ring
  have hfin : (C₀ : ℝ≥0∞) * (eLpNorm ψ (bilinearRieszExp E μ) ν) ^ 2 *
      (eLpNorm φ (bilinearRieszExp E μ) ν) ^ 2 < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top hψ.eLpNorm_lt_top))
      (ENNReal.pow_lt_top hφ.eLpNorm_lt_top)
  have hmeas : AEStronglyMeasurable
      (fun z : E × E ↦ (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) :=
    (hψ2.aestronglyMeasurable.comp_fst.mul hφ2.aestronglyMeasurable.comp_snd).mul
      (measurable_rieszProductWeight μ).aestronglyMeasurable
  refine ⟨⟨hmeas, by rw [hasFiniteIntegral_iff_eNorm]; exact htonelli.trans_lt hfin⟩, ?_⟩
  rw [Real.sq_sqrt (by positivity), integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun z ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (norm_nonneg _) _)) hmeas]
  have hle_real :
      (∫⁻ z : E × E, ENNReal.ofReal ((ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ))
          ∂(ν.prod ν)).toReal ≤
        (C₀ : ℝ) * (eLpNorm ψ (bilinearRieszExp E μ) ν).toReal ^ 2 *
          (eLpNorm φ (bilinearRieszExp E μ) ν).toReal ^ 2 := by
    have heq : ∫⁻ z : E × E, ENNReal.ofReal ((ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ))
        ∂(ν.prod ν) =
        ∫⁻ z : E × E, ‖(ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ)‖ₑ ∂(ν.prod ν) :=
      lintegral_congr fun z ↦ (Real.eNorm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _))).symm
    rw [heq]
    calc _ ≤ ((C₀ : ℝ≥0∞) * (eLpNorm ψ (bilinearRieszExp E μ) ν) ^ 2 *
              (eLpNorm φ (bilinearRieszExp E μ) ν) ^ 2).toReal :=
            ENNReal.toReal_mono hfin.ne htonelli
      _ = _ := by simp [ENNReal.toReal_mul, ENNReal.toReal_pow]
  nlinarith [mul_nonneg (sq_nonneg (eLpNorm ψ (bilinearRieszExp E μ) ν).toReal)
    (sq_nonneg (eLpNorm φ (bilinearRieszExp E μ) ν).toReal)]

section RankOneHaar

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Uniform rank-one HLS integrability and norm bound** for `0 ≤ μ < finrank ℝ E`: there exists
`C > 0` such that for all `ψ, φ ∈ L^{4N/(2N-μ)}(ν)`, `(x, y) ↦ (ψ x) ^ 2 * (φ y) ^ 2 *
‖x - y‖ ^ (-μ)` is `(ν.prod ν)`-integrable with integral at most `C ^ 2 * ‖ψ‖_p ^ 2 * ‖φ‖_p ^ 2`.
-/
theorem exists_rieszProd_rankOne_const (ν : Measure E) [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ φ : E → ℝ,
      MemLp ψ (bilinearRieszExp E μ) ν → MemLp φ (bilinearRieszExp E μ) ν →
      Integrable (fun z : E × E ↦ (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) ∧
      ∫ z : E × E, (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) ≤
        C ^ 2 * (eLpNorm ψ (bilinearRieszExp E μ) ν).toReal ^ 2 *
          (eLpNorm φ (bilinearRieszExp E μ) ν).toReal ^ 2 := by
  have hN : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast hμ₀.trans_lt hμN)
  rcases hμ₀.eq_or_lt with rfl | hμpos
  · refine ⟨1, one_pos, fun ψ φ hψ hφ ↦ ?_⟩
    rw [bilinearRieszExp_zero] at hψ hφ ⊢
    have hψ2 : Integrable (fun x ↦ (ψ x) ^ 2) ν :=
      (hψ.integrable_mul hψ).congr (.of_forall fun x ↦ by simp [sq])
    have hφ2 : Integrable (fun y ↦ (φ y) ^ 2) ν :=
      (hφ.integrable_mul hφ).congr (.of_forall fun y ↦ by simp [sq])
    refine ⟨by simpa using hψ2.mul_prod hφ2, ?_⟩
    simp only [neg_zero, Real.rpow_zero, mul_one, one_pow, one_mul]
    rw [integral_prod_mul (fun x ↦ (ψ x) ^ 2) (fun y ↦ (φ y) ^ 2),
      integral_sq_eq_eLpNorm_two_sq hψ, integral_sq_eq_eLpNorm_two_sq hφ]
  · exact exists_rieszProd_rankOne_const_pos ν hμpos hμN

/-- For `0 ≤ μ < finrank ℝ E` and `ψ, φ ∈ L^{4N/(2N-μ)}(ν)`, the rank-one tensor product
`(x, y) ↦ ψ x * φ y` belongs to `L²(rieszProdMeasure ν μ)`. -/
theorem memLp_prod_mul_rieszProdMeasure {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    MemLp (fun z : E × E ↦ ψ z.1 * φ z.2) 2 (rieszProdMeasure ν μ) := by
  obtain ⟨_, _, hC⟩ := exists_rieszProd_rankOne_const ν hμ₀ hμN
  rw [memLp_two_iff_integrable_sq (f := fun z : E × E ↦ ψ z.1 * φ z.2)
    ((hψ.aestronglyMeasurable.comp_fst.mul hφ.aestronglyMeasurable.comp_snd).mono_ac
      (rieszProdMeasure_absolutelyContinuous ν μ)), integrable_rieszProdMeasure_iff]
  exact ((hC ψ φ hψ hφ).1).congr (.of_forall fun z ↦ by ring)

/-- The rank-one tensor product `(x, y) ↦ ψ x * φ y` as an element of `RieszProductL2 ν μ`. -/
def rankOneRieszKernel {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    RieszProductL2 ν μ :=
  (memLp_prod_mul_rieszProdMeasure hμ₀ hμN hψ hφ).toLp _

/-- Pointwise a.e. representation of `rankOneRieszKernel`. -/
theorem coeFn_rankOneRieszKernel {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    (rankOneRieszKernel hμ₀ hμN hψ hφ : E × E → ℝ) =ᵐ[rieszProdMeasure ν μ]
      fun z ↦ ψ z.1 * φ z.2 :=
  MemLp.coeFn_toLp _

/-- Squared `RieszProductL2` norm of `rankOneRieszKernel`:
`‖ψ ⊗ φ‖_{L²_μ} ^ 2 = ∫ z, (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν)`. -/
theorem norm_sq_rankOneRieszKernel {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    ‖rankOneRieszKernel hμ₀ hμN hψ hφ‖ ^ 2 =
      ∫ z : E × E, (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) := by
  have hN : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast hμ₀.trans_lt hμN)
  rw [norm_sq_rieszProductL2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(prod_absolutelyContinuous_rieszProdMeasure ν μ).ae_eq
    (coeFn_rankOneRieszKernel hμ₀ hμN hψ hφ)] with z hz
  rw [hz, mul_pow]

/-- Diagonal rank-one kernels `ψ ⊗ ψ` are symmetric in `RieszProductL2 ν μ`. -/
theorem isSymmRieszKernel_rankOneRieszKernel_self {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) {ψ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) :
    IsSymmRieszKernel (rankOneRieszKernel hμ₀ hμN hψ hψ) := by
  have hmp := measurePreserving_swap_rieszProdMeasure ν μ
  have hcoe := coeFn_rankOneRieszKernel hμ₀ hμN hψ hψ
  rw [isSymmRieszKernel_def]
  filter_upwards [hcoe, hmp.quasiMeasurePreserving.ae_eq_comp hcoe] with z h1 h2
  rw [h1]
  simpa only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, mul_comm] using h2.symm

end RankOneHaar

end ExponentAndRankOne

section WeightedRankOne

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private lemma weightedRankOne_sq_mul_rpow_neg {μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (a b : ℝ) :
    (a * b * r ^ μ) ^ 2 * r ^ (-μ) = a ^ 2 * b ^ 2 * r ^ μ := by
  rcases hr.eq_or_lt with rfl | hrpos
  · rcases hμ.eq_or_lt with rfl | hμpos
    · simp [mul_pow]
    · simp [Real.zero_rpow hμpos.ne', Real.zero_rpow (neg_ne_zero.mpr hμpos.ne')]
  · calc (a * b * r ^ μ) ^ 2 * r ^ (-μ)
        = a ^ 2 * b ^ 2 * (r ^ (μ * 2) * r ^ (-μ)) := by
          rw [mul_pow, mul_pow, mul_assoc, ← Real.rpow_natCast (r ^ μ) 2, ← Real.rpow_mul hr,
            Nat.cast_ofNat]
      _ = a ^ 2 * b ^ 2 * r ^ (μ * 2 + -μ) := by rw [← Real.rpow_add hrpos]
      _ = a ^ 2 * b ^ 2 * r ^ μ := by ring_nf

/-- For `μ ≥ 0` and `f, g ∈ L²(ν)` with bounded supports, the weight-compensated rank-one kernel
`(x, y) ↦ f x * g y * ‖x - y‖ ^ μ` belongs to `L²(rieszProdMeasure ν μ)`. -/
theorem memLp_weightedRankOne_rieszProdMeasure {ν : Measure E} {μ : ℝ} (hμ : 0 ≤ μ)
    {f g : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hfb : Bornology.IsBounded (Function.support f))
    (hgb : Bornology.IsBounded (Function.support g)) :
    MemLp (fun z : E × E ↦ f z.1 * g z.2 * ‖z.1 - z.2‖ ^ μ) 2 (rieszProdMeasure ν μ) := by
  have hk_meas : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ μ := by fun_prop
  have hmeas_prod : AEStronglyMeasurable
      (fun z : E × E ↦ f z.1 * g z.2 * ‖z.1 - z.2‖ ^ μ) (ν.prod ν) :=
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd).mul
      hk_meas.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq (f := fun z : E × E ↦ f z.1 * g z.2 * ‖z.1 - z.2‖ ^ μ)
    (hmeas_prod.mono_ac (rieszProdMeasure_absolutelyContinuous ν μ)),
    integrable_rieszProdMeasure_iff]
  obtain ⟨R₁, hR₁⟩ := hfb.subset_closedBall (0 : E)
  obtain ⟨R₂, hR₂⟩ := hgb.subset_closedBall (0 : E)
  set R : ℝ := max (max R₁ 0) (max R₂ 0)
  have hf2 : Integrable (fun x ↦ (f x) ^ 2) ν :=
    (hf.integrable_mul hf).congr (.of_forall fun x ↦ by simp [sq])
  have hg2 : Integrable (fun y ↦ (g y) ^ 2) ν :=
    (hg.integrable_mul hg).congr (.of_forall fun y ↦ by simp [sq])
  refine ((hf2.mul_prod hg2).const_mul ((2 * R) ^ μ)).mono'
    ((hmeas_prod.pow 2).mul (measurable_rieszProductWeight μ).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [weightedRankOne_sq_mul_rpow_neg hμ (norm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (norm_nonneg _) _))]
  by_cases hfz : f z.1 = 0
  · simp [hfz]
  by_cases hgz : g z.2 = 0
  · simp [hgz]
  have hdist : ‖z.1 - z.2‖ ≤ 2 * R := by
    have hz1 : ‖z.1‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₁ hfz)).trans
      ((le_max_left R₁ 0).trans (le_max_left _ _))
    have hz2 : ‖z.2‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₂ hgz)).trans
      ((le_max_left R₂ 0).trans (le_max_right _ _))
    linarith [norm_sub_le z.1 z.2]
  rw [mul_comm ((2 * R) ^ μ)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hμ)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The weight-compensated rank-one kernel `(x, y) ↦ f x * g y * ‖x - y‖ ^ μ` in
`RieszProductL2 ν μ`. -/
def weightedRankOneRieszKernel {ν : Measure E} {μ : ℝ} (hμ : 0 ≤ μ)
    {f g : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hfb : Bornology.IsBounded (Function.support f))
    (hgb : Bornology.IsBounded (Function.support g)) :
    RieszProductL2 ν μ :=
  (memLp_weightedRankOne_rieszProdMeasure hμ hf hg hfb hgb).toLp _

/-- Pointwise a.e. representation of `weightedRankOneRieszKernel`. -/
theorem coeFn_weightedRankOneRieszKernel {ν : Measure E} {μ : ℝ} (hμ : 0 ≤ μ)
    {f g : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hfb : Bornology.IsBounded (Function.support f))
    (hgb : Bornology.IsBounded (Function.support g)) :
    (weightedRankOneRieszKernel hμ hf hg hfb hgb : E × E → ℝ) =ᵐ[rieszProdMeasure ν μ]
      fun z ↦ f z.1 * g z.2 * ‖z.1 - z.2‖ ^ μ :=
  MemLp.coeFn_toLp _

/-- Explicit squared `RieszProductL2` norm formula for the weight-compensated rank-one kernel:
`‖f ⊗_μ g‖_{L²_μ} ^ 2 = ∫ z, (f z.1) ^ 2 * (g z.2) ^ 2 * ‖z.1 - z.2‖ ^ μ ∂(ν.prod ν)`. -/
theorem norm_sq_weightedRankOneRieszKernel {ν : Measure E} {μ : ℝ} (hμ : 0 ≤ μ)
    {f g : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hfb : Bornology.IsBounded (Function.support f))
    (hgb : Bornology.IsBounded (Function.support g)) :
    ‖weightedRankOneRieszKernel hμ hf hg hfb hgb‖ ^ 2 =
      ∫ z : E × E, (f z.1) ^ 2 * (g z.2) ^ 2 * ‖z.1 - z.2‖ ^ μ ∂(ν.prod ν) := by
  rw [norm_sq_rieszProductL2_eq_integral]
  have hae : ∀ᵐ z ∂(ν.prod ν).withDensity (fun z ↦ ENNReal.ofReal (rieszProductWeight μ z)),
      (weightedRankOneRieszKernel hμ hf hg hfb hgb : E × E → ℝ) z =
        f z.1 * g z.2 * ‖z.1 - z.2‖ ^ μ :=
    coeFn_weightedRankOneRieszKernel hμ hf hg hfb hgb
  rw [ae_withDensity_iff (measurable_rieszProductWeight μ).ennreal_ofReal] at hae
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  by_cases hw : rieszProductWeight μ z = 0
  · have hzero : ‖z.1 - z.2‖ ^ (-μ) = 0 := hw
    have hnorm0 : ‖z.1 - z.2‖ = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos ((norm_nonneg _).lt_of_ne' hne) (-μ)).ne' hzero
    have hμpos : 0 < μ := hμ.lt_of_ne' fun h ↦ by simp [h] at hzero
    rw [hzero, mul_zero, hnorm0, Real.zero_rpow hμpos.ne', mul_zero]
  · have hne : ENNReal.ofReal (rieszProductWeight μ z) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact lt_of_le_of_ne (rieszProductWeight_nonneg μ z) fun h ↦ hw h.symm
    rw [hz hne, weightedRankOne_sq_mul_rpow_neg hμ (norm_nonneg _)]

end WeightedRankOne

/-! ### 3. Bilinear Riesz exchange pairing, Fubini, and Cauchy–Schwarz + HLS estimate -/

section ExchangeAndPairing

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The Riesz exchange integral operator `S[ρ] φ (x) = ∫ y, ρ (x, y) * φ y * ‖x - y‖ ^ (-μ) ∂ν`. -/
def rieszExchangeOp (ν : Measure E) (μ : ℝ) (ρ : E × E → ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, ρ (x, y) * φ y * ‖x - y‖ ^ (-μ) ∂ν

/-- Unfolded formula for `rieszExchangeOp`. -/
theorem rieszExchangeOp_def (ν : Measure E) (μ : ℝ) (ρ : E × E → ℝ) (φ : E → ℝ) (x : E) :
    rieszExchangeOp ν μ ρ φ x = ∫ y : E, ρ (x, y) * φ y * ‖x - y‖ ^ (-μ) ∂ν :=
  rfl

/-- The Riesz exchange operator vanishes for the zero kernel. -/
@[simp, grind =]
theorem rieszExchangeOp_zero_kernel (ν : Measure E) (μ : ℝ) (φ : E → ℝ) (x : E) :
    rieszExchangeOp ν μ 0 φ x = 0 := by simp [rieszExchangeOp_def]

/-- The Riesz exchange operator vanishes on the zero function. -/
@[simp, grind =]
theorem rieszExchangeOp_zero_fun (ν : Measure E) (μ : ℝ) (ρ : E × E → ℝ) (x : E) :
    rieszExchangeOp ν μ ρ 0 x = 0 := by simp [rieszExchangeOp_def]

/-- Scaling the kernel scales `rieszExchangeOp` by the same scalar. -/
@[simp, grind =]
theorem rieszExchangeOp_smul_kernel (ν : Measure E) (μ : ℝ) (c : ℝ) (ρ : E × E → ℝ) (φ : E → ℝ)
    (x : E) : rieszExchangeOp ν μ (c • ρ) φ x = c * rieszExchangeOp ν μ ρ φ x := by
  simp only [rieszExchangeOp_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Scaling the input function scales `rieszExchangeOp` by the same scalar. -/
@[simp, grind =]
theorem rieszExchangeOp_smul_fun (ν : Measure E) (μ : ℝ) (c : ℝ) (ρ : E × E → ℝ) (φ : E → ℝ)
    (x : E) : rieszExchangeOp ν μ ρ (c • φ) x = c * rieszExchangeOp ν μ ρ φ x := by
  simp only [rieszExchangeOp_def, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

/-- The bilinear Riesz exchange pairing
`∬ ρ(x, y) ψ(x) φ(y) ‖x - y‖ ^ (-μ) d(ν × ν)(x, y)`. -/
def bilinearRieszPairing (ν : Measure E) (μ : ℝ) (ρ : E × E → ℝ) (ψ φ : E → ℝ) : ℝ :=
  ∫ z : E × E, ρ z * ψ z.1 * φ z.2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν)

/-- Unfolded formula for `bilinearRieszPairing`. -/
theorem bilinearRieszPairing_def (ν : Measure E) (μ : ℝ) (ρ : E × E → ℝ) (ψ φ : E → ℝ) :
    bilinearRieszPairing ν μ ρ ψ φ =
      ∫ z : E × E, ρ z * ψ z.1 * φ z.2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) :=
  rfl

/-- The bilinear Riesz pairing vanishes for the zero kernel. -/
@[simp, grind =]
theorem bilinearRieszPairing_zero_kernel (ν : Measure E) (μ : ℝ) (ψ φ : E → ℝ) :
    bilinearRieszPairing ν μ 0 ψ φ = 0 := by simp [bilinearRieszPairing_def]

/-- The bilinear Riesz pairing vanishes when the left argument is zero. -/
@[simp, grind =]
theorem bilinearRieszPairing_zero_left (ν : Measure E) (μ : ℝ) (ρ : E × E → ℝ) (φ : E → ℝ) :
    bilinearRieszPairing ν μ ρ 0 φ = 0 := by simp [bilinearRieszPairing_def]

/-- The bilinear Riesz pairing vanishes when the right argument is zero. -/
@[simp, grind =]
theorem bilinearRieszPairing_zero_right (ν : Measure E) (μ : ℝ) (ρ : E × E → ℝ) (ψ : E → ℝ) :
    bilinearRieszPairing ν μ ρ ψ 0 = 0 := by simp [bilinearRieszPairing_def]

/-- Scaling the kernel scales `bilinearRieszPairing` by the same scalar. -/
@[simp, grind =]
theorem bilinearRieszPairing_smul_kernel (ν : Measure E) (μ : ℝ) (c : ℝ) (ρ : E × E → ℝ)
    (ψ φ : E → ℝ) : bilinearRieszPairing ν μ (c • ρ) ψ φ = c * bilinearRieszPairing ν μ ρ ψ φ := by
  simp only [bilinearRieszPairing_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Scaling the left argument scales `bilinearRieszPairing` by the same scalar. -/
@[simp, grind =]
theorem bilinearRieszPairing_smul_left (ν : Measure E) (μ : ℝ) (c : ℝ) (ρ : E × E → ℝ)
    (ψ φ : E → ℝ) : bilinearRieszPairing ν μ ρ (c • ψ) φ = c * bilinearRieszPairing ν μ ρ ψ φ := by
  simp only [bilinearRieszPairing_def, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- Scaling the right argument scales `bilinearRieszPairing` by the same scalar. -/
@[simp, grind =]
theorem bilinearRieszPairing_smul_right (ν : Measure E) (μ : ℝ) (c : ℝ) (ρ : E × E → ℝ)
    (ψ φ : E → ℝ) : bilinearRieszPairing ν μ ρ ψ (c • φ) = c * bilinearRieszPairing ν μ ρ ψ φ := by
  simp only [bilinearRieszPairing_def, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- If `ρ`, `ψ`, and `φ` are almost everywhere nonnegative, then `0 ≤ bilinearRieszPairing`. -/
theorem bilinearRieszPairing_nonneg {ν : Measure E} {μ : ℝ}
    {ρ : E × E → ℝ} {ψ φ : E → ℝ}
    (hρ : ∀ᵐ z ∂(ν.prod ν), 0 ≤ ρ z) (hψ : ∀ᵐ x ∂ν, 0 ≤ ψ x) (hφ : ∀ᵐ y ∂ν, 0 ≤ φ y) :
    0 ≤ bilinearRieszPairing ν μ ρ ψ φ := by
  rw [bilinearRieszPairing_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hρ, Measure.quasiMeasurePreserving_fst.ae hψ,
    Measure.quasiMeasurePreserving_snd.ae hφ] with z hρz hψz hφz
  exact mul_nonneg (mul_nonneg (mul_nonneg hρz hψz) hφz) (Real.rpow_nonneg (norm_nonneg _) _)

/-- `bilinearRieszPairing` respects `(rieszProdMeasure ν μ)`-a.e. equality in the kernel and
`ν`-a.e. equality in both function arguments. -/
theorem bilinearRieszPairing_congr_ae [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure E} {μ : ℝ} {ρ₁ ρ₂ : E × E → ℝ} {ψ₁ ψ₂ φ₁ φ₂ : E → ℝ}
    (hρ : ρ₁ =ᵐ[rieszProdMeasure ν μ] ρ₂) (hψ : ψ₁ =ᵐ[ν] ψ₂) (hφ : φ₁ =ᵐ[ν] φ₂) :
    bilinearRieszPairing ν μ ρ₁ ψ₁ φ₁ = bilinearRieszPairing ν μ ρ₂ ψ₂ φ₂ := by
  have hρ' : ∀ᵐ z ∂(ν.prod ν).withDensity (fun z ↦ ENNReal.ofReal (rieszProductWeight μ z)),
      ρ₁ z = ρ₂ z := hρ
  rw [ae_withDensity_iff (measurable_rieszProductWeight μ).ennreal_ofReal] at hρ'
  rw [bilinearRieszPairing_def, bilinearRieszPairing_def]
  refine integral_congr_ae ?_
  filter_upwards [hρ', Measure.quasiMeasurePreserving_fst.ae hψ,
    Measure.quasiMeasurePreserving_snd.ae hφ] with z hρz hψz hφz
  by_cases hw : rieszProductWeight μ z = 0
  · have hzero : ‖z.1 - z.2‖ ^ (-μ) = 0 := hw
    simp [hzero]
  · have hne : ENNReal.ofReal (rieszProductWeight μ z) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact lt_of_le_of_ne (rieszProductWeight_nonneg μ z) fun h ↦ hw h.symm
    rw [hρz hne, hψz, hφz]

/-- Evaluation of `bilinearRieszPairing` on a weight-compensated rank-one kernel factors as
`(∫ f * ψ) * (∫ g * φ)`. -/
theorem bilinearRieszPairing_weightedRankOne [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ} (hμ : 0 ≤ μ)
    {f g ψ φ : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hfb : Bornology.IsBounded (Function.support f))
    (hgb : Bornology.IsBounded (Function.support g)) :
    bilinearRieszPairing ν μ (weightedRankOneRieszKernel hμ hf hg hfb hgb) ψ φ =
      (∫ x : E, f x * ψ x ∂ν) * (∫ y : E, g y * φ y ∂ν) := by
  rw [bilinearRieszPairing_def, ← integral_prod_mul (fun x ↦ f x * ψ x) (fun y ↦ g y * φ y)]
  refine integral_congr_ae ?_
  filter_upwards [(prod_absolutelyContinuous_rieszProdMeasure ν μ).ae_eq
    (coeFn_weightedRankOneRieszKernel hμ hf hg hfb hgb), ae_fst_ne_snd_prod ν] with z hz hne
  have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [hz]
  calc f z.1 * g z.2 * ‖z.1 - z.2‖ ^ μ * ψ z.1 * φ z.2 * ‖z.1 - z.2‖ ^ (-μ)
      = (f z.1 * ψ z.1) * (g z.2 * φ z.2) * (‖z.1 - z.2‖ ^ μ * ‖z.1 - z.2‖ ^ (-μ)) := by ring
    _ = (f z.1 * ψ z.1) * (g z.2 * φ z.2) * ‖z.1 - z.2‖ ^ (μ + -μ) := by rw [← Real.rpow_add hpos]
    _ = (f z.1 * ψ z.1) * (g z.2 * φ z.2) := by simp

section PairingEstimates

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]

/-- For `0 ≤ μ < finrank ℝ E`, `ρ ∈ RieszProductL2 ν μ`, and `ψ, φ ∈ L^{4N/(2N-μ)}(ν)`, the
joint exchange integrand `z ↦ ρ z * ψ z.1 * φ z.2 * ‖z.1 - z.2‖ ^ (-μ)` is `(ν.prod ν)`-integrable.
-/
theorem integrable_bilinearRieszIntegrand {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E)
    (ρ : RieszProductL2 ν μ) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    Integrable (fun z : E × E ↦ ρ z * ψ z.1 * φ z.2 * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) := by
  have hprod : Integrable (fun z : E × E ↦ ρ z * (ψ z.1 * φ z.2)) (rieszProdMeasure ν μ) :=
    (Lp.memLp ρ).integrable_mul (memLp_prod_mul_rieszProdMeasure hμ₀ hμN hψ hφ)
  rw [integrable_rieszProdMeasure_iff] at hprod
  exact hprod.congr (.of_forall fun z ↦ by ring)

/-- **Hilbert inner product identification**: the bilinear Riesz exchange pairing equals the
`RieszProductL2` inner product of `ρ` with the rank-one kernel `ψ ⊗ φ`. -/
theorem inner_rankOneRieszKernel_eq_bilinearRieszPairing {μ : ℝ} (hμ₀ : 0 ≤ μ)
    (hμN : μ < finrank ℝ E) (ρ : RieszProductL2 ν μ) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    ⟪ρ, rankOneRieszKernel hμ₀ hμN hψ hφ⟫ = bilinearRieszPairing ν μ ρ ψ φ := by
  have hN : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast hμ₀.trans_lt hμN)
  rw [inner_rieszProductL2_eq_integral, bilinearRieszPairing_def]
  refine integral_congr_ae ?_
  filter_upwards [(prod_absolutelyContinuous_rieszProdMeasure ν μ).ae_eq
    (coeFn_rankOneRieszKernel hμ₀ hμN hψ hφ)] with z hz
  rw [hz]; ring

/-- Exact Cauchy–Schwarz bound for the bilinear Riesz exchange pairing in terms of `‖ρ‖` and the
rank-one `L²_μ` energy of `(ψ, φ)`. -/
theorem abs_bilinearRieszPairing_le_norm_mul_rankOne {μ : ℝ} (hμ₀ : 0 ≤ μ)
    (hμN : μ < finrank ℝ E) (ρ : RieszProductL2 ν μ) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    |bilinearRieszPairing ν μ ρ ψ φ| ≤
      ‖ρ‖ * √(∫ z : E × E, (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν)) := by
  rw [← inner_rankOneRieszKernel_eq_bilinearRieszPairing hμ₀ hμN ρ hψ hφ,
    ← norm_sq_rankOneRieszKernel hμ₀ hμN hψ hφ, Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm ρ (rankOneRieszKernel hμ₀ hμN hψ hφ)

/-- **Cauchy–Schwarz + Hardy–Littlewood–Sobolev estimate** for the bilinear Riesz exchange pairing
with `0 ≤ μ < finrank ℝ E`: there exists `C > 0` depending only on `ν` and `μ` such that for all
`ρ ∈ RieszProductL2 ν μ` and `ψ, φ ∈ L^{4N/(2N-μ)}(ν)`, the joint integrand is integrable and
`|bilinearRieszPairing ν μ ρ ψ φ| ≤ C * ‖ρ‖ * ‖ψ‖_p * ‖φ‖_p`. -/
theorem exists_bilinearRieszPairing_const (ν : Measure E) [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : RieszProductL2 ν μ) (ψ φ : E → ℝ),
      MemLp ψ (bilinearRieszExp E μ) ν → MemLp φ (bilinearRieszExp E μ) ν →
      Integrable (fun z : E × E ↦ ρ z * ψ z.1 * φ z.2 * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) ∧
      |bilinearRieszPairing ν μ ρ ψ φ| ≤
        C * ‖ρ‖ * (eLpNorm ψ (bilinearRieszExp E μ) ν).toReal *
          (eLpNorm φ (bilinearRieszExp E μ) ν).toReal := by
  obtain ⟨C, hCpos, hC⟩ := exists_rieszProd_rankOne_const ν hμ₀ hμN
  refine ⟨C, hCpos, fun ρ ψ φ hψ hφ ↦ ⟨integrable_bilinearRieszIntegrand hμ₀ hμN ρ hψ hφ, ?_⟩⟩
  have hle : ∫ z : E × E, (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) ≤
      (C * (eLpNorm ψ (bilinearRieszExp E μ) ν).toReal *
        (eLpNorm φ (bilinearRieszExp E μ) ν).toReal) ^ 2 := by
    convert (hC ψ φ hψ hφ).2 using 1; ring
  have hsqrt := (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (mul_nonneg (mul_nonneg hCpos.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
  calc |bilinearRieszPairing ν μ ρ ψ φ|
      ≤ ‖ρ‖ * √(∫ z : E × E, (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν)) :=
        abs_bilinearRieszPairing_le_norm_mul_rankOne hμ₀ hμN ρ hψ hφ
    _ ≤ ‖ρ‖ * (C * (eLpNorm ψ (bilinearRieszExp E μ) ν).toReal *
          (eLpNorm φ (bilinearRieszExp E μ) ν).toReal) :=
        mul_le_mul_of_nonneg_left hsqrt (norm_nonneg _)
    _ = C * ‖ρ‖ * (eLpNorm ψ (bilinearRieszExp E μ) ν).toReal *
          (eLpNorm φ (bilinearRieszExp E μ) ν).toReal := by ring

/-- Sharp unit-constant Cauchy–Schwarz bound at `μ = 0`:
`|bilinearRieszPairing ν 0 ρ ψ φ| ≤ ‖ρ‖ * ‖ψ‖_{L²} * ‖φ‖_{L²}`. -/
theorem abs_bilinearRieszPairing_zero_le [Nontrivial E] (ρ : RieszProductL2 ν 0) {ψ φ : E → ℝ}
    (hψ : MemLp ψ 2 ν) (hφ : MemLp φ 2 ν) :
    |bilinearRieszPairing ν 0 ρ ψ φ| ≤
      ‖ρ‖ * (eLpNorm ψ 2 ν).toReal * (eLpNorm φ 2 ν).toReal := by
  have hμN : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have hψ' : MemLp ψ (bilinearRieszExp E 0) ν := by rwa [bilinearRieszExp_zero]
  have hφ' : MemLp φ (bilinearRieszExp E 0) ν := by rwa [bilinearRieszExp_zero]
  have hle := abs_bilinearRieszPairing_le_norm_mul_rankOne le_rfl hμN ρ hψ' hφ'
  have hint : ∫ z : E × E, (ψ z.1) ^ 2 * (φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-(0 : ℝ)) ∂(ν.prod ν) =
      ((eLpNorm ψ 2 ν).toReal * (eLpNorm φ 2 ν).toReal) ^ 2 := by
    simp only [neg_zero, Real.rpow_zero, mul_one]
    rw [integral_prod_mul (fun x ↦ (ψ x) ^ 2) (fun y ↦ (φ y) ^ 2),
      integral_sq_eq_eLpNorm_two_sq hψ, integral_sq_eq_eLpNorm_two_sq hφ, mul_pow]
  rw [hint, Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), ← mul_assoc]
    at hle
  exact hle

/-- Additivity of `bilinearRieszPairing` in the kernel `ρ ∈ RieszProductL2 ν μ`. -/
theorem bilinearRieszPairing_add_kernel {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E)
    (ρ₁ ρ₂ : RieszProductL2 ν μ) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    bilinearRieszPairing ν μ (ρ₁ + ρ₂ : RieszProductL2 ν μ) ψ φ =
      bilinearRieszPairing ν μ ρ₁ ψ φ + bilinearRieszPairing ν μ ρ₂ ψ φ := by
  rw [← inner_rankOneRieszKernel_eq_bilinearRieszPairing hμ₀ hμN (ρ₁ + ρ₂) hψ hφ,
    ← inner_rankOneRieszKernel_eq_bilinearRieszPairing hμ₀ hμN ρ₁ hψ hφ,
    ← inner_rankOneRieszKernel_eq_bilinearRieszPairing hμ₀ hμN ρ₂ hψ hφ, inner_add_left]

/-- Additivity of `bilinearRieszPairing` in the left function argument `ψ`. -/
theorem bilinearRieszPairing_add_left {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E)
    (ρ : RieszProductL2 ν μ) {ψ₁ ψ₂ φ : E → ℝ}
    (hψ₁ : MemLp ψ₁ (bilinearRieszExp E μ) ν) (hψ₂ : MemLp ψ₂ (bilinearRieszExp E μ) ν)
    (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    bilinearRieszPairing ν μ ρ (ψ₁ + ψ₂) φ =
      bilinearRieszPairing ν μ ρ ψ₁ φ + bilinearRieszPairing ν μ ρ ψ₂ φ := by
  simp only [bilinearRieszPairing_def, Pi.add_apply]
  rw [← integral_add (integrable_bilinearRieszIntegrand hμ₀ hμN ρ hψ₁ hφ)
    (integrable_bilinearRieszIntegrand hμ₀ hμN ρ hψ₂ hφ)]
  exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- Additivity of `bilinearRieszPairing` in the right function argument `φ`. -/
theorem bilinearRieszPairing_add_right {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E)
    (ρ : RieszProductL2 ν μ) {ψ φ₁ φ₂ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν)
    (hφ₁ : MemLp φ₁ (bilinearRieszExp E μ) ν) (hφ₂ : MemLp φ₂ (bilinearRieszExp E μ) ν) :
    bilinearRieszPairing ν μ ρ ψ (φ₁ + φ₂) =
      bilinearRieszPairing ν μ ρ ψ φ₁ + bilinearRieszPairing ν μ ρ ψ φ₂ := by
  simp only [bilinearRieszPairing_def, Pi.add_apply]
  rw [← integral_add (integrable_bilinearRieszIntegrand hμ₀ hμN ρ hψ hφ₁)
    (integrable_bilinearRieszIntegrand hμ₀ hμN ρ hψ hφ₂)]
  exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- Symmetry of `bilinearRieszPairing` in `(ψ, φ)` when `ρ` is a symmetric kernel. -/
theorem bilinearRieszPairing_symm {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E)
    {ρ : RieszProductL2 ν μ} (hρ : IsSymmRieszKernel ρ) {ψ φ : E → ℝ} :
    bilinearRieszPairing ν μ ρ ψ φ = bilinearRieszPairing ν μ ρ φ ψ := by
  have hN : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast hμ₀.trans_lt hμN)
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : E × E ≃ᵐ E × E)
      (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  rw [bilinearRieszPairing_def, bilinearRieszPairing_def, ← hswap.integral_comp']
  refine integral_congr_ae ?_
  filter_upwards [(isSymmRieszKernel_iff_ae_prod ρ).mp hρ] with z hz
  change ρ z.swap * ψ z.swap.1 * φ z.swap.2 * ‖z.swap.1 - z.swap.2‖ ^ (-μ) = _
  simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
  rw [← hz]; ring

/-- For `ν`-almost every `x`, `y ↦ ρ (x, y) * ψ x * φ y * ‖x - y‖ ^ (-μ)` is `ν`-integrable. -/
theorem ae_integrable_rieszExchangeOp {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E)
    (ρ : RieszProductL2 ν μ) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    ∀ᵐ x ∂ν, Integrable (fun y : E ↦ ρ (x, y) * ψ x * φ y * ‖x - y‖ ^ (-μ)) ν :=
  (integrable_bilinearRieszIntegrand hμ₀ hμN ρ hψ hφ).prod_right_ae

/-- `x ↦ ψ x * rieszExchangeOp ν μ ρ φ x` is `ν`-integrable for `ρ ∈ RieszProductL2 ν μ` and
`ψ, φ ∈ L^{4N/(2N-μ)}(ν)`. -/
theorem integrable_mul_rieszExchangeOp {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E)
    (ρ : RieszProductL2 ν μ) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    Integrable (fun x : E ↦ ψ x * rieszExchangeOp ν μ ρ φ x) ν := by
  refine (integrable_bilinearRieszIntegrand hμ₀ hμN ρ hψ hφ).integral_prod_left.congr
    (.of_forall fun x ↦ ?_)
  dsimp only
  rw [rieszExchangeOp_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

/-- Fubini representation of `bilinearRieszPairing` via `rieszExchangeOp`:
`bilinearRieszPairing ν μ ρ ψ φ = ∫ x, ψ x * rieszExchangeOp ν μ ρ φ x ∂ν`. -/
theorem bilinearRieszPairing_eq_integral_mul_rieszExchangeOp {μ : ℝ} (hμ₀ : 0 ≤ μ)
    (hμN : μ < finrank ℝ E) (ρ : RieszProductL2 ν μ) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    bilinearRieszPairing ν μ ρ ψ φ = ∫ x : E, ψ x * rieszExchangeOp ν μ ρ φ x ∂ν := by
  rw [bilinearRieszPairing_def,
    integral_prod _ (integrable_bilinearRieszIntegrand hμ₀ hμN ρ hψ hφ)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [rieszExchangeOp_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

/-- Swapped Fubini representation of `bilinearRieszPairing`:
`bilinearRieszPairing ν μ ρ ψ φ = ∫ y, φ y * (∫ x, ρ (x, y) * ψ x * ‖x - y‖ ^ (-μ) ∂ν) ∂ν`. -/
theorem bilinearRieszPairing_eq_integral_mul_rieszExchangeOp_swap {μ : ℝ} (hμ₀ : 0 ≤ μ)
    (hμN : μ < finrank ℝ E) (ρ : RieszProductL2 ν μ) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    bilinearRieszPairing ν μ ρ ψ φ =
      ∫ y : E, φ y * (∫ x : E, ρ (x, y) * ψ x * ‖x - y‖ ^ (-μ) ∂ν) ∂ν := by
  rw [bilinearRieszPairing_def,
    integral_prod_symm _ (integrable_bilinearRieszIntegrand hμ₀ hμN ρ hψ hφ)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

end PairingEstimates

end ExchangeAndPairing

section ContinuousForm

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]

/-- For fixed `ρ ∈ RieszProductL2 ν μ` (`0 ≤ μ < finrank ℝ E`), the bilinear Riesz exchange pairing
as a continuous bilinear form on `Lp ℝ (bilinearRieszExp E μ) ν`. -/
def bilinearRieszFormCLM {μ : ℝ} [Fact (1 ≤ bilinearRieszExp E μ)] (hμ₀ : 0 ≤ μ)
    (hμN : μ < finrank ℝ E) (ρ : RieszProductL2 ν μ) :
    Lp ℝ (bilinearRieszExp E μ) ν →L[ℝ] Lp ℝ (bilinearRieszExp E μ) ν →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun ψ φ : Lp ℝ (bilinearRieszExp E μ) ν ↦ bilinearRieszPairing ν μ ρ ψ φ)
      (fun ψ₁ ψ₂ φ ↦ by
        rw [bilinearRieszPairing_congr_ae .rfl (Lp.coeFn_add ψ₁ ψ₂) .rfl]
        exact bilinearRieszPairing_add_left hμ₀ hμN ρ (Lp.memLp ψ₁) (Lp.memLp ψ₂) (Lp.memLp φ))
      (fun c ψ φ ↦ by
        rw [bilinearRieszPairing_congr_ae .rfl (Lp.coeFn_smul c ψ) .rfl,
          bilinearRieszPairing_smul_left, smul_eq_mul])
      (fun ψ φ₁ φ₂ ↦ by
        rw [bilinearRieszPairing_congr_ae .rfl .rfl (Lp.coeFn_add φ₁ φ₂)]
        exact bilinearRieszPairing_add_right hμ₀ hμN ρ (Lp.memLp ψ) (Lp.memLp φ₁) (Lp.memLp φ₂))
      (fun c ψ φ ↦ by
        rw [bilinearRieszPairing_congr_ae .rfl .rfl (Lp.coeFn_smul c φ),
          bilinearRieszPairing_smul_right, smul_eq_mul]))
    ((exists_bilinearRieszPairing_const ν hμ₀ hμN).choose * ‖ρ‖)
    (fun ψ φ ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs, Lp.norm_def, Lp.norm_def]
      exact ((exists_bilinearRieszPairing_const ν hμ₀ hμN).choose_spec.2 ρ ψ φ
        (Lp.memLp ψ) (Lp.memLp φ)).2)

/-- Evaluation of `bilinearRieszFormCLM` agrees with `bilinearRieszPairing`. -/
@[simp, grind =]
theorem bilinearRieszFormCLM_apply {μ : ℝ} [Fact (1 ≤ bilinearRieszExp E μ)] (hμ₀ : 0 ≤ μ)
    (hμN : μ < finrank ℝ E) (ρ : RieszProductL2 ν μ)
    (ψ φ : Lp ℝ (bilinearRieszExp E μ) ν) :
    bilinearRieszFormCLM E ν hμ₀ hμN ρ ψ φ = bilinearRieszPairing ν μ ρ ψ φ :=
  rfl

/-- Symmetry of `bilinearRieszFormCLM` when `ρ` is a symmetric kernel. -/
theorem bilinearRieszFormCLM_symm {μ : ℝ} [Fact (1 ≤ bilinearRieszExp E μ)] (hμ₀ : 0 ≤ μ)
    (hμN : μ < finrank ℝ E) {ρ : RieszProductL2 ν μ} (hρ : IsSymmRieszKernel ρ)
    (ψ φ : Lp ℝ (bilinearRieszExp E μ) ν) :
    bilinearRieszFormCLM E ν hμ₀ hμN ρ ψ φ = bilinearRieszFormCLM E ν hμ₀ hμN ρ φ ψ :=
  bilinearRieszPairing_symm hμ₀ hμN hρ

/-- Linearity of `bilinearRieszFormCLM` in the kernel `ρ` (additivity). -/
theorem bilinearRieszFormCLM_add_kernel {μ : ℝ} [Fact (1 ≤ bilinearRieszExp E μ)] (hμ₀ : 0 ≤ μ)
    (hμN : μ < finrank ℝ E) (ρ₁ ρ₂ : RieszProductL2 ν μ) :
    bilinearRieszFormCLM E ν hμ₀ hμN (ρ₁ + ρ₂) =
      bilinearRieszFormCLM E ν hμ₀ hμN ρ₁ + bilinearRieszFormCLM E ν hμ₀ hμN ρ₂ := by
  ext ψ φ
  exact bilinearRieszPairing_add_kernel hμ₀ hμN ρ₁ ρ₂ (Lp.memLp ψ) (Lp.memLp φ)

/-- Linearity of `bilinearRieszFormCLM` in the kernel `ρ` (scalar multiplication). -/
theorem bilinearRieszFormCLM_smul_kernel {μ : ℝ} [Fact (1 ≤ bilinearRieszExp E μ)] (hμ₀ : 0 ≤ μ)
    (hμN : μ < finrank ℝ E) (c : ℝ) (ρ : RieszProductL2 ν μ) :
    bilinearRieszFormCLM E ν hμ₀ hμN (c • ρ) = c • bilinearRieszFormCLM E ν hμ₀ hμN ρ := by
  ext ψ φ
  simp only [bilinearRieszFormCLM_apply, smul_apply, smul_eq_mul]
  rw [bilinearRieszPairing_congr_ae (Lp.coeFn_smul c ρ) .rfl .rfl,
    bilinearRieszPairing_smul_kernel]

/-- Operator-norm Lipschitz bound for `ρ ↦ bilinearRieszFormCLM E ν hμ₀ hμN ρ`. -/
theorem exists_norm_bilinearRieszFormCLM_le {μ : ℝ} [Fact (1 ≤ bilinearRieszExp E μ)]
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : RieszProductL2 ν μ,
      ‖bilinearRieszFormCLM E ν hμ₀ hμN ρ‖ ≤ C * ‖ρ‖ := by
  obtain ⟨C, hCpos, hC⟩ := exists_bilinearRieszPairing_const ν hμ₀ hμN
  refine ⟨C, hCpos, fun ρ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCpos.le (norm_nonneg _)) fun ψ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  rw [bilinearRieszFormCLM_apply, Real.norm_eq_abs, Lp.norm_def, Lp.norm_def]
  exact (hC ρ ψ φ (Lp.memLp ψ) (Lp.memLp φ)).2

end ContinuousForm

/-! ### 4. Domain-authentic non-vacuity and separation witnesses on `(ℝ, volume)` -/

section Witnesses

/-- Non-vacuity witness at `μ = 1 / 2` on `(ℝ, volume)`: the unit-ball indicator `ψ = 1_{(-1,1)}`
produces a nonzero symmetric rank-one kernel with strictly positive self-pairing. -/
theorem bilinearRieszPairing_witness_half :
    ∃ (ρ : RieszProductL2 (volume : Measure ℝ) (1 / 2)) (ψ : ℝ → ℝ),
      IsSymmRieszKernel ρ ∧
      MemLp ψ (bilinearRieszExp ℝ (1 / 2)) volume ∧
      0 < ‖ρ‖ ∧
      0 < bilinearRieszPairing volume (1 / 2) ρ ψ ψ := by
  have hμ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hμN : (1 / 2 : ℝ) < finrank ℝ ℝ := by norm_num
  let ψ : ℝ → ℝ := (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hψ : MemLp ψ (bilinearRieszExp ℝ (1 / 2)) volume :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
  let ρ : RieszProductL2 (volume : Measure ℝ) (1 / 2) := rankOneRieszKernel hμ₀ hμN hψ hψ
  have hnorm_sq_pos : 0 < ‖ρ‖ ^ 2 := by
    rw [norm_sq_rankOneRieszKernel hμ₀ hμN hψ hψ]
    set S : Set (ℝ × ℝ) := ball (0 : ℝ) 1 ×ˢ ball (0 : ℝ) 1
    have hS_meas : MeasurableSet S := measurableSet_ball.prod measurableSet_ball
    have hS_pos : 0 < (volume.prod volume) S := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (measure_ball_pos volume 0 one_pos).ne'
        (measure_ball_pos volume 0 one_pos).ne'
    have hS_lt : (volume.prod volume) S < ∞ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
    set c : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have hconst_int : Integrable (S.indicator (fun _ : ℝ × ℝ ↦ c)) (volume.prod volume) :=
      (integrableOn_const hS_lt.ne).integrable_indicator hS_meas
    have hint := ((exists_rieszProd_rankOne_const (volume : Measure ℝ) hμ₀ hμN).choose_spec.2
      ψ ψ hψ hψ).1
    have hpos_int : 0 < ∫ z : ℝ × ℝ, S.indicator (fun _ ↦ c) z ∂(volume.prod volume) := by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
      exact mul_pos (ENNReal.toReal_pos hS_pos.ne' hS_lt.ne) (Real.rpow_pos_of_pos zero_lt_two _)
    refine hpos_int.trans_le (integral_mono_ae hconst_int hint ?_)
    filter_upwards [ae_fst_ne_snd_prod (volume : Measure ℝ)] with z hne
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      simp only [ψ, indicator_of_mem hz.1, indicator_of_mem hz.2, one_pow, one_mul]
      have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hle2 : ‖z.1 - z.2‖ ≤ 2 := by
        rw [← dist_eq_norm]
        have h1 : dist z.1 0 < 1 := mem_ball.mp hz.1
        have h2 : dist z.2 0 < 1 := mem_ball.mp hz.2
        linarith [dist_triangle z.1 0 z.2, dist_comm (0 : ℝ) z.2]
      exact Real.rpow_le_rpow_of_nonpos hpos hle2 (by norm_num)
    · rw [indicator_of_notMem hz]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Real.rpow_nonneg (norm_nonneg _) _)
  have hpair : bilinearRieszPairing volume (1 / 2) ρ ψ ψ = ‖ρ‖ ^ 2 := by
    rw [← inner_rankOneRieszKernel_eq_bilinearRieszPairing hμ₀ hμN ρ hψ hψ,
      real_inner_self_eq_norm_sq]
  exact ⟨ρ, ψ, isSymmRieszKernel_rankOneRieszKernel_self hμ₀ hμN hψ, hψ,
    by nlinarith [norm_nonneg ρ], hpair.symm ▸ hnorm_sq_pos⟩

/-- Explicit evaluation witness for `weightedRankOneRieszKernel` at `μ = 1 / 2` on `(ℝ, volume)`:
taking `f = g = ψ = φ = 1_{(-1, 1)}` gives `bilinearRieszPairing = 4`. -/
theorem bilinearRieszPairing_weightedRankOne_witness_half :
    ∃ (ρ : RieszProductL2 (volume : Measure ℝ) (1 / 2)) (ψ : ℝ → ℝ),
      MemLp ψ (bilinearRieszExp ℝ (1 / 2)) volume ∧
      bilinearRieszPairing volume (1 / 2) ρ ψ ψ = 4 := by
  have hμ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  let ψ : ℝ → ℝ := (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hψ2 : MemLp ψ 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
  have hψp : MemLp ψ (bilinearRieszExp ℝ (1 / 2)) volume :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
  have hsupp : Bornology.IsBounded (Function.support ψ) :=
    isBounded_ball.subset fun x hx ↦ by_contra fun hn ↦ hx (indicator_of_notMem hn _)
  refine ⟨weightedRankOneRieszKernel hμ₀ hψ2 hψ2 hsupp hsupp, ψ, hψp, ?_⟩
  rw [bilinearRieszPairing_weightedRankOne hμ₀ hψ2 hψ2 hsupp hsupp]
  have hint : ∫ x : ℝ, ψ x * ψ x = 2 := by
    have hfun : (fun x : ℝ ↦ ψ x * ψ x) = (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ ball (0 : ℝ) 1 <;> simp [ψ, hx]
    rw [hfun, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_ball]
    norm_num
  rw [hint]; norm_num

/-- Non-vacuity witness at `μ = 0` on `(ℝ, volume)`: for `ψ = 1_{(-1, 1)}` and `ρ = ψ ⊗ ψ`,
`‖ρ‖ ^ 2 = 4` and `bilinearRieszPairing volume 0 ρ ψ ψ = 4`. -/
theorem bilinearRieszPairing_witness_zero :
    ∃ (ρ : RieszProductL2 (volume : Measure ℝ) 0) (ψ : ℝ → ℝ),
      IsSymmRieszKernel ρ ∧
      MemLp ψ (bilinearRieszExp ℝ 0) volume ∧
      ‖ρ‖ ^ 2 = 4 ∧
      bilinearRieszPairing volume 0 ρ ψ ψ = 4 := by
  have hμN : (0 : ℝ) < finrank ℝ ℝ := by norm_num
  let ψ : ℝ → ℝ := (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hψ : MemLp ψ (bilinearRieszExp ℝ 0) volume :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
  let ρ : RieszProductL2 (volume : Measure ℝ) 0 := rankOneRieszKernel le_rfl hμN hψ hψ
  have hnorm_sq : ‖ρ‖ ^ 2 = 4 := by
    rw [norm_sq_rankOneRieszKernel le_rfl hμN hψ hψ]
    simp only [neg_zero, Real.rpow_zero, mul_one]
    rw [integral_prod_mul (fun x ↦ (ψ x) ^ 2) (fun y ↦ (ψ y) ^ 2)]
    have hint : ∫ x : ℝ, (ψ x) ^ 2 = 2 := by
      have hfun : (fun x : ℝ ↦ (ψ x) ^ 2) = (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ ball (0 : ℝ) 1 <;> simp [ψ, hx]
      rw [hfun, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Real.volume_ball]
      norm_num
    rw [hint]; norm_num
  have hpair : bilinearRieszPairing volume 0 ρ ψ ψ = 4 := by
    rw [← inner_rankOneRieszKernel_eq_bilinearRieszPairing le_rfl hμN ρ hψ hψ,
      real_inner_self_eq_norm_sq, hnorm_sq]
  exact ⟨ρ, ψ, isSymmRieszKernel_rankOneRieszKernel_self le_rfl hμN hψ, hψ, hnorm_sq, hpair⟩

private lemma exists_not_isSymmRieszKernel_real {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ1 : μ < 1) :
    ∃ ρ : RieszProductL2 (volume : Measure ℝ) μ, ¬ IsSymmRieszKernel ρ := by
  have hμN : μ < finrank ℝ ℝ := by simpa using hμ1
  let ψ₁ : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  let ψ₂ : ℝ → ℝ := (Ioo (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))
  have hψ₁ : MemLp ψ₁ (bilinearRieszExp ℝ μ) volume :=
    memLp_indicator_const _ measurableSet_Ioo.nullMeasurableSet 1 (Or.inr measure_Ioo_lt_top.ne)
  have hψ₂ : MemLp ψ₂ (bilinearRieszExp ℝ μ) volume :=
    memLp_indicator_const _ measurableSet_Ioo.nullMeasurableSet 1 (Or.inr measure_Ioo_lt_top.ne)
  refine ⟨rankOneRieszKernel hμ₀ hμN hψ₁ hψ₂, fun hsymm ↦ ?_⟩
  have hcoe : (rankOneRieszKernel hμ₀ hμN hψ₁ hψ₂ : ℝ × ℝ → ℝ) =ᵐ[volume.prod volume]
      fun z ↦ ψ₁ z.1 * ψ₂ z.2 :=
    (prod_absolutelyContinuous_rieszProdMeasure volume μ).ae_eq
      (coeFn_rankOneRieszKernel hμ₀ hμN hψ₁ hψ₂)
  have hEq : (fun z : ℝ × ℝ ↦ ψ₁ z.1 * ψ₂ z.2) =ᵐ[volume.prod volume]
      fun z ↦ ψ₁ z.2 * ψ₂ z.1 :=
    hcoe.symm.trans (((isSymmRieszKernel_iff_ae_prod _).mp hsymm).trans
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hcoe))
  have hS_pos : 0 < (volume.prod volume) (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2) := by
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]; norm_num
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2 ⊆
      {z : ℝ × ℝ | ψ₁ z.1 * ψ₂ z.2 ≠ ψ₁ z.2 * ψ₂ z.1} := fun z hz ↦ by
    have hn1 : z.2 ∉ Ioo (0 : ℝ) 1 := fun h ↦ by linarith [h.2, hz.2.1]
    simp [ψ₁, ψ₂, hz.1, hz.2, hn1]
  exact hS_pos.ne' (measure_mono_null hsub (ae_iff.mp hEq))

/-- Positive symmetry witness on `RieszProductL2 volume (1 / 2)`. -/
theorem exists_isSymmRieszKernel_half :
    ∃ ρ : RieszProductL2 (volume : Measure ℝ) (1 / 2), IsSymmRieszKernel ρ ∧ ρ ≠ 0 := by
  obtain ⟨ρ, _, hsymm, _, hnorm, _⟩ := bilinearRieszPairing_witness_half
  exact ⟨ρ, hsymm, norm_pos_iff.mp hnorm⟩

/-- Non-symmetric kernel witness separating `¬ IsSymmRieszKernel` on
`RieszProductL2 volume (1 / 2)`. -/
theorem exists_not_isSymmRieszKernel_half :
    ∃ ρ : RieszProductL2 (volume : Measure ℝ) (1 / 2), ¬ IsSymmRieszKernel ρ :=
  exists_not_isSymmRieszKernel_real (by norm_num) (by norm_num)

/-- Positive symmetry witness on `RieszProductL2 volume 0`. -/
theorem exists_isSymmRieszKernel_zero :
    ∃ ρ : RieszProductL2 (volume : Measure ℝ) 0, IsSymmRieszKernel ρ ∧ ρ ≠ 0 := by
  obtain ⟨ρ, _, hsymm, _, hnorm_sq, _⟩ := bilinearRieszPairing_witness_zero
  exact ⟨ρ, hsymm, fun h ↦ by rw [h, norm_zero] at hnorm_sq; norm_num at hnorm_sq⟩

/-- Non-symmetric kernel witness separating `¬ IsSymmRieszKernel` on `RieszProductL2 volume 0`. -/
theorem exists_not_isSymmRieszKernel_zero :
    ∃ ρ : RieszProductL2 (volume : Measure ℝ) 0, ¬ IsSymmRieszKernel ρ :=
  exists_not_isSymmRieszKernel_real le_rfl one_pos

end Witnesses

end MeasureTheory
