module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# Signed Radon Measures, Lebesgue–Atomic Decomposition, and Distributional Variation

Develops the total-variation norm `radonNorm`, `C₀(α, ℝ)*` dual pairing and exact norm isometry,
canonical Lebesgue embedding `ι` and projection `Π`, canonical atomic–diffuse and three-part
Lebesgue decompositions, total-variation weighted Dirac stationarity, and `X*`-valued
distributional derivatives with the `BV ⊂ L^∞ ⊂ L^p ⊂ L¹ ⊂ M` hierarchy on `ℝ`.

## Main declarations

- **Total variation norm & strict positivity**: `SignedMeasure.radonNorm`,
  `SignedMeasure.radonNorm_eq_zero_iff`, `SignedMeasure.abs_apply_le_radonNorm`,
  `IsStrictlyPositiveSignedMeasureOn`, `isStrictlyPositiveSignedMeasureOn_real_iff_Ioo`.
- **`C₀(α, ℝ)*` dual isometry**: `SignedMeasure.toC0DualCLM`, `SignedMeasure.norm_toC0DualCLM_le`,
  `SignedMeasure.norm_toC0DualCLM`, `SignedMeasure.toC0DualCLM_injective`.
- **Lebesgue `ι` and `Π`**: `measureIota`, `measureIotaLp`, `SignedMeasure.acPart`,
  `SignedMeasure.measurePiFn`, `measurePiLp`, `radonNorm_measureIota_eq_integral_abs`,
  `SignedMeasure.totalVariation_add_of_mutuallySingular`, `SignedMeasure.acPart_add_singularPart`,
  `SignedMeasure.measurePiFn_measureIota_ae_eq`, `SignedMeasure.acPart_measureIota`,
  `SignedMeasure.acPart_idem`, `SignedMeasure.measurePiFn_add_singular_ae_eq`.
- **Atomic, diffuse & three-part decomposition**: `IsDiffuseSignedMeasure`,
  `IsPurelyAtomicSignedMeasure`, `SignedMeasure.atomicPart`, `SignedMeasure.diffusePart`,
  `SignedMeasure.singularContinuousPart`, `SignedMeasure.atomicPart_add_diffusePart`,
  `SignedMeasure.eq_atomicPart_and_diffusePart`,
  `SignedMeasure.acPart_add_singularContinuousPart_add_atomicPart`,
  `SignedMeasure.eq_three_part_of_lebesgue_atomic`.
- **Dirac stationarity & `BV`–`M` hierarchy**: `SignedMeasure.weightedDirac`,
  `SignedMeasure.radonNorm_weightedDirac_sub`, `IsRadonContinuousOn`,
  `isRadonContinuousOn_weightedDirac_iff`, `deriv_eq_zero_of_isRadonContinuousOn_weightedDirac`,
  `IsSmoothCompactSupportOn`, `exists_isSmoothCompactSupportOn_Ioo_integral_eq_one`,
  `HasBoundedDistributionalDerivOn`, `IsDistributionalDerivOn`, `IsDistributionalDerivOn.unique`,
  `HasBoundedDistributionalDerivOn.existsUnique`, `MemBVOn`, `MemBVOn.memLp_top`,
  `memLp_of_memLp_top`, `integrableOn_of_memLp`, `MemBVOn.integrableOn`, `testToC0`,
  `MemBVOn.exists_isDistributionalDerivOn_c0`.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open scoped CompactlySupported ZeroAtInfty ContDiff

namespace MeasureTheory

/-! ### 1. Total variation norm and strictly positive signed measures -/

section RadonNorm

variable {α : Type*} [MeasurableSpace α]

namespace SignedMeasure

/-- The total variation norm `|μ|(univ)` of a signed measure. -/
def radonNorm (μ : SignedMeasure α) : ℝ := μ.totalVariation.real Set.univ

theorem radonNorm_def (μ : SignedMeasure α) : μ.radonNorm = μ.totalVariation.real Set.univ := rfl

theorem radonNorm_nonneg (μ : SignedMeasure α) : 0 ≤ μ.radonNorm := measureReal_nonneg

@[simp] theorem radonNorm_zero : (0 : SignedMeasure α).radonNorm = 0 := by
  simp [radonNorm_def, totalVariation_zero]

@[simp] theorem radonNorm_neg (μ : SignedMeasure α) : (-μ).radonNorm = μ.radonNorm := by
  simp [radonNorm_def, totalVariation_neg]

@[simp] theorem radonNorm_smul (c : ℝ) (μ : SignedMeasure α) :
    (c • μ).radonNorm = |c| * μ.radonNorm := by
  simp [radonNorm_def, totalVariation_eq_variation, VectorMeasure.variation_smul, measureReal_def,
    ENNReal.toReal_mul]

theorem radonNorm_add_le (μ ν : SignedMeasure α) :
    (μ + ν).radonNorm ≤ μ.radonNorm + ν.radonNorm := by
  simp only [radonNorm_def, totalVariation_eq_variation, measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le univ)

theorem radonNorm_sub_le (μ ν : SignedMeasure α) :
    (μ - ν).radonNorm ≤ μ.radonNorm + ν.radonNorm := by
  rw [sub_eq_add_neg]; simpa using radonNorm_add_le μ (-ν)

/-- Evaluating a signed measure at any set is bounded in absolute value by `radonNorm`. -/
theorem abs_apply_le_radonNorm (μ : SignedMeasure α) (s : Set α) : |μ s| ≤ μ.radonNorm :=
  (μ.norm_le_totalVariation s).trans (measureReal_mono (subset_univ s))

/-- A signed measure has zero total variation norm if and only if it is the zero measure. -/
@[simp] theorem radonNorm_eq_zero_iff {μ : SignedMeasure α} : μ.radonNorm = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext s hs
  exact abs_nonpos_iff.mp (h ▸ abs_apply_le_radonNorm μ s)

end SignedMeasure

/-- A signed measure is strictly positive on `Ω` if it is nonnegative on measurable subsets of `Ω`
and strictly positive on nonempty open subsets of `Ω`. -/
def IsStrictlyPositiveSignedMeasureOn [TopologicalSpace α] (μ : SignedMeasure α) (Ω : Set α) :
    Prop :=
  (∀ A, MeasurableSet A → A ⊆ Ω → 0 ≤ μ A) ∧
    ∀ U, IsOpen U → U.Nonempty → U ⊆ Ω → 0 < μ U

@[simp, grind =] theorem isStrictlyPositiveSignedMeasureOn_iff [TopologicalSpace α]
    (μ : SignedMeasure α) (Ω : Set α) :
    IsStrictlyPositiveSignedMeasureOn μ Ω ↔
      (∀ A, MeasurableSet A → A ⊆ Ω → 0 ≤ μ A) ∧
        ∀ U, IsOpen U → U.Nonempty → U ⊆ Ω → 0 < μ U := Iff.rfl

theorem IsStrictlyPositiveSignedMeasureOn.nonneg [TopologicalSpace α]
    {μ : SignedMeasure α} {Ω : Set α} (h : IsStrictlyPositiveSignedMeasureOn μ Ω)
    {A : Set α} (hA : MeasurableSet A) (hAΩ : A ⊆ Ω) : 0 ≤ μ A := h.1 A hA hAΩ

theorem IsStrictlyPositiveSignedMeasureOn.pos_of_isOpen [TopologicalSpace α]
    {μ : SignedMeasure α} {Ω : Set α} (h : IsStrictlyPositiveSignedMeasureOn μ Ω)
    {U : Set α} (hU : IsOpen U) (hne : U.Nonempty) (hUΩ : U ⊆ Ω) : 0 < μ U := h.2 U hU hne hUΩ

/-- On `ℝ`, strict positivity on `Ω` is equivalent to nonnegativity on measurable subsets of `Ω`
and strict positivity on all nonempty open intervals `(a, b) ⊆ Ω`. -/
theorem isStrictlyPositiveSignedMeasureOn_real_iff_Ioo (μ : SignedMeasure ℝ) (Ω : Set ℝ) :
    IsStrictlyPositiveSignedMeasureOn μ Ω ↔
      (∀ A, MeasurableSet A → A ⊆ Ω → 0 ≤ μ A) ∧
        ∀ a b, a < b → Ioo a b ⊆ Ω → 0 < μ (Ioo a b) := by
  refine ⟨fun h ↦ ⟨h.1, fun a b hab ↦ h.2 _ isOpen_Ioo (nonempty_Ioo.mpr hab)⟩, ?_⟩
  rintro ⟨hnn, hIoo⟩
  refine ⟨hnn, fun U hU ⟨x, hx⟩ hUΩ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  rw [Real.ball_eq_Ioo] at hball
  have hsplit : μ U = μ (Ioo (x - r) (x + r)) + μ (U \ Ioo (x - r) (x + r)) := by
    rw [← VectorMeasure.of_union disjoint_sdiff_right measurableSet_Ioo
      (hU.measurableSet.diff measurableSet_Ioo), union_sdiff_cancel hball]
  rw [hsplit]
  exact add_pos_of_pos_of_nonneg (hIoo _ _ (by linarith) (hball.trans hUΩ))
    (hnn _ (hU.measurableSet.diff measurableSet_Ioo) (sdiff_subset.trans hUΩ))

/-- Positive witness on `ℝ`: Lebesgue measure restricted to `(0, 1)`. -/
theorem exists_strictlyPositiveSignedMeasureOn_real :
    ∃ μ : SignedMeasure ℝ, IsStrictlyPositiveSignedMeasureOn μ (Ioo 0 1) := by
  refine ⟨(volume.restrict (Ioo (0 : ℝ) 1)).toSignedMeasure,
    (isStrictlyPositiveSignedMeasureOn_real_iff_Ioo _ _).mpr
      ⟨fun A hA _ ↦ by rw [Measure.toSignedMeasure_apply_measurable hA]; exact measureReal_nonneg,
        fun a b hab hsub ↦ ?_⟩⟩
  rw [Measure.toSignedMeasure_apply_measurable measurableSet_Ioo,
    measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hab.le)]
  linarith

/-- Non-example on `ℝ`: the Dirac mass at `0` fails strict positivity on `(-1, 1)`. -/
theorem not_isStrictlyPositiveSignedMeasureOn_dirac_real :
    ¬IsStrictlyPositiveSignedMeasureOn (Measure.dirac (0 : ℝ)).toSignedMeasure (Ioo (-1) 1) := by
  intro h
  have hpos := h.pos_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
    fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  simp [Measure.toSignedMeasure_apply_measurable measurableSet_Ioo, measureReal_def] at hpos

end RadonNorm

/-! ### 2. Continuous dual pairing on `C₀(α, ℝ)` and exact norm isometry -/

section C0Dual

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

private lemma integrable_c0_of_finite [OpensMeasurableSpace α] (ρ : Measure α)
    [IsFiniteMeasure ρ] (f : C₀(α, ℝ)) : Integrable f ρ :=
  Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun x ↦ by simpa using f.toBCF.norm_coe_le_norm x)

namespace SignedMeasure

/-- Pointwise norm bound on the `C₀(α, ℝ)` pairing of a signed measure. -/
theorem norm_toC0Dual_integral_sub_le (μ : SignedMeasure α) (f : C₀(α, ℝ)) :
    ‖∫ x, f x ∂μ.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.toJordanDecomposition.negPart‖ ≤ μ.radonNorm * ‖f‖ := by
  have hbd (ρ : Measure α) [IsFiniteMeasure ρ] : ‖∫ x, f x ∂ρ‖ ≤ ‖f‖ * ρ.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun x ↦ by
      simpa [ZeroAtInftyContinuousMap.toBCF_apply] using f.toBCF.norm_coe_le_norm x)
  have hsum : μ.toJordanDecomposition.posPart.real univ +
      μ.toJordanDecomposition.negPart.real univ = μ.radonNorm := by
    rw [← measureReal_add_apply, ← totalVariation, radonNorm_def]
  calc ‖∫ x, f x ∂μ.toJordanDecomposition.posPart -
          ∫ x, f x ∂μ.toJordanDecomposition.negPart‖
      ≤ ‖∫ x, f x ∂μ.toJordanDecomposition.posPart‖ +
          ‖∫ x, f x ∂μ.toJordanDecomposition.negPart‖ := norm_sub_le _ _
    _ ≤ ‖f‖ * μ.toJordanDecomposition.posPart.real univ +
          ‖f‖ * μ.toJordanDecomposition.negPart.real univ := add_le_add (hbd _) (hbd _)
    _ = μ.radonNorm * ‖f‖ := by rw [← mul_add, hsum, mul_comm]

variable [OpensMeasurableSpace α]

/-- Continuous linear functional on `C₀(α, ℝ)` induced by integration against a signed measure. -/
def toC0DualCLM : SignedMeasure α →ₗ[ℝ] StrongDual ℝ C₀(α, ℝ) where
  toFun μ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x, f x ∂μ.toJordanDecomposition.posPart -
            ∫ x, f x ∂μ.toJordanDecomposition.negPart
        map_add' := fun f g ↦ by
          have hp := integrable_c0_of_finite μ.toJordanDecomposition.posPart
          have hn := integrable_c0_of_finite μ.toJordanDecomposition.negPart
          simp only [FunLike.coe_add, Pi.add_apply]
          rw [integral_add (hp f) (hp g), integral_add (hn f) (hn g)]; ring
        map_smul' := fun c f ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            integral_const_mul]; ring }
      μ.radonNorm (norm_toC0Dual_integral_sub_le μ)
  map_add' μ ν := by
    ext f
    have hμ : μ.Integrable f := integrable_c0_of_finite μ.variation f
    have hν : ν.Integrable f := integrable_c0_of_finite ν.variation f
    have hμν : (μ + ν).Integrable f := integrable_c0_of_finite (μ + ν).variation f
    change ∫ x, f x ∂(μ + ν).toJordanDecomposition.posPart -
        ∫ x, f x ∂(μ + ν).toJordanDecomposition.negPart =
      (∫ x, f x ∂μ.toJordanDecomposition.posPart - ∫ x, f x ∂μ.toJordanDecomposition.negPart) +
      (∫ x, f x ∂ν.toJordanDecomposition.posPart - ∫ x, f x ∂ν.toJordanDecomposition.negPart)
    rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hμν,
      ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hμ,
      ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hν,
      VectorMeasure.integral_add_vectorMeasure hμ hν]
  map_smul' c μ := by
    ext f
    have hμ : μ.Integrable f := integrable_c0_of_finite μ.variation f
    have hcμ : (c • μ).Integrable f := integrable_c0_of_finite (c • μ).variation f
    change ∫ x, f x ∂(c • μ).toJordanDecomposition.posPart -
        ∫ x, f x ∂(c • μ).toJordanDecomposition.negPart =
      c * (∫ x, f x ∂μ.toJordanDecomposition.posPart - ∫ x, f x ∂μ.toJordanDecomposition.negPart)
    rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hcμ,
      ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hμ,
      VectorMeasure.integral_smul_vectorMeasure_mul]

@[simp] theorem toC0DualCLM_apply (μ : SignedMeasure α) (f : C₀(α, ℝ)) :
    μ.toC0DualCLM f = ∫ x, f x ∂μ.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.toJordanDecomposition.negPart := rfl

theorem toC0DualCLM_eq_integral_mul (μ : SignedMeasure α) (f : C₀(α, ℝ)) :
    μ.toC0DualCLM f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by
  rw [toC0DualCLM_apply, ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart]
  exact integrable_c0_of_finite μ.variation f

/-- Operator norm upper bound `‖μ.toC0DualCLM‖ ≤ μ.radonNorm`. -/
theorem norm_toC0DualCLM_le (μ : SignedMeasure α) : ‖μ.toC0DualCLM‖ ≤ μ.radonNorm :=
  LinearMap.mkContinuous_norm_le _ (radonNorm_nonneg μ) (norm_toC0Dual_integral_sub_le μ)

end SignedMeasure

section Isometry

variable [T2Space α] [LocallyCompactSpace α] [BorelSpace α]

private def c0OfCompactSupport (f : C(α, ℝ)) (hf : IsCompact (tsupport f)) : C₀(α, ℝ) where
  toContinuousMap := f
  zero_at_infty' := HasCompactSupport.is_zero_at_infty hf

omit [LocallyCompactSpace α] in
private lemma measureReal_sub_integral_le_of_compact_approx {ρ : Measure α} [IsFiniteMeasure ρ]
    {S K : Set α} {h : α → ℝ} {ε : ℝ} (hε : 0 < ε) (hρS : ρ S = 0) (hK : IsCompact K)
    (hKρ : ρ (Sᶜ \ K) < ENNReal.ofReal (ε / 4)) (hi : Integrable h ρ)
    (hbd : ∀ x, |h x| ≤ 1) (hK1 : ∀ x ∈ K, 1 - h x = 0) :
    ρ.real univ - ∫ x, h x ∂ρ ≤ ε / 2 := by
  have huniv : Kᶜ ⊆ S ∪ (Sᶜ \ K) := fun x hx ↦
    (em (x ∈ S)).elim Or.inl fun hxS ↦ Or.inr ⟨hxS, hx⟩
  have hcompl : ρ.real Kᶜ ≤ ε / 4 := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
    calc ρ Kᶜ ≤ ρ (S ∪ (Sᶜ \ K)) := measure_mono huniv
      _ ≤ ρ S + ρ (Sᶜ \ K) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 4) := by rw [hρS, zero_add]; exact hKρ.le
  have hKm : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hind : Integrable (fun x ↦ (2 : ℝ) * Kᶜ.indicator 1 x) ρ :=
    (IntegrableOn.integrable_indicator integrableOn_const hKm).const_mul 2
  rw [show ρ.real univ - ∫ x, h x ∂ρ = ∫ x, (1 - h x) ∂ρ by
    rw [integral_sub (integrable_const 1) hi, integral_const, smul_eq_mul, mul_one]]
  calc ∫ x, (1 - h x) ∂ρ ≤ ∫ x, (2 : ℝ) * Kᶜ.indicator 1 x ∂ρ := by
        refine integral_mono ((integrable_const 1).sub hi) hind fun x ↦ ?_
        by_cases hx : x ∈ K
        · simp [hx, hK1 x hx]
        · rw [indicator_of_mem (show x ∈ Kᶜ from hx), Pi.one_apply, mul_one]
          linarith [(abs_le.mp (hbd x)).1]
    _ = 2 * ρ.real Kᶜ := by rw [integral_const_mul, integral_indicator_one hKm]
    _ ≤ ε / 2 := by linarith

/-- **Riesz dual norm isometry.** When both Jordan parts of `μ` are inner regular for compact
sets on finite-measure sets, `‖μ.toC0DualCLM‖ = μ.radonNorm`. -/
theorem SignedMeasure.norm_toC0DualCLM (μ : SignedMeasure α)
    [μ.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
    [μ.toJordanDecomposition.negPart.InnerRegularCompactLTTop] :
    ‖μ.toC0DualCLM‖ = μ.radonNorm := by
  refine le_antisymm (norm_toC0DualCLM_le μ) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set j := μ.toJordanDecomposition
  obtain ⟨S, hS, hSpos, hSneg⟩ := j.mutuallySingular
  have hδpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨Kp, hKpS, hKpc, hKpμ⟩ :=
    hS.compl.exists_isCompact_sdiff_lt (measure_ne_top j.posPart Sᶜ) hδpos.ne'
  obtain ⟨Kn, hKnS, hKnc, hKnμ⟩ :=
    hS.exists_isCompact_sdiff_lt (measure_ne_top j.negPart S) hδpos.ne'
  obtain ⟨gp, hgp1, hgpc, hgps, hgp01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hKpc
    hKnc.isClosed.isOpen_compl fun x hx hxn ↦ hKpS hx (hKnS hxn)
  obtain ⟨gn, hgn1, hgnc, hgns, hgn01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hKnc
    hKpc.isClosed.isOpen_compl fun x hx hxp ↦ hKpS hxp (hKnS hx)
  let f : C₀(α, ℝ) := c0OfCompactSupport gp hgpc - c0OfCompactSupport gn hgnc
  have hf_val (x : α) : f x = gp x - gn x := rfl
  have hf_le (x : α) : |f x| ≤ 1 := abs_le.mpr
    ⟨by linarith [hf_val x, (hgp01 x).1, (hgn01 x).2],
      by linarith [hf_val x, (hgp01 x).2, (hgn01 x).1]⟩
  have hfnorm : ‖f‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    exact fun x ↦ by simpa using hf_le x
  have h1p := measureReal_sub_integral_le_of_compact_approx hε hSpos hKpc hKpμ
    (integrable_c0_of_finite j.posPart f) hf_le fun x hx ↦ by
      have hn0 : gn x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hgns hm hx
      rw [hf_val, hgp1 hx, Pi.one_apply, hn0, sub_zero, sub_self]
  have h1n : j.negPart.real univ + ∫ x, f x ∂j.negPart ≤ ε / 2 := by
    have h := measureReal_sub_integral_le_of_compact_approx (h := fun x ↦ -f x) hε
      (by simpa using hSneg) hKnc (by simpa using hKnμ)
      (integrable_c0_of_finite j.negPart f).neg (fun x ↦ by simpa using hf_le x) fun x hx ↦ by
        have hp0 : gp x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hgps hm hx
        rw [hf_val, hp0, hgn1 hx, Pi.one_apply, zero_sub, sub_neg_eq_add, add_neg_cancel]
    simpa [integral_neg, sub_neg_eq_add] using h
  have hnorm_radon : μ.radonNorm = j.posPart.real univ + j.negPart.real univ := by
    rw [radonNorm_def, totalVariation, measureReal_add_apply]
  have hf_bound : μ.toC0DualCLM f ≤ ‖μ.toC0DualCLM‖ :=
    (le_abs_self _).trans ((μ.toC0DualCLM.le_opNorm f).trans
      (mul_le_of_le_one_right (norm_nonneg _) hfnorm))
  rw [toC0DualCLM_apply] at hf_bound
  linarith

/-- Injectivity of `toC0DualCLM` when both Jordan parts of `μ` and `ν` are inner regular for
compact sets on finite-measure sets. -/
theorem SignedMeasure.toC0DualCLM_injective {μ ν : SignedMeasure α}
    [μ.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
    [μ.toJordanDecomposition.negPart.InnerRegularCompactLTTop]
    [ν.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
    [ν.toJordanDecomposition.negPart.InnerRegularCompactLTTop]
    (h : μ.toC0DualCLM = ν.toC0DualCLM) : μ = ν := by
  have hreg (σ : SignedMeasure α) [σ.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
      [σ.toJordanDecomposition.negPart.InnerRegularCompactLTTop] : σ.variation.Regular := by
    rw [← totalVariation_eq_variation, totalVariation]
    exact ⟨fun _ hU _ hr ↦ Measure.InnerRegular.innerRegular hU.measurableSet _ hr⟩
  have hμr : μ.variation.Regular := hreg μ
  have hνr : ν.variation.Regular := hreg ν
  refine VectorMeasure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hf := congrArg (fun L : StrongDual ℝ C₀(α, ℝ) ↦
    L ⟨⟨f, f.continuous⟩, f.hasCompactSupport.is_zero_at_infty⟩) h
  rwa [SignedMeasure.toC0DualCLM_eq_integral_mul, SignedMeasure.toC0DualCLM_eq_integral_mul] at hf

end Isometry

end C0Dual

/-! ### 3. Canonical Lebesgue embedding `ι` and projection `Π` -/

section LebesgueMaps

variable {α : Type*} [MeasurableSpace α]

/-- Canonical embedding `ι(f) := ν.withDensityᵥ f` into `SignedMeasure α`. -/
def measureIota (ν : Measure α) (f : α → ℝ) : SignedMeasure α := ν.withDensityᵥ f

theorem measureIota_def (ν : Measure α) (f : α → ℝ) : measureIota ν f = ν.withDensityᵥ f := rfl

@[simp] theorem measureIota_zero (ν : Measure α) : measureIota ν 0 = 0 := withDensityᵥ_zero

@[simp] theorem measureIota_neg (ν : Measure α) (f : α → ℝ) :
    measureIota ν (-f) = -measureIota ν f := withDensityᵥ_neg

theorem measureIota_add {ν : Measure α} {f g : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    measureIota ν (f + g) = measureIota ν f + measureIota ν g := withDensityᵥ_add hf hg

@[simp] theorem measureIota_smul (ν : Measure α) (c : ℝ) (f : α → ℝ) :
    measureIota ν (c • f) = c • measureIota ν f := withDensityᵥ_smul f c

theorem measureIota_apply {ν : Measure α} {f : α → ℝ} (hf : Integrable f ν)
    {s : Set α} (hs : MeasurableSet s) : measureIota ν f s = ∫ x in s, f x ∂ν :=
  withDensityᵥ_apply hf hs

theorem measureIota_absolutelyContinuous (ν : Measure α) (f : α → ℝ) :
    measureIota ν f ≪ᵥ ν.toENNRealVectorMeasure := Measure.withDensityᵥ_absolutelyContinuous ν f

/-- **L¹–M isometry.** `(measureIota ν f).radonNorm = ∫ |f| ∂ν` for `f ∈ L¹(ν)`. -/
theorem radonNorm_measureIota_eq_integral_abs {ν : Measure α} {f : α → ℝ} (hf : Integrable f ν) :
    (measureIota ν f).radonNorm = ∫ x, |f x| ∂ν := by
  rw [measureIota_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation_eq_variation,
    Measure.variation_withDensityᵥ hf, measureReal_def, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp [Real.norm_eq_abs]

/-- Canonical linear isometric embedding `L¹(ν) → SignedMeasure α`. -/
def measureIotaLp (ν : Measure α) : Lp ℝ 1 ν →ₗ[ℝ] SignedMeasure α where
  toFun f := measureIota ν f
  map_add' f g := by
    rw [measureIota_def, measureIota_def, measureIota_def,
      WithDensityᵥEq.congr_ae (Lp.coeFn_add f g),
      withDensityᵥ_add (L1.integrable_coeFn f) (L1.integrable_coeFn g)]
  map_smul' c f := by
    rw [measureIota_def, WithDensityᵥEq.congr_ae (Lp.coeFn_smul c f),
      ← measureIota_def, measureIota_smul]; rfl

@[simp] theorem measureIotaLp_apply (ν : Measure α) (f : Lp ℝ 1 ν) :
    measureIotaLp ν f = measureIota ν f := rfl

theorem radonNorm_measureIotaLp (ν : Measure α) (f : Lp ℝ 1 ν) :
    (measureIotaLp ν f).radonNorm = ‖f‖ := by
  rw [measureIotaLp_apply, radonNorm_measureIota_eq_integral_abs (L1.integrable_coeFn f),
    L1.norm_eq_integral_norm f]; simp [Real.norm_eq_abs]

theorem measureIotaLp_injective (ν : Measure α) : Function.Injective (measureIotaLp ν) := by
  intro f g hfg
  rw [← sub_eq_zero, ← norm_eq_zero, ← radonNorm_measureIotaLp ν (f - g), map_sub, hfg, sub_self,
    SignedMeasure.radonNorm_zero]

namespace SignedMeasure

/-- Absolutely continuous part `μ_ac := ν.withDensityᵥ (μ.rnDeriv ν)`. -/
def acPart (μ : SignedMeasure α) (ν : Measure α) : SignedMeasure α :=
  measureIota ν (μ.rnDeriv ν)

theorem acPart_def (μ : SignedMeasure α) (ν : Measure α) :
    μ.acPart ν = measureIota ν (μ.rnDeriv ν) := rfl

@[simp] theorem acPart_zero (ν : Measure α) : (0 : SignedMeasure α).acPart ν = 0 := by
  have hae : (0 : SignedMeasure α).rnDeriv ν =ᵐ[ν] 0 :=
    (eq_rnDeriv 0 0 (integrable_zero _ _ ν) VectorMeasure.MutuallySingular.zero_left (by simp)).symm
  rw [acPart_def, measureIota_def, WithDensityᵥEq.congr_ae hae, withDensityᵥ_zero]

theorem acPart_absolutelyContinuous (μ : SignedMeasure α) (ν : Measure α) :
    μ.acPart ν ≪ᵥ ν.toENNRealVectorMeasure := measureIota_absolutelyContinuous ν _

theorem acPart_add_singularPart (μ : SignedMeasure α) (ν : Measure α)
    [μ.HaveLebesgueDecomposition ν] : μ.acPart ν + μ.singularPart ν = μ := by
  rw [acPart_def, measureIota_def, add_comm, singularPart_add_withDensity_rnDeriv_eq]

/-- Total variation is additive on mutually singular signed measures. -/
theorem totalVariation_add_of_mutuallySingular {μ σ : SignedMeasure α} (h : μ ⟂ᵥ σ) :
    (μ + σ).totalVariation = μ.totalVariation + σ.totalVariation := by
  rw [mutuallySingular_iff, totalVariation_mutuallySingular_iff] at h
  have hpn := Measure.MutuallySingular.add_right_iff.mp h.1
  have hnp := Measure.MutuallySingular.add_right_iff.mp h.2
  have hms : (μ.toJordanDecomposition.posPart + σ.toJordanDecomposition.posPart) ⟂ₘ
      (μ.toJordanDecomposition.negPart + σ.toJordanDecomposition.negPart) :=
    (μ.toJordanDecomposition.mutuallySingular.add_right hpn.2).add_left
      (hnp.1.symm.add_right σ.toJordanDecomposition.mutuallySingular)
  have hjd : (μ + σ).toJordanDecomposition =
      ⟨μ.toJordanDecomposition.posPart + σ.toJordanDecomposition.posPart,
        μ.toJordanDecomposition.negPart + σ.toJordanDecomposition.negPart, hms⟩ := by
    refine JordanDecomposition.toSignedMeasure_injective ?_
    rw [toSignedMeasure_toJordanDecomposition]; ext s hs
    simp only [JordanDecomposition.toSignedMeasure, add_apply, sub_apply,
      Measure.toSignedMeasure_apply_measurable hs]
    rw [measureReal_add_apply, measureReal_add_apply,
      apply_eq_posPart_real_sub_negPart_real μ hs, apply_eq_posPart_real_sub_negPart_real σ hs]
    ring
  rw [totalVariation, hjd]; simp only [totalVariation]; abel

theorem radonNorm_add_of_mutuallySingular {μ σ : SignedMeasure α} (h : μ ⟂ᵥ σ) :
    (μ + σ).radonNorm = μ.radonNorm + σ.radonNorm := by
  rw [radonNorm_def, radonNorm_def, radonNorm_def, totalVariation_add_of_mutuallySingular h,
    measureReal_add_apply]

private lemma totalVariation_acPart_ac (μ : SignedMeasure α) (ν : Measure α) :
    (μ.acPart ν).totalVariation ≪ ν := by
  have hac := acPart_absolutelyContinuous μ ν
  rwa [absolutelyContinuous_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hac

private lemma totalVariation_singularPart_ms (μ : SignedMeasure α) (ν : Measure α) :
    (μ.singularPart ν).totalVariation ⟂ₘ ν := by
  have hsing := mutuallySingular_singularPart μ ν
  rwa [mutuallySingular_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hsing

theorem acPart_mutuallySingular_singularPart (μ : SignedMeasure α) (ν : Measure α) :
    μ.acPart ν ⟂ᵥ μ.singularPart ν := by
  rw [mutuallySingular_iff]
  exact (totalVariation_singularPart_ms μ ν).symm.mono_ac
    (totalVariation_acPart_ac μ ν) Measure.AbsolutelyContinuous.rfl

/-- Canonical function-valued Lebesgue projection `Π(μ) := dμ_ac / dν`. -/
def measurePiFn (μ : SignedMeasure α) (ν : Measure α) : α → ℝ := μ.rnDeriv ν

theorem measurePiFn_def (μ : SignedMeasure α) (ν : Measure α) :
    μ.measurePiFn ν = μ.rnDeriv ν := rfl

theorem integrable_measurePiFn (μ : SignedMeasure α) (ν : Measure α) :
    Integrable (μ.measurePiFn ν) ν := integrable_rnDeriv μ ν

/-- Right-inverse identity `Π(ι(f)) = f` `ν`-a.e. for `f ∈ L¹(ν)`. -/
theorem measurePiFn_measureIota_ae_eq {ν : Measure α} {f : α → ℝ} (hf : Integrable f ν) :
    (measureIota ν f).measurePiFn ν =ᵐ[ν] f :=
  (eq_rnDeriv 0 f hf VectorMeasure.MutuallySingular.zero_left (zero_add _).symm).symm

/-- `acPart (ι(f)) = ι(f)` for every `f ∈ L¹(ν)`. -/
theorem acPart_measureIota {ν : Measure α} {f : α → ℝ} (hf : Integrable f ν) :
    (measureIota ν f).acPart ν = measureIota ν f :=
  WithDensityᵥEq.congr_ae (measurePiFn_measureIota_ae_eq hf)

@[simp] theorem acPart_idem (μ : SignedMeasure α) (ν : Measure α) :
    (μ.acPart ν).acPart ν = μ.acPart ν := acPart_measureIota (integrable_rnDeriv μ ν)

/-- Adding any `ν`-singular signed measure `σ` preserves `measurePiFn (·, ν)` `ν`-a.e. -/
theorem measurePiFn_add_singular_ae_eq (μ : SignedMeasure α) {σ : SignedMeasure α}
    (ν : Measure α) [μ.HaveLebesgueDecomposition ν] (hσ : σ ⟂ᵥ ν.toENNRealVectorMeasure) :
    (μ + σ).measurePiFn ν =ᵐ[ν] μ.measurePiFn ν := by
  have hsplit : μ + σ = (μ.singularPart ν + σ) + ν.withDensityᵥ (μ.rnDeriv ν) := by
    calc μ + σ = (μ.acPart ν + μ.singularPart ν) + σ := by rw [acPart_add_singularPart]
      _ = (μ.singularPart ν + σ) + ν.withDensityᵥ (μ.rnDeriv ν) := by
          rw [acPart_def, measureIota_def]; abel
  exact (eq_rnDeriv (μ.singularPart ν + σ) (μ.rnDeriv ν) (integrable_rnDeriv μ ν)
    ((mutuallySingular_singularPart μ ν).add_left hσ) hsplit).symm

end SignedMeasure

/-- Canonical linear projection `Π : SignedMeasure α →ₗ[ℝ] L¹(ν)`. -/
def measurePiLp (ν : Measure α) [SigmaFinite ν] : SignedMeasure α →ₗ[ℝ] Lp ℝ 1 ν where
  toFun μ := (μ.integrable_measurePiFn ν).toL1 (μ.measurePiFn ν)
  map_add' μ₁ μ₂ := by
    ext1
    filter_upwards [Integrable.coeFn_toL1 ((μ₁ + μ₂).integrable_measurePiFn ν),
      SignedMeasure.rnDeriv_add μ₁ μ₂ ν, Integrable.coeFn_toL1 (μ₁.integrable_measurePiFn ν),
      Integrable.coeFn_toL1 (μ₂.integrable_measurePiFn ν),
      Lp.coeFn_add ((μ₁.integrable_measurePiFn ν).toL1 (μ₁.measurePiFn ν))
        ((μ₂.integrable_measurePiFn ν).toL1 (μ₂.measurePiFn ν))] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₃, h₄]; exact h₂
  map_smul' c μ := by
    ext1
    filter_upwards [Integrable.coeFn_toL1 ((c • μ).integrable_measurePiFn ν),
      SignedMeasure.rnDeriv_smul μ ν c, Integrable.coeFn_toL1 (μ.integrable_measurePiFn ν),
      Lp.coeFn_smul c ((μ.integrable_measurePiFn ν).toL1 (μ.measurePiFn ν))] with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]; rw [h₁, h₄, Pi.smul_apply, h₃]; exact h₂

theorem measurePiLp_measureIotaLp (ν : Measure α) [SigmaFinite ν] (f : Lp ℝ 1 ν) :
    measurePiLp ν (measureIotaLp ν f) = f := by
  ext1
  exact (Integrable.coeFn_toL1 ((measureIotaLp ν f).integrable_measurePiFn ν)).trans
    (SignedMeasure.measurePiFn_measureIota_ae_eq (L1.integrable_coeFn f))

theorem norm_measurePiLp_le (ν : Measure α) [SigmaFinite ν] (μ : SignedMeasure α) :
    ‖measurePiLp ν μ‖ ≤ μ.radonNorm := by
  calc ‖measurePiLp ν μ‖ = ∫ x, |μ.rnDeriv ν x| ∂ν := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae
          ((Integrable.coeFn_toL1 (μ.integrable_measurePiFn ν)).mono fun x hx ↦ ?_)
        change ‖((μ.integrable_measurePiFn ν).toL1 (μ.measurePiFn ν) : α → ℝ) x‖ = |μ.rnDeriv ν x|
        rw [hx, SignedMeasure.measurePiFn_def, Real.norm_eq_abs]
    _ = (μ.acPart ν).radonNorm :=
        (radonNorm_measureIota_eq_integral_abs (SignedMeasure.integrable_rnDeriv μ ν)).symm
    _ ≤ (μ.acPart ν).radonNorm + (μ.singularPart ν).radonNorm :=
        le_add_of_nonneg_right (SignedMeasure.radonNorm_nonneg _)
    _ = μ.radonNorm := by
        rw [← SignedMeasure.radonNorm_add_of_mutuallySingular
          (SignedMeasure.acPart_mutuallySingular_singularPart μ ν),
          SignedMeasure.acPart_add_singularPart]

end LebesgueMaps

/-! ### 4. Canonical atomic, diffuse, and singular-continuous decomposition -/

section AtomicDiffuse

variable {α : Type*} [MeasurableSpace α]

/-- A signed measure is diffuse if it vanishes on every singleton `{x}`. -/
def IsDiffuseSignedMeasure (μ : SignedMeasure α) : Prop := ∀ x : α, μ {x} = 0

@[simp, grind =, nolint simpNF] theorem isDiffuseSignedMeasure_iff (μ : SignedMeasure α) :
    IsDiffuseSignedMeasure μ ↔ ∀ x : α, μ {x} = 0 := Iff.rfl

theorem isDiffuseSignedMeasure_zero : IsDiffuseSignedMeasure (0 : SignedMeasure α) :=
  fun _ ↦ rfl

theorem IsDiffuseSignedMeasure.neg {μ : SignedMeasure α} (h : IsDiffuseSignedMeasure μ) :
    IsDiffuseSignedMeasure (-μ) := fun x ↦ by simp [h x]

theorem IsDiffuseSignedMeasure.add {μ ν : SignedMeasure α}
    (hμ : IsDiffuseSignedMeasure μ) (hν : IsDiffuseSignedMeasure ν) :
    IsDiffuseSignedMeasure (μ + ν) := fun x ↦ by simp [hμ x, hν x]

theorem IsDiffuseSignedMeasure.sub {μ ν : SignedMeasure α}
    (hμ : IsDiffuseSignedMeasure μ) (hν : IsDiffuseSignedMeasure ν) :
    IsDiffuseSignedMeasure (μ - ν) := fun x ↦ by simp [hμ x, hν x]

theorem IsDiffuseSignedMeasure.smul {μ : SignedMeasure α} (c : ℝ)
    (h : IsDiffuseSignedMeasure μ) : IsDiffuseSignedMeasure (c • μ) := fun x ↦ by simp [h x]

/-- A signed measure is purely atomic if its total variation concentrates on a countable set. -/
def IsPurelyAtomicSignedMeasure (μ : SignedMeasure α) : Prop :=
  ∃ S : Set α, S.Countable ∧ μ.totalVariation Sᶜ = 0

@[simp, grind =] theorem isPurelyAtomicSignedMeasure_iff (μ : SignedMeasure α) :
    IsPurelyAtomicSignedMeasure μ ↔ ∃ S : Set α, S.Countable ∧ μ.totalVariation Sᶜ = 0 := Iff.rfl

theorem isPurelyAtomicSignedMeasure_zero :
    IsPurelyAtomicSignedMeasure (0 : SignedMeasure α) :=
  ⟨∅, countable_empty, by simp [SignedMeasure.totalVariation_zero]⟩

theorem IsPurelyAtomicSignedMeasure.neg {μ : SignedMeasure α}
    (h : IsPurelyAtomicSignedMeasure μ) : IsPurelyAtomicSignedMeasure (-μ) :=
  let ⟨S, hSc, hS⟩ := h; ⟨S, hSc, by simpa [SignedMeasure.totalVariation_neg] using hS⟩

theorem IsPurelyAtomicSignedMeasure.add {μ ν : SignedMeasure α}
    (hμ : IsPurelyAtomicSignedMeasure μ) (hν : IsPurelyAtomicSignedMeasure ν) :
    IsPurelyAtomicSignedMeasure (μ + ν) := by
  rcases hμ with ⟨S₁, hS₁c, hS₁⟩; rcases hν with ⟨S₂, hS₂c, hS₂⟩
  refine ⟨S₁ ∪ S₂, hS₁c.union hS₂c, nonpos_iff_eq_zero.mp ?_⟩
  rw [SignedMeasure.totalVariation_eq_variation]
  calc (μ + ν).variation (S₁ ∪ S₂)ᶜ ≤ μ.variation (S₁ ∪ S₂)ᶜ + ν.variation (S₁ ∪ S₂)ᶜ :=
        VectorMeasure.variation_add_le _
    _ ≤ μ.variation S₁ᶜ + ν.variation S₂ᶜ :=
        add_le_add (measure_mono (compl_subset_compl.mpr subset_union_left))
          (measure_mono (compl_subset_compl.mpr subset_union_right))
    _ = 0 := by
        rw [← SignedMeasure.totalVariation_eq_variation,
          ← SignedMeasure.totalVariation_eq_variation, hS₁, hS₂, add_zero]

theorem IsPurelyAtomicSignedMeasure.sub {μ ν : SignedMeasure α}
    (hμ : IsPurelyAtomicSignedMeasure μ) (hν : IsPurelyAtomicSignedMeasure ν) :
    IsPurelyAtomicSignedMeasure (μ - ν) := by rw [sub_eq_add_neg]; exact hμ.add hν.neg

theorem IsPurelyAtomicSignedMeasure.smul {μ : SignedMeasure α} (c : ℝ)
    (h : IsPurelyAtomicSignedMeasure μ) : IsPurelyAtomicSignedMeasure (c • μ) := by
  rcases h with ⟨S, hSc, hS⟩
  refine ⟨S, hSc, ?_⟩
  rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul, smul_apply,
    ← SignedMeasure.totalVariation_eq_variation, hS, smul_zero]

private lemma jordan_part_singleton_eq_zero {ρ₁ ρ₂ : Measure α}
    [IsFiniteMeasure ρ₂] {x : α} (hsub : ρ₁.real {x} - ρ₂.real {x} = 0) (h1 : ρ₁ {x} = 0) :
    ρ₂ {x} = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by simpa [measureReal_def, h1] using hsub.symm)

theorem isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation
    [MeasurableSingletonClass α] (μ : SignedMeasure α) :
    IsDiffuseSignedMeasure μ ↔ NullSingletonClass μ.totalVariation := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h x ↦ ?_⟩
  · obtain ⟨S, _, hSpos, hSneg⟩ := μ.toJordanDecomposition.mutuallySingular
    have hμx := μ.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton x)
    rw [h x] at hμx
    by_cases hx : x ∈ S
    · have hp0 : μ.toJordanDecomposition.posPart {x} = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono (singleton_subset_iff.mpr hx)).trans hSpos.le)
      simp [SignedMeasure.totalVariation, hp0, jordan_part_singleton_eq_zero hμx.symm hp0]
    · have hn0 : μ.toJordanDecomposition.negPart {x} = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono (singleton_subset_iff.mpr hx)).trans hSneg.le)
      have hp0 := jordan_part_singleton_eq_zero (by simpa using neg_eq_zero.mpr hμx.symm) hn0
      simp [SignedMeasure.totalVariation, hp0, hn0]
  · have hle := μ.norm_le_totalVariation {x}
    rw [measureReal_def, h.measure_singleton x, ENNReal.toReal_zero] at hle
    exact norm_le_zero_iff.mp hle

theorem isDiffuseSignedMeasure_of_absolutelyContinuous {μ : SignedMeasure α} {ν : Measure α}
    [NullSingletonClass ν] (h : μ ≪ᵥ ν.toENNRealVectorMeasure) :
    IsDiffuseSignedMeasure μ := fun x ↦ by
  by_cases hx : MeasurableSet ({x} : Set α)
  · exact h (by simp [hx])
  · exact VectorMeasure.not_measurable μ hx

theorem eq_zero_of_isDiffuseSignedMeasure_of_isPurelyAtomicSignedMeasure
    [MeasurableSingletonClass α] {μ : SignedMeasure α}
    (hd : IsDiffuseSignedMeasure μ) (ha : IsPurelyAtomicSignedMeasure μ) : μ = 0 := by
  have hnull : NullSingletonClass μ.totalVariation :=
    (isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation μ).mp hd
  rcases ha with ⟨S, hSc, hS⟩
  have htot : μ.totalVariation Set.univ = 0 := nonpos_iff_eq_zero.mp <| by
    calc μ.totalVariation Set.univ ≤ μ.totalVariation S + μ.totalVariation Sᶜ := by
          rw [← union_compl_self S]; exact measure_union_le S Sᶜ
      _ = 0 := by rw [hSc.measure_zero, hS, add_zero]
  exact SignedMeasure.radonNorm_eq_zero_iff.mp <| by
    simp [SignedMeasure.radonNorm_def, measureReal_def, htot]

namespace SignedMeasure

/-- Purely atomic part of a signed measure via `Measure.atomicPart` on its Jordan parts. -/
def atomicPart (μ : SignedMeasure α) : SignedMeasure α :=
  μ.toJordanDecomposition.posPart.atomicPart.toSignedMeasure -
    μ.toJordanDecomposition.negPart.atomicPart.toSignedMeasure

/-- Diffuse part of a signed measure via `Measure.diffusePart` on its Jordan parts. -/
def diffusePart (μ : SignedMeasure α) : SignedMeasure α :=
  μ.toJordanDecomposition.posPart.diffusePart.toSignedMeasure -
    μ.toJordanDecomposition.negPart.diffusePart.toSignedMeasure

/-- Singular continuous part of `μ` relative to `ν`, i.e., `(μ.singularPart ν).diffusePart`. -/
def singularContinuousPart (μ : SignedMeasure α) (ν : Measure α) : SignedMeasure α :=
  (μ.singularPart ν).diffusePart

theorem atomicPart_def (μ : SignedMeasure α) :
    μ.atomicPart = μ.toJordanDecomposition.posPart.atomicPart.toSignedMeasure -
      μ.toJordanDecomposition.negPart.atomicPart.toSignedMeasure := rfl

theorem diffusePart_def (μ : SignedMeasure α) :
    μ.diffusePart = μ.toJordanDecomposition.posPart.diffusePart.toSignedMeasure -
      μ.toJordanDecomposition.negPart.diffusePart.toSignedMeasure := rfl

theorem singularContinuousPart_def (μ : SignedMeasure α) (ν : Measure α) :
    μ.singularContinuousPart ν = (μ.singularPart ν).diffusePart := rfl

private theorem toJordanDecomposition_atomicPart (μ : SignedMeasure α) :
    μ.atomicPart.toJordanDecomposition =
      ⟨μ.toJordanDecomposition.posPart.atomicPart, μ.toJordanDecomposition.negPart.atomicPart,
        μ.toJordanDecomposition.mutuallySingular.mono
          (Measure.atomicPart_le _) (Measure.atomicPart_le _)⟩ := toJordanDecomposition_eq rfl

private theorem toJordanDecomposition_diffusePart (μ : SignedMeasure α) :
    μ.diffusePart.toJordanDecomposition =
      ⟨μ.toJordanDecomposition.posPart.diffusePart, μ.toJordanDecomposition.negPart.diffusePart,
        μ.toJordanDecomposition.mutuallySingular.mono
          (Measure.diffusePart_le _) (Measure.diffusePart_le _)⟩ := toJordanDecomposition_eq rfl

theorem totalVariation_atomicPart_le (μ : SignedMeasure α) :
    μ.atomicPart.totalVariation ≤ μ.totalVariation := by
  rw [totalVariation, totalVariation, toJordanDecomposition_atomicPart]
  exact add_le_add (Measure.atomicPart_le _) (Measure.atomicPart_le _)

theorem totalVariation_diffusePart_le (μ : SignedMeasure α) :
    μ.diffusePart.totalVariation ≤ μ.totalVariation := by
  rw [totalVariation, totalVariation, toJordanDecomposition_diffusePart]
  exact add_le_add (Measure.diffusePart_le _) (Measure.diffusePart_le _)

theorem isDiffuseSignedMeasure_diffusePart (μ : SignedMeasure α) :
    IsDiffuseSignedMeasure μ.diffusePart := fun x ↦ by
  by_cases hx : MeasurableSet ({x} : Set α)
  · have h0 (ρ : Measure α) : ρ.diffusePart {x} = 0 := by
      rw [Measure.diffusePart_apply _ _ hx]
      by_cases hρ : ρ {x} = 0
      · exact measure_mono_null inter_subset_left hρ
      · simp [hρ]
    rw [diffusePart_def, sub_apply, Measure.toSignedMeasure_apply_measurable hx,
      Measure.toSignedMeasure_apply_measurable hx, measureReal_def, measureReal_def, h0, h0,
      ENNReal.toReal_zero, sub_self]
  · exact VectorMeasure.not_measurable _ hx

theorem isPurelyAtomicSignedMeasure_atomicPart [MeasurableSingletonClass α] (μ : SignedMeasure α) :
    IsPurelyAtomicSignedMeasure μ.atomicPart := by
  set j := μ.toJordanDecomposition
  refine ⟨Measure.positiveSingletons j.posPart ∪ Measure.positiveSingletons j.negPart,
    (Measure.countable_positiveSingletons j.posPart).union
      (Measure.countable_positiveSingletons j.negPart), ?_⟩
  rw [totalVariation, toJordanDecomposition_atomicPart, add_apply,
    measure_mono_null (compl_subset_compl.mpr subset_union_left) (Measure.atomicPart_apply_compl _),
    measure_mono_null (compl_subset_compl.mpr subset_union_right)
      (Measure.atomicPart_apply_compl _), add_zero]

theorem mutuallySingular_atomicPart_diffusePart [MeasurableSingletonClass α]
    (μ : SignedMeasure α) : μ.atomicPart ⟂ᵥ μ.diffusePart := by
  rw [mutuallySingular_iff]
  rcases isPurelyAtomicSignedMeasure_atomicPart μ with ⟨S, hSc, hS⟩
  have hnull : NullSingletonClass μ.diffusePart.totalVariation :=
    (isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation _).mp
      (isDiffuseSignedMeasure_diffusePart μ)
  exact ⟨Sᶜ, hSc.measurableSet.compl, hS, by simp [hSc.measure_zero]⟩

/-- Canonical atomic–diffuse decomposition: `μ.atomicPart + μ.diffusePart = μ`. -/
theorem atomicPart_add_diffusePart [MeasurableSingletonClass α] (μ : SignedMeasure α) :
    μ.atomicPart + μ.diffusePart = μ := by
  ext s hs
  simp only [add_apply, sub_apply, atomicPart_def, diffusePart_def,
    Measure.toSignedMeasure_apply_measurable hs]
  have hadd (ρ : Measure α) [IsFiniteMeasure ρ] :
      ρ.atomicPart.real s + ρ.diffusePart.real s = ρ.real s := by
    rw [← measureReal_add_apply, Measure.atomicPart_add_diffusePart]
  rw [apply_eq_posPart_real_sub_negPart_real μ hs]
  linarith [hadd μ.toJordanDecomposition.posPart, hadd μ.toJordanDecomposition.negPart]

/-- Uniqueness of the atomic–diffuse decomposition. -/
theorem eq_atomicPart_and_diffusePart [MeasurableSingletonClass α]
    {μ μₐ μd : SignedMeasure α} (hsum : μₐ + μd = μ)
    (ha : IsPurelyAtomicSignedMeasure μₐ) (hd : IsDiffuseSignedMeasure μd) :
    μₐ = μ.atomicPart ∧ μd = μ.diffusePart := by
  have hdiff : μₐ - μ.atomicPart = μ.diffusePart - μd := by
    calc μₐ - μ.atomicPart = (μ.atomicPart + μ.diffusePart - μd) - μ.atomicPart := by
          rw [atomicPart_add_diffusePart, ← hsum, add_sub_cancel_right]
      _ = μ.diffusePart - μd := by abel
  have h0 : μₐ - μ.atomicPart = 0 :=
    eq_zero_of_isDiffuseSignedMeasure_of_isPurelyAtomicSignedMeasure
      (hdiff ▸ (isDiffuseSignedMeasure_diffusePart μ).sub hd)
      (ha.sub (isPurelyAtomicSignedMeasure_atomicPart μ))
  exact ⟨sub_eq_zero.mp h0, (sub_eq_zero.mp (h0 ▸ hdiff).symm).symm⟩

theorem isPurelyAtomicSignedMeasure_iff_diffusePart_eq_zero [MeasurableSingletonClass α]
    (μ : SignedMeasure α) : IsPurelyAtomicSignedMeasure μ ↔ μ.diffusePart = 0 := by
  refine ⟨fun h ↦ ((eq_atomicPart_and_diffusePart (add_zero μ) h
    isDiffuseSignedMeasure_zero).2).symm, fun h ↦ ?_⟩
  have htot := atomicPart_add_diffusePart μ; rw [h, add_zero] at htot
  exact htot ▸ isPurelyAtomicSignedMeasure_atomicPart μ

theorem isDiffuseSignedMeasure_iff_atomicPart_eq_zero [MeasurableSingletonClass α]
    (μ : SignedMeasure α) : IsDiffuseSignedMeasure μ ↔ μ.atomicPart = 0 := by
  refine ⟨fun h ↦ ((eq_atomicPart_and_diffusePart (zero_add μ) isPurelyAtomicSignedMeasure_zero
    h).1).symm, fun h ↦ ?_⟩
  have htot := atomicPart_add_diffusePart μ; rw [h, zero_add] at htot
  exact htot ▸ isDiffuseSignedMeasure_diffusePart μ

private theorem measure_atomicPart_singularPart_eq [MeasurableSingletonClass α]
    (ρ ν : Measure α) [IsFiniteMeasure ρ] [ρ.HaveLebesgueDecomposition ν] [NullSingletonClass ν] :
    (ρ.singularPart ν).atomicPart = ρ.atomicPart := by
  have hsing_eq (x : α) : (ρ.singularPart ν) {x} = ρ {x} := by
    conv_rhs => rw [Measure.haveLebesgueDecomposition_add ρ ν]
    rw [add_apply, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure, add_zero]
  have hps : Measure.positiveSingletons (ρ.singularPart ν) = Measure.positiveSingletons ρ := by
    ext x; simp [hsing_eq]
  ext s hs
  rw [Measure.atomicPart_apply _ _ hs, Measure.atomicPart_apply _ _ hs, hps]
  have hc : (s ∩ Measure.positiveSingletons ρ).Countable :=
    (Measure.countable_positiveSingletons ρ).mono inter_subset_right
  have hwd : (ν.withDensity (ρ.rnDeriv ν)) (s ∩ Measure.positiveSingletons ρ) = 0 :=
    withDensity_absolutelyContinuous ν _ (hc.measure_zero ν)
  have hdec := congrArg (fun m : Measure α ↦ m (s ∩ Measure.positiveSingletons ρ))
    (Measure.haveLebesgueDecomposition_add ρ ν)
  rw [hdec, add_apply, hwd, add_zero]

theorem atomicPart_singularPart_eq [MeasurableSingletonClass α] (μ : SignedMeasure α)
    (ν : Measure α) [μ.HaveLebesgueDecomposition ν] [NullSingletonClass ν] :
    (μ.singularPart ν).atomicPart = μ.atomicPart := by
  have hjd : (μ.singularPart ν).toJordanDecomposition =
      ⟨μ.toJordanDecomposition.posPart.singularPart ν,
        μ.toJordanDecomposition.negPart.singularPart ν, singularPart_mutuallySingular μ ν⟩ :=
    toJordanDecomposition_eq rfl
  simp only [atomicPart_def, hjd, measure_atomicPart_singularPart_eq]

/-- **Three-part Lebesgue–atomic decomposition.** When `ν` vanishes on singletons,
`μ.acPart ν + μ.singularContinuousPart ν + μ.atomicPart = μ`. -/
theorem acPart_add_singularContinuousPart_add_atomicPart [MeasurableSingletonClass α]
    (μ : SignedMeasure α) (ν : Measure α) [μ.HaveLebesgueDecomposition ν] [NullSingletonClass ν] :
    μ.acPart ν + μ.singularContinuousPart ν + μ.atomicPart = μ := by
  rw [singularContinuousPart_def, ← atomicPart_singularPart_eq μ ν, add_assoc,
    add_comm (μ.singularPart ν).diffusePart, atomicPart_add_diffusePart, acPart_add_singularPart]

theorem singularContinuousPart_mutuallySingular_nu (μ : SignedMeasure α) (ν : Measure α) :
    μ.singularContinuousPart ν ⟂ᵥ ν.toENNRealVectorMeasure := by
  rw [mutuallySingular_ennreal_iff, VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
  exact (totalVariation_singularPart_ms μ ν).mono (totalVariation_diffusePart_le _) le_rfl

theorem acPart_mutuallySingular_singularContinuousPart (μ : SignedMeasure α) (ν : Measure α) :
    μ.acPart ν ⟂ᵥ μ.singularContinuousPart ν := by
  rw [mutuallySingular_iff]
  have hsc := singularContinuousPart_mutuallySingular_nu μ ν
  rw [mutuallySingular_ennreal_iff, VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hsc
  exact hsc.symm.mono_ac (totalVariation_acPart_ac μ ν) Measure.AbsolutelyContinuous.rfl

theorem acPart_mutuallySingular_atomicPart [MeasurableSingletonClass α]
    (μ : SignedMeasure α) (ν : Measure α) [NullSingletonClass ν] :
    μ.acPart ν ⟂ᵥ μ.atomicPart := by
  rw [mutuallySingular_iff]
  rcases isPurelyAtomicSignedMeasure_atomicPart μ with ⟨S, hSc, hS⟩
  have ha : μ.atomicPart.totalVariation ⟂ₘ ν :=
    ⟨Sᶜ, hSc.measurableSet.compl, hS, by simpa using hSc.measure_zero ν⟩
  exact ha.symm.mono_ac (totalVariation_acPart_ac μ ν) Measure.AbsolutelyContinuous.rfl

theorem singularContinuousPart_mutuallySingular_atomicPart [MeasurableSingletonClass α]
    (μ : SignedMeasure α) (ν : Measure α) [μ.HaveLebesgueDecomposition ν] [NullSingletonClass ν] :
    μ.singularContinuousPart ν ⟂ᵥ μ.atomicPart := by
  rw [singularContinuousPart_def, ← atomicPart_singularPart_eq μ ν]
  exact (mutuallySingular_atomicPart_diffusePart (μ.singularPart ν)).symm

/-- Uniqueness of the three-part Lebesgue–atomic decomposition for σ-finite null-singleton `ν`. -/
theorem eq_three_part_of_lebesgue_atomic [MeasurableSingletonClass α] {ν : Measure α}
    [SigmaFinite ν] [NullSingletonClass ν] {μ μac μsc μa : SignedMeasure α}
    (hsum : μac + μsc + μa = μ) (hac : μac ≪ᵥ ν.toENNRealVectorMeasure)
    (hsc_sing : μsc ⟂ᵥ ν.toENNRealVectorMeasure) (hsc_diff : IsDiffuseSignedMeasure μsc)
    (ha : IsPurelyAtomicSignedMeasure μa) :
    μac = μ.acPart ν ∧ μsc = μ.singularContinuousPart ν ∧ μa = μ.atomicPart := by
  rcases ha with ⟨S, hSc, hS⟩
  have ha_sing : μa ⟂ᵥ ν.toENNRealVectorMeasure := by
    rw [mutuallySingular_ennreal_iff, VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    exact ⟨Sᶜ, hSc.measurableSet.compl, hS, by simpa using hSc.measure_zero ν⟩
  have hsing_eq : μsc + μa = μ.singularPart ν :=
    eq_singularPart (μsc + μa) (μac.rnDeriv ν) (hsc_sing.add_left ha_sing) (by
      rw [(absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq μac ν).mp hac, ← hsum]; abel)
  have hpair := eq_atomicPart_and_diffusePart (add_comm μa μsc ▸ hsing_eq) ⟨S, hSc, hS⟩ hsc_diff
  have hac_eq : μac = μ.acPart ν := add_right_cancel (b := μ.singularPart ν) <| by
    rw [acPart_add_singularPart, ← hsing_eq, ← add_assoc, hsum]
  exact ⟨hac_eq, hpair.2, hpair.1.trans (atomicPart_singularPart_eq μ ν)⟩

end SignedMeasure

/-- Nonzero diffuse non-atomic witness on `ℝ`: Lebesgue measure restricted to `(0, 1)`. -/
theorem exists_isDiffuseSignedMeasure_not_atomic_real :
    ∃ μ : SignedMeasure ℝ,
      IsDiffuseSignedMeasure μ ∧ ¬IsPurelyAtomicSignedMeasure μ ∧ μ ≠ 0 := by
  let μ : SignedMeasure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).toSignedMeasure
  have hdiff : IsDiffuseSignedMeasure μ := fun x ↦ by
    simp [μ, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x), measureReal_def]
  have hne : μ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun ν : SignedMeasure ℝ ↦ ν Set.univ) h0
    simp [μ, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def,
      Real.volume_Ioo] at hval
  exact ⟨μ, hdiff, fun ha ↦ hne (eq_zero_of_isDiffuseSignedMeasure_of_isPurelyAtomicSignedMeasure
    hdiff ha), hne⟩

/-- Non-diffuse purely atomic witness on `ℝ`: `δ₀`. -/
theorem not_isDiffuseSignedMeasure_dirac_real :
    ¬IsDiffuseSignedMeasure (Measure.dirac (0 : ℝ)).toSignedMeasure := fun h ↦ by
  have h0 := h 0
  simp [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton (0 : ℝ)),
    measureReal_def] at h0

/-- Nontrivial witness for three-part decomposition on `ℝ × ℝ`: `volume(· ∩ (0, 1)) × δ₀`. -/
theorem exists_nontrivial_singularContinuousPart_real_prod :
    ∃ μ : SignedMeasure (ℝ × ℝ),
      IsDiffuseSignedMeasure μ ∧ μ.acPart volume = 0 ∧
        μ.atomicPart = 0 ∧ μ.singularContinuousPart volume = μ ∧ μ ≠ 0 := by
  let g : ℝ → ℝ × ℝ := fun x ↦ (x, 0)
  have hg : Measurable g := measurable_id.prodMk measurable_const
  let ρ : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0 : ℝ) 1)).map g
  have hfin : IsFiniteMeasure ρ := by dsimp [ρ]; exact Measure.isFiniteMeasure_map _ g
  let μ : SignedMeasure (ℝ × ℝ) := ρ.toSignedMeasure
  have hdiff : IsDiffuseSignedMeasure μ := fun ⟨x, y⟩ ↦ by
    have hρ0 : ρ {(x, y)} = 0 := by
      rw [show ρ = (volume.restrict (Ioo (0 : ℝ) 1)).map g from rfl,
        Measure.map_apply hg (measurableSet_singleton _)]
      refine measure_mono_null (t := {x}) (fun t ht ↦ ?_)
        (Measure.restrict_le_self.absolutelyContinuous Real.volume_singleton)
      simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, g] at ht
      exact mem_singleton_iff.mpr ht.1
    simp [μ, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
      measureReal_def, hρ0]
  have ha0 : μ.atomicPart = 0 :=
    (SignedMeasure.isDiffuseSignedMeasure_iff_atomicPart_eq_zero μ).mp hdiff
  have hms : μ ⟂ᵥ (volume : Measure (ℝ × ℝ)).toENNRealVectorMeasure := by
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
      SignedMeasure.totalVariation_eq_variation]
    have hm : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ)) :=
      MeasurableSet.univ.prod (measurableSet_singleton 0)
    refine ⟨((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ))ᶜ, hm.compl, ?_, ?_⟩
    · have hρc : ρ ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ))ᶜ = 0 := by
        rw [show ρ = (volume.restrict (Ioo (0 : ℝ) 1)).map g from rfl,
          Measure.map_apply hg hm.compl,
          show g ⁻¹' ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ))ᶜ = ∅ by ext; simp [g],
          measure_empty]
      simp [μ, Measure.variation_toSignedMeasure, hρc]
    · rw [compl_compl, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hac0 : μ.acPart volume = 0 := by
    have h := SignedMeasure.acPart_add_singularPart μ volume
    rw [← SignedMeasure.eq_singularPart μ 0 hms (by simp)] at h; exact add_eq_right.mp h
  have hsc : μ.singularContinuousPart volume = μ := by
    have hns : NullSingletonClass (volume : Measure (ℝ × ℝ)) := ⟨fun ⟨x, y⟩ ↦ by
      rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_singleton, zero_mul]⟩
    simpa [hac0, ha0] using SignedMeasure.acPart_add_singularContinuousPart_add_atomicPart μ volume
  have hne : μ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun ν : SignedMeasure (ℝ × ℝ) ↦ ν Set.univ) h0
    have hρu : ρ Set.univ = 1 := by
      rw [show ρ = (volume.restrict (Ioo (0 : ℝ) 1)).map g from rfl,
        Measure.map_apply hg MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
        Real.volume_Ioo]; norm_num
    simp [μ, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def, hρu]
      at hval
  exact ⟨μ, hdiff, hac0, ha0, hsc, hne⟩

end AtomicDiffuse

/-! ### 5. Stationarity of total-variation-continuous weighted Dirac paths -/

section DiracStationarity

variable {α : Type*} [MeasurableSpace α]

namespace SignedMeasure

/-- Weighted Dirac signed measure `c • δ_x`. -/
def weightedDirac (c : ℝ) (x : α) : SignedMeasure α := c • (Measure.dirac x).toSignedMeasure

@[simp] theorem weightedDirac_zero (x : α) : weightedDirac (0 : ℝ) x = 0 := by simp [weightedDirac]

@[simp] theorem weightedDirac_neg (c : ℝ) (x : α) : weightedDirac (-c) x = -weightedDirac c x := by
  simp [weightedDirac]

@[simp] theorem weightedDirac_smul (a c : ℝ) (x : α) :
    weightedDirac (a * c) x = a • weightedDirac c x := by simp [weightedDirac, smul_smul]

theorem weightedDirac_apply (c : ℝ) (x : α) {s : Set α} (hs : MeasurableSet s) :
    weightedDirac c x s = c * s.indicator (1 : α → ℝ) x := by
  rw [weightedDirac, smul_apply, Measure.toSignedMeasure_apply_measurable hs,
    measureReal_def, Measure.dirac_apply' x hs, smul_eq_mul]
  by_cases hx : x ∈ s <;> simp [hx]

@[simp] theorem weightedDirac_apply_singleton [MeasurableSingletonClass α] (c : ℝ) (x : α) :
    weightedDirac c x {x} = c := by rw [weightedDirac_apply c x (measurableSet_singleton x)]; simp

@[simp] theorem radonNorm_weightedDirac (c : ℝ) (x : α) : (weightedDirac c x).radonNorm = |c| := by
  rw [weightedDirac, radonNorm_smul, radonNorm_def, totalVariation_eq_variation,
    Measure.variation_toSignedMeasure, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]

theorem radonNorm_weightedDirac_sub_self (a b : ℝ) (x : α) :
    (weightedDirac a x - weightedDirac b x).radonNorm = |a - b| := by
  rw [show weightedDirac a x - weightedDirac b x = weightedDirac (a - b) x by
    simp [weightedDirac, sub_smul], radonNorm_weightedDirac]

theorem radonNorm_weightedDirac_sub_of_ne [MeasurableSingletonClass α]
    (a b : ℝ) {x y : α} (hxy : x ≠ y) :
    (weightedDirac a x - weightedDirac b y).radonNorm = |a| + |b| := by
  have hms : weightedDirac a x ⟂ᵥ -weightedDirac b y := by
    rw [mutuallySingular_iff]
    refine ⟨{y}, measurableSet_singleton y, ?_, ?_⟩
    · rw [totalVariation_eq_variation, weightedDirac, VectorMeasure.variation_smul,
        Measure.variation_toSignedMeasure, smul_apply,
        Measure.dirac_apply' x (measurableSet_singleton y)]; simp [hxy]
    · rw [totalVariation_neg, totalVariation_eq_variation, weightedDirac,
        VectorMeasure.variation_smul, Measure.variation_toSignedMeasure, smul_apply]; simp
  rw [sub_eq_add_neg, radonNorm_add_of_mutuallySingular hms, radonNorm_weightedDirac,
    radonNorm_neg, radonNorm_weightedDirac]

/-- Exact total-variation norm of a difference of two weighted Dirac measures. -/
theorem radonNorm_weightedDirac_sub [MeasurableSingletonClass α] [DecidableEq α]
    (a b : ℝ) (x y : α) :
    (weightedDirac a x - weightedDirac b y).radonNorm =
      if x = y then |a - b| else |a| + |b| := by
  split_ifs with hxy
  · exact hxy ▸ radonNorm_weightedDirac_sub_self a b x
  · exact radonNorm_weightedDirac_sub_of_ne a b hxy

end SignedMeasure

/-- Continuity of `μ : ℝ → SignedMeasure α` in the `radonNorm` topology on `s : Set ℝ`. -/
def IsRadonContinuousOn (μ : ℝ → SignedMeasure α) (s : Set ℝ) : Prop :=
  ∀ t₀ ∈ s, Tendsto (fun t ↦ (μ t - μ t₀).radonNorm) (𝓝[s] t₀) (𝓝 0)

theorem isRadonContinuousOn_iff (μ : ℝ → SignedMeasure α) (s : Set ℝ) :
    IsRadonContinuousOn μ s ↔
      ∀ t₀ ∈ s, ∀ ε > 0, ∃ δ > 0, ∀ t ∈ s, |t - t₀| < δ → (μ t - μ t₀).radonNorm < ε := by
  refine forall₂_congr fun t₀ _ ↦ ?_; rw [Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t _ ↦ imp_congr_right fun _ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (SignedMeasure.radonNorm_nonneg _)]

/-- **Stationarity Lemma.** A nonvanishing weighted Dirac path `t ↦ w(t) δ_{X(t)}` on `(a, b)`
is continuous in total variation norm iff `w` is continuous on `(a, b)` and `X` is constant. -/
theorem isRadonContinuousOn_weightedDirac_iff [MeasurableSingletonClass α]
    {a b : ℝ} (w : ℝ → ℝ) (X : ℝ → α) (hw : ∀ t ∈ Ioo a b, w t ≠ 0) :
    IsRadonContinuousOn (fun t ↦ SignedMeasure.weightedDirac (w t) (X t)) (Ioo a b) ↔
      ContinuousOn w (Ioo a b) ∧ ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, X s = X t := by
  refine ⟨fun hcont ↦ ?_, fun ⟨hwc, hconst⟩ ↦ ?_⟩
  · have hloc : ∀ t₀ ∈ Ioo a b, ∃ δ > 0, ∀ t ∈ Ioo a b, |t - t₀| < δ → X t = X t₀ := by
      intro t₀ ht₀
      obtain ⟨δ, hδ, hstep⟩ :=
        (isRadonContinuousOn_iff _ _).mp hcont t₀ ht₀ |w t₀| (abs_pos.mpr (hw t₀ ht₀))
      refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
      by_contra hne
      have hlt := hstep t ht hdist
      rw [SignedMeasure.radonNorm_weightedDirac_sub_of_ne _ _ hne] at hlt
      linarith [abs_nonneg (w t)]
    have hconst : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, X s = X t := by
      intro s hs
      let S : Set (Ioo a b) := {t | X t = X s}
      have hSo : IsOpen S := isOpen_iff_mem_nhds.mpr fun t (ht : X t = X s) ↦ by
        obtain ⟨δ, hδ, hδX⟩ := hloc t t.property
        exact mem_nhds_iff.mpr ⟨Subtype.val ⁻¹' Metric.ball (t : ℝ) δ, fun u hu ↦
          (hδX u u.property (Real.dist_eq (u : ℝ) (t : ℝ) ▸ Metric.mem_ball.mp hu)).trans ht,
          Metric.isOpen_ball.preimage continuous_subtypeVal, by simp [Metric.mem_ball, hδ]⟩
      have hSco : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun t (ht : X t ≠ X s) ↦ by
        obtain ⟨δ, hδ, hδX⟩ := hloc t t.property
        exact mem_nhds_iff.mpr ⟨Subtype.val ⁻¹' Metric.ball (t : ℝ) δ, fun u hu heq ↦
          ht ((hδX u u.property (Real.dist_eq (u : ℝ)
            (t : ℝ) ▸ Metric.mem_ball.mp hu)).symm.trans heq),
          Metric.isOpen_ball.preimage continuous_subtypeVal, by simp [Metric.mem_ball, hδ]⟩
      have hpc : PreconnectedSpace (Ioo a b) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      have hall : S = univ := (isClopen_iff.mp ⟨isOpen_compl_iff.mp hSco, hSo⟩).resolve_left
        (show S ≠ ∅ from Set.Nonempty.ne_empty ⟨⟨s, hs⟩, rfl⟩)
      exact fun t ht ↦ by have hmem : (⟨t, ht⟩ : Ioo a b) ∈ S := hall ▸ mem_univ _; exact hmem.symm
    refine ⟨fun t₀ ht₀ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_, hconst⟩
    obtain ⟨δ, hδ, hstep⟩ := (isRadonContinuousOn_iff _ _).mp hcont t₀ ht₀ ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have hlt := hstep t ht (by simpa [Real.dist_eq] using hdist)
    rw [hconst t ht t₀ ht₀, SignedMeasure.radonNorm_weightedDirac_sub_self] at hlt
    simpa [Real.dist_eq] using hlt
  · rw [isRadonContinuousOn_iff]; intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, hstep⟩ := Metric.continuousWithinAt_iff.mp (hwc t₀ ht₀) ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rw [hconst t ht t₀ ht₀, SignedMeasure.radonNorm_weightedDirac_sub_self]
    simpa [Real.dist_eq] using hstep ht (by simpa [Real.dist_eq] using hdist)

/-- Consequently, for any normed-space-valued path `X : ℝ → E`, `deriv X t = 0` on `(a, b)`. -/
theorem deriv_eq_zero_of_isRadonContinuousOn_weightedDirac {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {a b : ℝ} {w : ℝ → ℝ} {X : ℝ → E}
    (hcont : IsRadonContinuousOn (fun t ↦ SignedMeasure.weightedDirac (w t) (X t)) (Ioo a b))
    (hw : ∀ t ∈ Ioo a b, w t ≠ 0) {t : ℝ} (ht : t ∈ Ioo a b) : deriv X t = 0 := by
  have hconst := ((isRadonContinuousOn_weightedDirac_iff w X hw).mp hcont).2
  have hev : X =ᶠ[𝓝 t] fun _ ↦ X t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hconst s hs t ht
  rw [hev.deriv_eq, deriv_const]

/-- Moving-Dirac non-example: `t ↦ δ_t` fails total-variation continuity on `(a, b)`. -/
theorem not_isRadonContinuousOn_weightedDirac_id {a b : ℝ} (hab : a < b) :
    ¬IsRadonContinuousOn (fun t : ℝ ↦ SignedMeasure.weightedDirac 1 t) (Ioo a b) := fun h ↦ by
  have hc := ((isRadonContinuousOn_weightedDirac_iff (fun _ ↦ (1 : ℝ)) id
    (fun _ _ ↦ one_ne_zero)).mp h).2
  have heq : a + (b - a) / 3 = a + 2 * (b - a) / 3 :=
    hc _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩
  linarith

end DiracStationarity

/-! ### 6. Distributional derivatives in `X*` and the `BV`–`M` hierarchy on `ℝ` -/

section DistributionalHierarchy

/-- `φ : ℝ → ℝ` is smooth (`C^∞`) with compact support inside `Ω : Set ℝ`. -/
def IsSmoothCompactSupportOn (φ : ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

@[simp, grind =] theorem isSmoothCompactSupportOn_iff (φ : ℝ → ℝ) (Ω : Set ℝ) :
    IsSmoothCompactSupportOn φ Ω ↔ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω := Iff.rfl

theorem IsSmoothCompactSupportOn.zero (Ω : Set ℝ) : IsSmoothCompactSupportOn 0 Ω :=
  ⟨contDiff_zero_fun, HasCompactSupport.zero, by simp⟩

theorem IsSmoothCompactSupportOn.neg {φ : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsSmoothCompactSupportOn φ Ω) : IsSmoothCompactSupportOn (-φ) Ω :=
  ⟨h.1.neg, h.2.1.neg, (tsupport_neg φ).subset.trans h.2.2⟩

theorem IsSmoothCompactSupportOn.add {φ ψ : ℝ → ℝ} {Ω : Set ℝ}
    (hφ : IsSmoothCompactSupportOn φ Ω) (hψ : IsSmoothCompactSupportOn ψ Ω) :
    IsSmoothCompactSupportOn (φ + ψ) Ω :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

theorem IsSmoothCompactSupportOn.smul {φ : ℝ → ℝ} {Ω : Set ℝ} (c : ℝ)
    (hφ : IsSmoothCompactSupportOn φ Ω) : IsSmoothCompactSupportOn (c • φ) Ω :=
  ⟨contDiff_const.smul hφ.1, hφ.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ ↦ c) φ).trans hφ.2.2⟩

theorem IsSmoothCompactSupportOn.deriv {φ : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsSmoothCompactSupportOn φ Ω) : IsSmoothCompactSupportOn (deriv φ) Ω :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2, h.2.1.deriv, (tsupport_deriv_subset (f := φ)).trans h.2.2⟩

/-- Bump existence: on `(a, b)`, there exists `φ ∈ C_c^∞(a, b)` nonnegative with `∫ φ = 1`. -/
theorem exists_isSmoothCompactSupportOn_Ioo_integral_eq_one {a b : ℝ} (hab : a < b) :
    ∃ φ : ℝ → ℝ, IsSmoothCompactSupportOn φ (Ioo a b) ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x = 1 := by
  obtain ⟨φ, hsupp, hnn, hint⟩ := TestFunction.exists_nonneg_integral_eq_one (μ := volume)
    (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (n := ⊤) isOpen_Ioo (nonempty_Ioo.mpr hab) Subset.rfl
  exact ⟨φ, ⟨φ.contDiff, φ.hasCompactSupport, hsupp⟩, hnn, hint⟩

section XStarDerivative

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `f ∈ X*` has a bounded distributional derivative on `Ω` along `j : (ℝ → ℝ) → X`. -/
def HasBoundedDistributionalDerivOn (f : StrongDual ℝ X) (j : (ℝ → ℝ) → X) (Ω : Set ℝ) : Prop :=
  ∃ C ≥ 0, ∀ φ : ℝ → ℝ, IsSmoothCompactSupportOn φ Ω → |f (j (deriv φ))| ≤ C * ‖j φ‖

/-- `g ∈ X*` is an `X*`-valued distributional derivative of `f ∈ X*` on `Ω` along `j`. -/
def IsDistributionalDerivOn (f : StrongDual ℝ X) (j : (ℝ → ℝ) → X) (Ω : Set ℝ)
    (g : StrongDual ℝ X) : Prop :=
  ∀ φ : ℝ → ℝ, IsSmoothCompactSupportOn φ Ω → g (j φ) = -f (j (deriv φ))

theorem IsDistributionalDerivOn.hasBoundedDistributionalDerivOn {f g : StrongDual ℝ X}
    {j : (ℝ → ℝ) → X} {Ω : Set ℝ} (h : IsDistributionalDerivOn f j Ω g) :
    HasBoundedDistributionalDerivOn f j Ω :=
  ⟨‖g‖, norm_nonneg g, fun φ hφ ↦ by rw [← abs_neg, ← h φ hφ]; exact g.le_opNorm (j φ)⟩

/-- **Uniqueness under dense inclusion.** -/
theorem IsDistributionalDerivOn.unique {f g₁ g₂ : StrongDual ℝ X}
    {j : (ℝ → ℝ) → X} {Ω : Set ℝ}
    (hdense : Dense (j '' {φ | IsSmoothCompactSupportOn φ Ω}))
    (h₁ : IsDistributionalDerivOn f j Ω g₁) (h₂ : IsDistributionalDerivOn f j Ω g₂) :
    g₁ = g₂ := by
  ext x
  have hsub : j '' {φ | IsSmoothCompactSupportOn φ Ω} ⊆ {y : X | g₁ y = g₂ y} := by
    rintro _ ⟨φ, hφ, rfl⟩; simp [h₁ φ hφ, h₂ φ hφ]
  have hcl := (isClosed_eq g₁.continuous g₂.continuous).closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at hcl; exact hcl (mem_univ x)

/-- **Existence and uniqueness under dense linear inclusion.** -/
theorem HasBoundedDistributionalDerivOn.existsUnique
    {f : StrongDual ℝ X} {j : (ℝ → ℝ) → X} {Ω : Set ℝ}
    (hj_add : ∀ φ ψ, IsSmoothCompactSupportOn φ Ω → IsSmoothCompactSupportOn ψ Ω →
      j (φ + ψ) = j φ + j ψ)
    (hj_smul : ∀ (c : ℝ) φ, IsSmoothCompactSupportOn φ Ω → j (c • φ) = c • j φ)
    (hdense : Dense (j '' {φ | IsSmoothCompactSupportOn φ Ω}))
    (hbdd : HasBoundedDistributionalDerivOn f j Ω) :
    ∃! g : StrongDual ℝ X, IsDistributionalDerivOn f j Ω g := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {φ | IsSmoothCompactSupportOn φ Ω}, zero_mem' := IsSmoothCompactSupportOn.zero Ω
      add_mem' := fun hφ hψ ↦ hφ.add hψ, smul_mem' := fun c _ hφ ↦ hφ.smul c }
  let e : S →ₗ[ℝ] X :=
    { toFun := fun φ ↦ j φ.val, map_add' := fun φ ψ ↦ hj_add φ.val ψ.val φ.property ψ.property
      map_smul' := fun c φ ↦ hj_smul c φ.val φ.property }
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ -f (j (deriv φ.val))
      map_add' := fun φ ψ ↦ by
        have hd : deriv (φ.val + ψ.val) = deriv φ.val + deriv ψ.val := funext fun x ↦ deriv_add
          (φ.property.1.differentiable (by simp) x) (ψ.property.1.differentiable (by simp) x)
        rw [Submodule.coe_add, hd, hj_add _ _ φ.property.deriv ψ.property.deriv, map_add]; ring
      map_smul' := fun c φ ↦ by
        have hd : deriv (c • φ.val) = c • deriv φ.val := funext fun x ↦
          deriv_const_smul c (φ.property.1.differentiable (by simp) x)
        rw [Submodule.coe_smul, hd, hj_smul c _ φ.property.deriv, map_smul, RingHom.id_apply,
          smul_eq_mul, smul_eq_mul]; ring }
  have hde : DenseRange e := by
    have hr : Set.range e = j '' {φ | IsSmoothCompactSupportOn φ Ω} := by ext x; simp [e, S]
    rwa [DenseRange, hr]
  rcases hbdd with ⟨C, _, hC⟩
  have hnorm : ∃ K : ℝ, ∀ φ : S, ‖L φ‖ ≤ K * ‖e φ‖ :=
    ⟨C, fun φ ↦ by simpa [L, e] using hC φ.val φ.property⟩
  refine ⟨L.extendOfNorm e, fun φ hφ ↦ by simpa [L, e] using L.extendOfNorm_eq hde hnorm ⟨φ, hφ⟩,
    fun g hg ↦ IsDistributionalDerivOn.unique hdense hg fun φ hφ ↦ by
      simpa [L, e] using L.extendOfNorm_eq hde hnorm ⟨φ, hφ⟩⟩

end XStarDerivative

/-- A real function `u : ℝ → ℝ` has bounded variation on `Ω : Set ℝ`. -/
def MemBVOn (u : ℝ → ℝ) (Ω : Set ℝ) : Prop := BoundedVariationOn u Ω

@[simp, grind =] theorem memBVOn_iff (u : ℝ → ℝ) (Ω : Set ℝ) :
    MemBVOn u Ω ↔ BoundedVariationOn u Ω := Iff.rfl

private theorem exists_monotone_univ_extension {f : ℝ → ℝ} {Ω : Set ℝ} {M : ℝ}
    (hf : MonotoneOn f Ω) (hMnn : 0 ≤ M) (hM : ∀ x ∈ Ω, -M ≤ f x ∧ f x ≤ M) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ x, -M ≤ g x ∧ g x ≤ M) ∧ EqOn g f Ω := by
  let S (x : ℝ) : Set ℝ := insert (-M) (f '' (Ω ∩ Iic x))
  have hSne (x : ℝ) : (S x).Nonempty := ⟨-M, mem_insert _ _⟩
  have hSbd (x : ℝ) : BddAbove (S x) := ⟨M, fun y hy ↦ by
    rcases hy with rfl | ⟨z, hz, rfl⟩; · linarith
    · exact (hM z hz.1).2⟩
  refine ⟨fun x ↦ sSup (S x), fun x y hxy ↦ csSup_le_csSup (hSbd y) (hSne x)
    (insert_subset_insert (image_mono (inter_subset_inter_right Ω (Iic_subset_Iic.mpr hxy)))),
    fun x ↦ ⟨le_csSup (hSbd x) (mem_insert _ _), csSup_le (hSne x) fun y hy ↦ by
      rcases hy with rfl | ⟨z, hz, rfl⟩; · linarith
      · exact (hM z hz.1).2⟩,
    fun x hx ↦ le_antisymm (csSup_le (hSne x) fun y hy ↦ by
      rcases hy with rfl | ⟨z, hz, rfl⟩; · exact (hM x hx).1
      · exact hf hz.1 hx hz.2)
      (le_csSup (hSbd x) (mem_insert_of_mem _ ⟨x, ⟨hx, le_rfl⟩, rfl⟩))⟩

private theorem monotone_boundedVariationOn_univ {g : ℝ → ℝ} {M : ℝ}
    (hg : Monotone g) (hM : ∀ x, -M ≤ g x ∧ g x ≤ M) : BoundedVariationOn g univ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * M)) (iSup_le ?_)
  rintro ⟨n, u, hu, -⟩
  have hsum : ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, (g (u (i + 1)) - g (u i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hg (hu (Nat.le_succ i)))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg (hu (Nat.le_succ i))))]
  rw [hsum, Finset.sum_range_sub (fun i ↦ g (u i)) n]
  exact ENNReal.ofReal_le_ofReal (by linarith [(hM (u n)).2, (hM (u 0)).1])

private theorem boundedVariationOn_sub {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (f - g) s := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (iSup_le ?_)
  rintro ⟨n, u, hu, hus⟩
  calc ∑ i ∈ Finset.range n, edist ((f - g) (u (i + 1))) ((f - g) (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) := Finset.sum_le_sum fun i _ ↦ by
        simp only [Pi.sub_apply, eDist_eq_eNorm_sub, sub_sub_sub_comm]; exact eNorm_sub_le
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

/-- Every function of bounded variation on `Ω : Set ℝ` extends to `BoundedVariationOn · univ`. -/
theorem MemBVOn.exists_boundedVariationOn_univ {u : ℝ → ℝ} {Ω : Set ℝ} (hu : MemBVOn u Ω) :
    ∃ v : ℝ → ℝ, BoundedVariationOn v univ ∧ EqOn v u Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, by simp [BoundedVariationOn, eVariationOn.constant_on], fun _ hx ↦ hx.elim⟩
  let q : ℝ → ℝ := variationOnFromTo u Ω c; let p : ℝ → ℝ := q + u
  let M : ℝ := |u c| + 2 * (eVariationOn u Ω).toReal
  have hMnn : 0 ≤ M := by positivity
  have hq_bd (x : ℝ) : -M ≤ q x ∧ q x ≤ M := by
    have hq := abs_le.mp (variationOnFromTo.abs_le_eVariationOn hu (a := c) (b := x))
    exact ⟨by linarith [abs_nonneg (u c)], by linarith [abs_nonneg (u c)]⟩
  have hp_bd (x : ℝ) (hx : x ∈ Ω) : -M ≤ p x ∧ p x ≤ M := by
    have hux : dist (u x) (u c) ≤ (eVariationOn u Ω).toReal :=
      (dist_edist (u x) (u c)).symm ▸ ENNReal.toReal_mono hu (eVariationOn.edist_le u hx hc)
    rw [Real.dist_eq, abs_le] at hux
    have hq := abs_le.mp (variationOnFromTo.abs_le_eVariationOn hu (a := c) (b := x))
    have huc := abs_le.mp (le_refl |u c|)
    exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  obtain ⟨p', hp'm, hp'bd, hp'eq⟩ := exists_monotone_univ_extension
    (variationOnFromTo.add_self_monotoneOn hu.locallyBoundedVariationOn hc) hMnn hp_bd
  obtain ⟨q', hq'm, hq'bd, hq'eq⟩ := exists_monotone_univ_extension
    (variationOnFromTo.monotoneOn hu.locallyBoundedVariationOn hc) hMnn fun x _ ↦ hq_bd x
  refine ⟨p' - q', boundedVariationOn_sub (monotone_boundedVariationOn_univ hp'm hp'bd)
    (monotone_boundedVariationOn_univ hq'm hq'bd), fun x hx ↦ ?_⟩
  simp only [Pi.sub_apply, hp'eq hx, hq'eq hx, Pi.add_apply, add_sub_cancel_left]

/-- `BV(Ω) ⊂ L^∞(Ω)` for any measurable `Ω : Set ℝ`. -/
theorem MemBVOn.memLp_top {u : ℝ → ℝ} {Ω : Set ℝ}
    (hΩm : MeasurableSet Ω) (hu : MemBVOn u Ω) : MemLp u ⊤ (volume.restrict Ω) := by
  obtain ⟨v, hv, hvu⟩ := hu.exists_boundedVariationOn_univ
  exact hv.memLp_top.ae_eq (ae_restrict_of_forall_mem hΩm fun x hx ↦ hvu hx)

/-- `L^∞(Ω) ⊂ L^p(Ω)` when `volume Ω < ⊤`. -/
theorem memLp_of_memLp_top {u : ℝ → ℝ} {Ω : Set ℝ} (hΩ : volume Ω < ⊤) (p : ℝ≥0∞)
    (hu : MemLp u ⊤ (volume.restrict Ω)) : MemLp u p (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ⟩
  exact hu.mono_exponent le_top

/-- `L^p(Ω) ⊂ L¹(Ω)` for `1 ≤ p` when `volume Ω < ⊤`. -/
theorem integrableOn_of_memLp {u : ℝ → ℝ} {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hu : MemLp u p (volume.restrict Ω)) : IntegrableOn u Ω volume := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ⟩
  exact memLp_one_iff_integrable.mp (hu.mono_exponent hp)

/-- `BV(Ω) ⊂ L¹(Ω)` for any measurable set `Ω : Set ℝ` of finite Lebesgue measure. -/
theorem MemBVOn.integrableOn {u : ℝ → ℝ} {Ω : Set ℝ}
    (hΩm : MeasurableSet Ω) (hΩ : volume Ω < ⊤) (hu : MemBVOn u Ω) : IntegrableOn u Ω volume :=
  integrableOn_of_memLp hΩ le_rfl (memLp_of_memLp_top hΩ 1 (hu.memLp_top hΩm))

/-- Canonical embedding of smooth compactly supported test functions into `C₀(ℝ, ℝ)`. -/
def testToC0 (φ : ℝ → ℝ) : C₀(ℝ, ℝ) := by
  classical
  exact if h : Continuous φ ∧ HasCompactSupport φ then ⟨⟨φ, h.1⟩, h.2.is_zero_at_infty⟩ else 0

theorem testToC0_apply_of_isSmoothCompactSupportOn {φ : ℝ → ℝ} {Ω : Set ℝ}
    (hφ : IsSmoothCompactSupportOn φ Ω) (x : ℝ) : testToC0 φ x = φ x := by
  classical
  have hc : Continuous φ ∧ HasCompactSupport φ := ⟨hφ.1.continuous, hφ.2.1⟩
  simp [testToC0, hc]

/-- Every `u ∈ BV(Ω)` on a finite-measure measurable set admits a distributional derivative
in `C₀(ℝ, ℝ)*` represented by its classical bounded-variation vector measure. -/
theorem MemBVOn.exists_isDistributionalDerivOn_c0 {u : ℝ → ℝ} {Ω : Set ℝ}
    (hΩm : MeasurableSet Ω) (hΩ : volume Ω < ⊤) (hu : MemBVOn u Ω) :
    ∃ g : StrongDual ℝ C₀(ℝ, ℝ),
      IsDistributionalDerivOn (measureIota (volume.restrict Ω) u).toC0DualCLM testToC0 Ω g := by
  obtain ⟨v, hv, hvu⟩ := hu.exists_boundedVariationOn_univ
  refine ⟨SignedMeasure.toC0DualCLM hv.vectorMeasure, fun φ hφ ↦ ?_⟩
  have h1 : (measureIota (volume.restrict Ω) u).toC0DualCLM (testToC0 (deriv φ)) =
      ∫ x, deriv φ x • v x := by
    rw [SignedMeasure.toC0DualCLM_eq_integral_mul, measureIota_def,
      VectorMeasure.integral_mul_withDensityᵥ (hu.integrableOn hΩm hΩ)]
    have heq : ∫ x in Ω, testToC0 (deriv φ) x * u x = ∫ x, deriv φ x * v x := by
      rw [setIntegral_congr_fun hΩm fun x hx ↦ by
        rw [testToC0_apply_of_isSmoothCompactSupportOn hφ.deriv, (hvu hx).symm]]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ.deriv.2.2 hm), zero_mul]
    simpa [smul_eq_mul] using heq
  have h2 := hv.integral_deriv_smul_eq_neg_integral_vectorMeasure (hφ.1.of_le (by simp)) hφ.2.1
  have h3 : SignedMeasure.toC0DualCLM hv.vectorMeasure (testToC0 φ) =
      ∫ᵛ x, φ x ∂•hv.vectorMeasure := by
    rw [SignedMeasure.toC0DualCLM_eq_integral_mul]
    have hcongr : (fun x ↦ testToC0 φ x) = φ :=
      funext (testToC0_apply_of_isSmoothCompactSupportOn hφ)
    have hflip : ContinuousLinearMap.mul ℝ ℝ = ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp
    rw [hflip, hcongr]
  rw [h3, h1, h2, neg_neg]

theorem MemBVOn.hasBoundedDistributionalDerivOn_c0 {u : ℝ → ℝ} {Ω : Set ℝ}
    (hΩm : MeasurableSet Ω) (hΩ : volume Ω < ⊤) (hu : MemBVOn u Ω) :
    HasBoundedDistributionalDerivOn (measureIota (volume.restrict Ω) u).toC0DualCLM testToC0 Ω :=
  let ⟨_, hg⟩ := hu.exists_isDistributionalDerivOn_c0 hΩm hΩ
  hg.hasBoundedDistributionalDerivOn

/-- Strict separation `BV(0, 1) ⊊ L^∞(0, 1)` via `x ↦ sin(1 / x)`. -/
theorem exists_memLp_top_not_memBVOn_Ioo :
    ∃ u : ℝ → ℝ, MemLp u ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) ∧ ¬MemBVOn u (Ioo (0 : ℝ) 1) := by
  let u : ℝ → ℝ := fun x ↦ if 0 < x then Real.sin (1 / x) else 0
  refine ⟨u, memLp_top_of_bound (Measurable.aestronglyMeasurable
    (.ite measurableSet_Ioi
      (Real.continuous_sin.measurable.comp (measurable_const.div measurable_id))
      measurable_const)) 1
    (ae_of_all _ fun x ↦ by by_cases hx : 0 < x <;> simp [u, hx, Real.abs_sin_le_one]),
    fun hbv ↦ ?_⟩
  rw [memBVOn_iff] at hbv
  obtain ⟨N, hN⟩ := exists_nat_gt ((eVariationOn u (Ioo 0 1)).toReal / 2)
  let x : ℕ → ℝ := fun k ↦ 1 / (Real.pi / 2 + ((N - k : ℕ) : ℝ) * Real.pi)
  have hx_pos (k : ℕ) : 0 < Real.pi / 2 + ((N - k : ℕ) : ℝ) * Real.pi := by positivity
  have hx_mem (k : ℕ) : x k ∈ Ioo (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr (hx_pos k), (div_lt_one (hx_pos k)).mpr <| by
      linarith [Real.pi_gt_three, (by positivity : (0 : ℝ) ≤ ((N - k : ℕ) : ℝ) * Real.pi)]⟩
  have hx_mono : MonotoneOn x (Iic N) := fun i _ j _ hij ↦
    one_div_le_one_div_of_le (hx_pos j) (by gcongr)
  have hsin (k : ℕ) : u (x k) = (-1 : ℝ) ^ (N - k) := by
    simp only [u, x, one_div_pos.mpr (hx_pos k), ↓reduceIte]
    rw [one_div, one_div, inv_inv, add_comm (Real.pi / 2), Real.sin_add_pi_div_two,
      Real.cos_nat_mul_pi]
  have hed (k : ℕ) (hk : k ∈ Finset.range N) :
      edist (u (x (k + 1))) (u (x k)) = ENNReal.ofReal 2 := by
    rw [Finset.mem_range] at hk
    rw [edist_dist, Real.dist_eq, hsin (k + 1), hsin k, show N - k = N - (k + 1) + 1 by omega,
      pow_succ, mul_neg_one, sub_neg_eq_add, ← two_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, abs_of_pos zero_lt_two]
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal 2 ≤ eVariationOn u (Ioo 0 1) := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal 2 = ∑ k ∈ Finset.range N, ENNReal.ofReal 2 := by simp
      _ = ∑ k ∈ Finset.range N, edist (u (x (k + 1))) (u (x k)) :=
          Finset.sum_congr rfl fun k hk ↦ (hed k hk).symm
      _ ≤ eVariationOn u (Ioo 0 1) :=
          eVariationOn.sum_le_of_monotoneOn_Iic hx_mono fun k _ ↦ hx_mem k
  have hreal : (N : ℝ) * 2 ≤ (eVariationOn u (Ioo 0 1)).toReal := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hbv hsum
  linarith

/-- Strict separation `L^∞(0, 1) ⊊ L¹(0, 1)` via `x ↦ x ^ (-1/2)`. -/
theorem exists_integrableOn_not_memLp_top_Ioo :
    ∃ u : ℝ → ℝ, IntegrableOn u (Ioo (0 : ℝ) 1) volume ∧
      ¬MemLp u ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let u : ℝ → ℝ := fun x ↦ x ^ (-(1 / 2 : ℝ))
  refine ⟨u, (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)), fun hu ↦ ?_⟩
  let K : ℝ := (eLpNorm u ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal
  let M : ℝ := max K 0 + 1; have hM : 0 < M := by positivity
  let δ : ℝ := min (1 / 2) (M ^ (-2 : ℝ))
  have hδ : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hM _)
  have hsub : Ioo 0 δ ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨hx.1, hx.2.trans_le ((min_le_left _ _).trans (by norm_num))⟩
  have hvol : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo 0 δ) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    simp [hδ]
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖u x‖ₑ ≤ eLpNorm u ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [eLpNorm_exponent_top hu.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
  obtain ⟨x, hx, hxb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (ae_restrict_of_ae hae)
  have hlt : M < u x := by
    calc M = (M ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_mul hM.le]; norm_num
      _ < u x := Real.rpow_lt_rpow_of_neg hx.1 (hx.2.trans_le (min_le_right _ _)) (by norm_num)
  have hle : u x ≤ K := (le_abs_self _).trans <| by
    simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hu.eLpNorm_ne_top hxb
  linarith [le_max_left K 0]

/-- Strict separation `L¹(ℝ) ⊊ M(ℝ)`: `δ₀ ∉ range (measureIota volume)`. -/
theorem not_mem_range_measureIota_dirac :
    ¬∃ f : ℝ → ℝ, measureIota volume f = (Measure.dirac (0 : ℝ)).toSignedMeasure := by
  rintro ⟨f, hf⟩
  exact not_isDiffuseSignedMeasure_dirac_real (hf ▸
    isDiffuseSignedMeasure_of_absolutelyContinuous (measureIota_absolutelyContinuous volume f))

end DistributionalHierarchy

end MeasureTheory

end
