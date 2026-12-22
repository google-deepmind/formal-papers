module

public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.PiLex
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Lattice Quantizers, Decision Regions, and Quantization Moments

Foundational definitions and basic properties for Euclidean lattice quantizers on finite-dimensional
real inner product spaces `E` and `EuclideanSpace ℝ (Fin n)`, built on `ZLattice.voronoiCell` and
`ZLattice.covolume`:

1. `IsLatticeQuantizer`, `quantizerRegion`, `IsAddFundamentalDomain`, and covolume invariance.
2. `quantizerESecondMoment`, `quantizerSecondMoment`, `quantizerNSM`,
   `quantizerCorrelationMatrix`, symmetry, trace identity, and `PosDef` of `R(Q)`.
3. `nearestLatticePoints`, `IsMinDistQuantizer`, `lexVoronoiQuantizer`, `voronoiSecondMoment`,
   `voronoiNSM`, `voronoiCorrelationMatrix`, centroid vanishing, and almost-everywhere invariance.

## Main declarations

- `PaperLib.InformationTheory.IsLatticeQuantizer`, `PaperLib.InformationTheory.quantizerRegion`,
  `PaperLib.InformationTheory.IsLatticeQuantizer.isAddFundamentalDomain`,
  `PaperLib.InformationTheory.IsLatticeQuantizer.volume_real_quantizerRegion_eq_covolume`
- `PaperLib.InformationTheory.quantizerESecondMoment`,
  `PaperLib.InformationTheory.quantizerSecondMoment`,
  `PaperLib.InformationTheory.quantizerNSM`,
  `PaperLib.InformationTheory.quantizerCorrelationMatrix`,
  `PaperLib.InformationTheory.trace_quantizerCorrelationMatrix`,
  `PaperLib.InformationTheory.posDef_quantizerCorrelationMatrix`
- `PaperLib.InformationTheory.nearestLatticePoints`,
  `PaperLib.InformationTheory.IsMinDistQuantizer`,
  `PaperLib.InformationTheory.lexVoronoiQuantizer`,
  `PaperLib.InformationTheory.voronoiSecondMoment`,
  `PaperLib.InformationTheory.voronoiNSM`, `PaperLib.InformationTheory.voronoiCorrelationMatrix`,
  `PaperLib.InformationTheory.integral_voronoiCell_eq_zero`,
  `PaperLib.InformationTheory.IsMinDistQuantizer.quantizerRegion_ae_eq_voronoiCell`,
  `PaperLib.InformationTheory.posDef_voronoiCorrelationMatrix`

## References

* Erik Agrell, Bruce Allen, *On the best lattice quantizers*, arXiv:2202.09605 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Module Set Submodule
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.InformationTheory

section QuantizerDefs

/-- A Borel-measurable map `Q : E → E` is a **lattice quantizer** for `L ⊆ E` if `Q x ∈ L`
and `Q (x + y) = Q x + y` for all `x ∈ E` and `y ∈ L`. -/
def IsLatticeQuantizer {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    (L : Submodule ℤ E) (Q : E → E) : Prop :=
  Measurable Q ∧ (∀ x : E, Q x ∈ L) ∧ ∀ x : E, ∀ y ∈ L, Q (x + y) = Q x + y

/-- Definitional unfolding of `PaperLib.InformationTheory.IsLatticeQuantizer`. -/
theorem isLatticeQuantizer_def {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    (L : Submodule ℤ E) (Q : E → E) : IsLatticeQuantizer L Q =
      (Measurable Q ∧ (∀ x : E, Q x ∈ L) ∧ ∀ x : E, ∀ y ∈ L, Q (x + y) = Q x + y) := by rfl

/-- Membership characterization of `PaperLib.InformationTheory.IsLatticeQuantizer`. -/
@[grind =] theorem isLatticeQuantizer_iff {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    (L : Submodule ℤ E) (Q : E → E) : IsLatticeQuantizer L Q ↔
      Measurable Q ∧ (∀ x : E, Q x ∈ L) ∧ ∀ x : E, ∀ y ∈ L, Q (x + y) = Q x + y := by exact Iff.rfl

/-- A lattice quantizer is Borel-measurable. -/
theorem IsLatticeQuantizer.measurable {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsLatticeQuantizer L Q) : Measurable Q := hQ.1

/-- Every image point `Q x` of a lattice quantizer lies in `L`. -/
theorem IsLatticeQuantizer.map_mem {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsLatticeQuantizer L Q) (x : E) : Q x ∈ L := hQ.2.1 x

/-- A lattice quantizer is equivariant under translations by lattice vectors. -/
theorem IsLatticeQuantizer.map_add_mem {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsLatticeQuantizer L Q) (x : E) {y : E}
    (hy : y ∈ L) : Q (x + y) = Q x + y := hQ.2.2 x y hy

/-- The fundamental decision region `Ω(Q) = Q ⁻¹' {0}` of a map `Q : E → E`. -/
def quantizerRegion {E : Type*} [Zero E] (Q : E → E) : Set E := Q ⁻¹' {0}

/-- Definitional unfolding of `PaperLib.InformationTheory.quantizerRegion`. -/
theorem quantizerRegion_def {E : Type*} [Zero E] (Q : E → E) : quantizerRegion Q = Q ⁻¹' {0} := by
  rfl

/-- Membership characterization of `PaperLib.InformationTheory.quantizerRegion`. -/
@[simp, grind =] theorem mem_quantizerRegion_iff {E : Type*} [Zero E] {Q : E → E} {x : E} :
    x ∈ quantizerRegion Q ↔ Q x = 0 := by exact Iff.rfl

namespace IsLatticeQuantizer

section Algebraic
variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] {L : Submodule ℤ E} {Q : E → E}

/-- Subtraction equivariance of a lattice quantizer under lattice shifts. -/
theorem map_sub_mem (hQ : IsLatticeQuantizer L Q) (x : E) {y : E} (hy : y ∈ L) :
    Q (x - y) = Q x - y := by
  rw [sub_eq_add_neg, hQ.map_add_mem x (L.neg_mem hy), ← sub_eq_add_neg]

/-- Reconstruction of `Q x = y` (`y ∈ L`) from membership of `x - y` in `Ω(Q)`. -/
theorem map_eq_iff_sub_mem (hQ : IsLatticeQuantizer L Q) (x : E) {y : E} (hy : y ∈ L) :
    Q x = y ↔ x - y ∈ quantizerRegion Q := by
  rw [mem_quantizerRegion_iff, hQ.map_sub_mem x hy, sub_eq_zero]

/-- The quantization error `x - Q x` always lies in the fundamental decision region `Ω(Q)`. -/
theorem sub_map_mem_quantizerRegion (hQ : IsLatticeQuantizer L Q) (x : E) :
    x - Q x ∈ quantizerRegion Q := (hQ.map_eq_iff_sub_mem x (hQ.map_mem x)).mp rfl

/-- Every vector `x ∈ E` has a unique lattice point `y ∈ L` with `x - y ∈ Ω(Q)`. -/
theorem existsUnique_sub_mem_quantizerRegion (hQ : IsLatticeQuantizer L Q) (x : E) :
    ∃! y ∈ L, x - y ∈ quantizerRegion Q :=
  ⟨Q x, ⟨hQ.map_mem x, hQ.sub_map_mem_quantizerRegion x⟩,
    fun _ ⟨hyL, hyreg⟩ ↦ ((hQ.map_eq_iff_sub_mem x hyL).mpr hyreg).symm⟩

/-- Every vector `x ∈ E` has a unique lattice translate `g +ᵥ x` inside `Ω(Q)`. -/
theorem existsUnique_vadd_mem_quantizerRegion (hQ : IsLatticeQuantizer L Q) (x : E) :
    ∃! g : L, g +ᵥ x ∈ quantizerRegion Q := by
  refine ⟨⟨-Q x, L.neg_mem (hQ.map_mem x)⟩, ?_, fun g hg ↦ ?_⟩
  · change Q (-Q x + x) = 0
    rw [add_comm, ← sub_eq_add_neg, hQ.map_sub_mem x (hQ.map_mem x), sub_self]
  · change Q ((g : E) + x) = 0 at hg; rw [add_comm, hQ.map_add_mem x g.property] at hg
    exact Subtype.ext (eq_neg_of_add_eq_zero_right hg)

/-- The lattice translates `g +ᵥ Ω(Q)` (`g : L`) are everywhere pairwise disjoint. -/
theorem pairwise_disjoint_vadd_quantizerRegion (hQ : IsLatticeQuantizer L Q) :
    Pairwise (Disjoint on fun g : L ↦ (g : E) +ᵥ quantizerRegion Q) := by
  intro g₁ g₂ hne; rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨y₁, hy₁, h1eq⟩ ⟨y₂, hy₂, h2eq⟩
  have h1 : Q ((g₁ : E) + y₁) = g₁ := by
    rw [add_comm, hQ.map_add_mem y₁ g₁.property, mem_quantizerRegion_iff.mp hy₁, zero_add]
  have h2 : Q ((g₂ : E) + y₂) = g₂ := by
    rw [add_comm, hQ.map_add_mem y₂ g₂.property, mem_quantizerRegion_iff.mp hy₂, zero_add]
  exact hne (Subtype.ext (h1.symm.trans (by rw [show (g₁ : E) + y₁ = x from h1eq,
    ← show (g₂ : E) + y₂ = x from h2eq, h2])))

/-- The lattice translates `g +ᵥ Ω(Q)` (`g : L`) cover all of `E`. -/
theorem iUnion_vadd_quantizerRegion (hQ : IsLatticeQuantizer L Q) :
    (⋃ g : L, (g : E) +ᵥ quantizerRegion Q) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨⟨Q x, hQ.map_mem x⟩,
    x - Q x, hQ.sub_map_mem_quantizerRegion x, by change Q x + (x - Q x) = x; abel⟩

end Algebraic

section FundamentalDomain

/-- The fundamental decision region `Ω(Q)` of a lattice quantizer is Borel-measurable. -/
theorem measurableSet_quantizerRegion {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {L : Submodule ℤ E} {Q : E → E} (hQ : IsLatticeQuantizer L Q) :
    MeasurableSet (quantizerRegion Q) := hQ.measurable (measurableSet_singleton 0)

/-- The fundamental decision region `Ω(Q)` of a lattice quantizer is an additive fundamental
domain for `L`. -/
theorem isAddFundamentalDomain {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {L : Submodule ℤ E} {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (μ : Measure E := by volume_tac) : IsAddFundamentalDomain L (quantizerRegion Q) μ :=
  IsAddFundamentalDomain.mk' hQ.measurableSet_quantizerRegion.nullMeasurableSet
    hQ.existsUnique_vadd_mem_quantizerRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {Q : E → E}

/-- For any additive Haar measure `μ`, `μ.real (Ω(Q)) = ZLattice.covolume L μ`. -/
theorem measureReal_quantizerRegion_eq_covolume (hQ : IsLatticeQuantizer L Q)
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    μ.real (quantizerRegion Q) = ZLattice.covolume L μ :=
  (ZLattice.covolume_eq_measure_fundamentalDomain L μ (hQ.isAddFundamentalDomain μ)).symm

/-- Every lattice quantizer for `L` has fundamental region volume equal to `vol(V(L))`. -/
theorem volume_quantizerRegion_eq_volume_voronoiCell (hQ : IsLatticeQuantizer L Q) :
    volume (quantizerRegion Q) = volume (ZLattice.voronoiCell L) := by
  have _ : VAddInvariantMeasure L E volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
  exact (hQ.isAddFundamentalDomain volume).measure_eq
    (ZLattice.isAddFundamentalDomain_voronoiCell L volume)

/-- Volume invariance across lattice quantizers: `volume.real (Ω(Q)) = ZLattice.covolume L`. -/
theorem volume_real_quantizerRegion_eq_covolume (hQ : IsLatticeQuantizer L Q) :
    volume.real (quantizerRegion Q) = ZLattice.covolume L volume :=
  hQ.measureReal_quantizerRegion_eq_covolume volume

/-- The fundamental decision region `Ω(Q)` of a full lattice quantizer has finite volume. -/
theorem volume_quantizerRegion_ne_top (hQ : IsLatticeQuantizer L Q) :
    volume (quantizerRegion Q) ≠ ⊤ :=
  hQ.volume_quantizerRegion_eq_volume_voronoiCell ▸
    (ZLattice.isCompact_voronoiCell L).measure_lt_top.ne

/-- The real volume of `Ω(Q)` for a full discrete lattice quantizer is strictly positive. -/
theorem volume_real_quantizerRegion_pos (hQ : IsLatticeQuantizer L Q) :
    0 < volume.real (quantizerRegion Q) :=
  hQ.volume_real_quantizerRegion_eq_covolume ▸ ZLattice.covolume_pos L volume

/-- The `ENNReal` volume of `Ω(Q)` for a full discrete lattice quantizer is strictly positive. -/
theorem volume_quantizerRegion_pos (hQ : IsLatticeQuantizer L Q) :
    0 < volume (quantizerRegion Q) := by
  have h := hQ.volume_real_quantizerRegion_pos; rw [measureReal_def] at h
  exact pos_iff_ne_zero.mpr (ENNReal.toReal_pos_iff.mp h).1.ne'

/-- The `ENNReal` volume of `Ω(Q)` equals `ENNReal.ofReal (ZLattice.covolume L volume)`. -/
theorem volume_quantizerRegion_eq_ofReal_covolume (hQ : IsLatticeQuantizer L Q) :
    volume (quantizerRegion Q) = ENNReal.ofReal (ZLattice.covolume L volume) := by
  rw [← hQ.volume_real_quantizerRegion_eq_covolume, measureReal_def,
    ENNReal.ofReal_toReal hQ.volume_quantizerRegion_ne_top]

end FundamentalDomain
end IsLatticeQuantizer
end QuantizerDefs

section Moments

private lemma volume_eq_zero_of_ae_on_proper_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs_meas : MeasurableSet s) {H : Submodule ℝ E} (hH : H ≠ ⊤)
    (hae : volume.restrict s (H : Set E)ᶜ = 0) : volume s = 0 := by
  have hle : volume s ≤ volume ((H : Set E)ᶜ ∩ s) + volume (H : Set E) :=
    (measure_mono fun x hx ↦ by
      by_cases hxH : x ∈ H <;> [exact Or.inr hxH; exact Or.inl ⟨hxH, hx⟩]).trans
      (measure_union_le _ _)
  rw [← Measure.restrict_apply₀' hs_meas.nullMeasurableSet, hae,
    Measure.addHaar_submodule volume H hH, add_zero] at hle
  exact le_antisymm hle bot_le

section GeneralSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended second moment `E_∞(Q) = vol(Ω(Q))⁻¹ ∫_{Ω(Q)} ‖x‖² dx` in `ℝ≥0∞`. -/
def quantizerESecondMoment (Q : E → E) : ℝ≥0∞ :=
  (volume (quantizerRegion Q))⁻¹ * ∫⁻ x in quantizerRegion Q, ENNReal.ofReal (‖x‖ ^ 2)

/-- Definitional unfolding of `PaperLib.InformationTheory.quantizerESecondMoment`. -/
theorem quantizerESecondMoment_def (Q : E → E) : quantizerESecondMoment Q =
    (volume (quantizerRegion Q))⁻¹ * ∫⁻ x in quantizerRegion Q, ENNReal.ofReal (‖x‖ ^ 2) := by rfl

/-- Real mean-square quantization error `E(Q) = (∫_{Ω(Q)} ‖x‖² dx) / vol(Ω(Q))`. -/
def quantizerSecondMoment (Q : E → E) : ℝ :=
  (∫ x in quantizerRegion Q, ‖x‖ ^ 2) / volume.real (quantizerRegion Q)

/-- Definitional unfolding of `PaperLib.InformationTheory.quantizerSecondMoment`. -/
theorem quantizerSecondMoment_def (Q : E → E) : quantizerSecondMoment Q =
    (∫ x in quantizerRegion Q, ‖x‖ ^ 2) / volume.real (quantizerRegion Q) := by rfl

/-- Normalized second moment `G(Q) = E(Q) / (n * vol(Ω(Q))^(2/n))` (`n = finrank ℝ E`). -/
def quantizerNSM (Q : E → E) : ℝ := quantizerSecondMoment Q /
    ((Module.finrank ℝ E : ℝ) *
      volume.real (quantizerRegion Q) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)))

/-- Definitional unfolding of `PaperLib.InformationTheory.quantizerNSM`. -/
theorem quantizerNSM_def (Q : E → E) : quantizerNSM Q = quantizerSecondMoment Q /
    ((Module.finrank ℝ E : ℝ) *
      volume.real (quantizerRegion Q) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ))) := by rfl

/-- Nonnegativity of `quantizerSecondMoment`. -/
theorem quantizerSecondMoment_nonneg (Q : E → E) : 0 ≤ quantizerSecondMoment Q :=
  div_nonneg (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) ENNReal.toReal_nonneg

/-- Nonnegativity of `quantizerNSM`. -/
theorem quantizerNSM_nonneg (Q : E → E) : 0 ≤ quantizerNSM Q :=
  div_nonneg (quantizerSecondMoment_nonneg Q)
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- On any bounded subset `s ⊆ E`, `x ↦ ‖x‖ ^ 2` is Lebesgue integrable. -/
theorem integrableOn_norm_sq_of_isBounded {s : Set E} (hbdd : Bornology.IsBounded s) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) s volume := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  exact ((continuous_norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set hR

/-- Compatibility of `quantizerESecondMoment` and `quantizerSecondMoment` under integrability. -/
theorem IsLatticeQuantizer.quantizerESecondMoment_eq_ofReal {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    quantizerESecondMoment Q = ENNReal.ofReal (quantizerSecondMoment Q) := by
  have hVpos : 0 < (volume (quantizerRegion Q)).toReal :=
    ENNReal.toReal_pos hQ.volume_quantizerRegion_pos.ne' hQ.volume_quantizerRegion_ne_top
  rw [quantizerESecondMoment_def, quantizerSecondMoment_def, div_eq_inv_mul,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ sq_nonneg _),
    measureReal_def, ← ENNReal.ofReal_toReal hQ.volume_quantizerRegion_ne_top,
    ← ENNReal.ofReal_inv_of_pos hVpos, ENNReal.ofReal_toReal hQ.volume_quantizerRegion_ne_top,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg)]

/-- In positive ambient dimension, the second moment of a full lattice quantizer is positive. -/
theorem quantizerSecondMoment_pos (hdim : 0 < Module.finrank ℝ E) {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    0 < quantizerSecondMoment Q := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  refine div_pos ((MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦ ?_)
    hQ.volume_real_quantizerRegion_pos
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hInt).mp h0
  refine hQ.volume_quantizerRegion_pos.ne' (volume_eq_zero_of_ae_on_proper_submodule
    hQ.measurableSet_quantizerRegion (bot_lt_top (α := Submodule ℝ E)).ne (ae_iff.mp ?_))
  filter_upwards [hae] with x hx; rw [SetLike.mem_coe, Submodule.mem_bot]; simpa using hx

/-- In positive ambient dimension, the NSM of a full lattice quantizer is strictly positive. -/
theorem quantizerNSM_pos (hdim : 0 < Module.finrank ℝ E) {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    0 < quantizerNSM Q :=
  div_pos (quantizerSecondMoment_pos hdim hQ hInt)
    (mul_pos (Nat.cast_pos.mpr hdim) (Real.rpow_pos_of_pos hQ.volume_real_quantizerRegion_pos _))

end GeneralSpace

section CoordinateCorrelation
variable {n : ℕ}

/-- Coordinate correlation matrix `R(Q)_{ij} = (∫_{Ω(Q)} x_i x_j dx) / vol(Ω(Q))`. -/
def quantizerCorrelationMatrix
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (∫ x in quantizerRegion Q, x i * x j) / volume.real (quantizerRegion Q)

/-- Definitional unfolding of `PaperLib.InformationTheory.quantizerCorrelationMatrix`. -/
theorem quantizerCorrelationMatrix_def
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : quantizerCorrelationMatrix Q =
      Matrix.of fun i j ↦
        (∫ x in quantizerRegion Q, x i * x j) / volume.real (quantizerRegion Q) := by rfl

@[simp, grind =] theorem quantizerCorrelationMatrix_apply
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    quantizerCorrelationMatrix Q i j =
      (∫ x in quantizerRegion Q, x i * x j) / volume.real (quantizerRegion Q) := by rfl

/-- The correlation matrix `R(Q)` is always symmetric: `R(Q)ᵀ = R(Q)`. -/
theorem isSymm_quantizerCorrelationMatrix
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (quantizerCorrelationMatrix Q).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, quantizerCorrelationMatrix_apply, mul_comm]

/-- The real correlation matrix `R(Q)` is Hermitian. -/
theorem isHermitian_quantizerCorrelationMatrix
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (quantizerCorrelationMatrix Q).IsHermitian := (isSymm_quantizerCorrelationMatrix Q).eq

/-- Coordinate products `x_i * x_j` are integrable on `s` whenever `‖x‖ ^ 2` is. -/
theorem integrableOn_mul_coords_of_norm_sq {s : Set (EuclideanSpace ℝ (Fin n))}
    (hInt : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) s volume) (i j : Fin n) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) s volume := by
  refine hInt.mono' (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).mul
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j) (norm_nonneg _) (norm_nonneg _)

/-- **Trace identity**: `tr R(Q) = E(Q)` whenever `‖x‖ ^ 2` is integrable on `Ω(Q)`. -/
theorem trace_quantizerCorrelationMatrix
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hInt : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    (quantizerCorrelationMatrix Q).trace = quantizerSecondMoment Q := by
  simp only [Matrix.trace, Matrix.diag, quantizerCorrelationMatrix_apply, quantizerSecondMoment_def,
    ← Finset.sum_div]
  congr 1; rw [← integral_finsetSum _ fun i _ ↦ integrableOn_mul_coords_of_norm_sq hInt i i]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

/-- Quadratic-form identity: `v ⬝ᵥ (R(Q) *ᵥ v) = (∫ x in Ω(Q), ⟪v, x⟫ ^ 2) / covol(L)`. -/
theorem dotProduct_mulVec_quantizerCorrelationMatrix
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume)
    (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (quantizerCorrelationMatrix Q *ᵥ v.ofLp) =
      (∫ x in quantizerRegion Q, ⟪v, x⟫ ^ 2) / ZLattice.covolume L volume := by
  have hint_prod : ∀ i j : Fin n,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (v i * x i) * (v j * x j))
        (quantizerRegion Q) volume := fun i j ↦
    (show (fun x : EuclideanSpace ℝ (Fin n) ↦ (v i * x i) * (v j * x j)) =
      fun x ↦ (v i * v j) * (x i * x j) by ext x; ring) ▸
      (integrableOn_mul_coords_of_norm_sq hInt i j).const_mul _
  have h1 : ∀ i j : Fin n,
      v i * (((∫ x in quantizerRegion Q, x i * x j) / volume.real (quantizerRegion Q)) * v j) =
        (∫ x in quantizerRegion Q, (v i * x i) * (v j * x j)) /
          volume.real (quantizerRegion Q) := fun i j ↦ by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (v i * x i) * (v j * x j)) =
      fun x ↦ (v i * v j) * (x i * x j) by ext x; ring, integral_const_mul]; ring
  rw [← hQ.volume_real_quantizerRegion_eq_covolume]
  calc v.ofLp ⬝ᵥ (quantizerCorrelationMatrix Q *ᵥ v.ofLp)
      = ∑ i : Fin n, ∑ j : Fin n, v i * (((∫ x in quantizerRegion Q, x i * x j) /
            volume.real (quantizerRegion Q)) * v j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = (∑ i : Fin n, ∑ j : Fin n, ∫ x in quantizerRegion Q, (v i * x i) * (v j * x j)) /
          volume.real (quantizerRegion Q) := by simp_rw [h1, ← Finset.sum_div]
    _ = (∫ x in quantizerRegion Q, ⟪v, x⟫ ^ 2) / volume.real (quantizerRegion Q) := by
          congr 1; simp_rw [← integral_finsetSum _ fun j _ ↦ hint_prod _ j]
          rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
          refine setIntegral_congr_fun hQ.measurableSet_quantizerRegion fun x _ ↦ ?_
          rw [PiLp.inner_apply, sq, Finset.sum_mul]
          simp only [RCLike.inner_apply, conj_trivial, mul_comm (x _)]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Positive definiteness of `R(Q)`** for a full discrete lattice `L ⊆ ℝⁿ`. -/
theorem posDef_quantizerCorrelationMatrix
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    (quantizerCorrelationMatrix Q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_quantizerCorrelationMatrix Q)
    fun u hu ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  have hv0 : v ≠ 0 := fun h ↦ hu (congrArg WithLp.ofLp h)
  change 0 < v.ofLp ⬝ᵥ (quantizerCorrelationMatrix Q *ᵥ v.ofLp)
  rw [dotProduct_mulVec_quantizerCorrelationMatrix hQ hInt v]
  refine div_pos ((MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦ ?_)
    (ZLattice.covolume_pos L volume)
  have hint_inner : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫ ^ 2)
      (quantizerRegion Q) volume :=
    (hInt.const_mul (‖v‖ ^ 2)).mono'
      ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, sq_le_sq,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm v x)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_inner).mp h0
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerSL ℝ v : _ →ₗ[ℝ] ℝ)
  have hH_ne : H ≠ ⊤ := fun htop ↦ hv0 <| by
    have hvH : v ∈ H := htop ▸ Submodule.mem_top
    have hvv : ⟪v, v⟫ = 0 := hvH
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hvv
  exact hQ.volume_quantizerRegion_pos.ne' (volume_eq_zero_of_ae_on_proper_submodule
    hQ.measurableSet_quantizerRegion hH_ne (ae_iff.mp (by
      filter_upwards [hae] with x hx; exact sq_eq_zero_iff.mp (by simpa using hx))))

end CoordinateCorrelation
end Moments

section VoronoiQuantizer

section NearestPoints
variable {E : Type*} [NormedAddCommGroup E]

/-- The set of nearest lattice points `N_L(x) = {y ∈ L | ∀ z ∈ L, ‖x - y‖ ≤ ‖x - z‖}`. -/
def nearestLatticePoints (L : Submodule ℤ E) (x : E) : Set E :=
  {y ∈ L | ∀ z ∈ L, ‖x - y‖ ≤ ‖x - z‖}

/-- Definitional unfolding of `PaperLib.InformationTheory.nearestLatticePoints`. -/
theorem nearestLatticePoints_def (L : Submodule ℤ E) (x : E) :
    nearestLatticePoints L x = {y ∈ L | ∀ z ∈ L, ‖x - y‖ ≤ ‖x - z‖} := by rfl

@[grind =] theorem mem_nearestLatticePoints_iff {L : Submodule ℤ E} {x y : E} :
    y ∈ nearestLatticePoints L x ↔ y ∈ L ∧ ∀ z ∈ L, ‖x - y‖ ≤ ‖x - z‖ := by exact Iff.rfl

/-- Translation identity relating `nearestLatticePoints` and `ZLattice.voronoiCell`. -/
theorem mem_nearestLatticePoints_iff_sub_mem_voronoiCell {L : Submodule ℤ E} {x y : E} :
    y ∈ nearestLatticePoints L x ↔ y ∈ L ∧ x - y ∈ ZLattice.voronoiCell L := by
  rw [mem_nearestLatticePoints_iff, ZLattice.mem_voronoiCell_iff]
  refine and_congr_right fun hyL ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · simpa [sub_sub] using h (y + z) (L.add_mem hyL hz)
  · simpa [sub_sub_sub_cancel_right] using h (z - y) (L.sub_mem hz hyL)

/-- Lattice shifts commute with taking nearest lattice points. -/
theorem nearestLatticePoints_add_mem (L : Submodule ℤ E) (x : E) {y : E} (hy : y ∈ L) :
    nearestLatticePoints L (x + y) = (fun z ↦ z + y) '' nearestLatticePoints L x := by
  ext w; simp only [mem_nearestLatticePoints_iff, Set.mem_image]
  constructor
  · rintro ⟨hwL, hw⟩; refine ⟨w - y, ⟨L.sub_mem hwL hy, fun z hz ↦ ?_⟩, sub_add_cancel w y⟩
    have h := hw (z + y) (L.add_mem hz hy)
    rwa [show x + y - (z + y) = x - z by abel, show x + y - w = x - (w - y) by abel] at h
  · rintro ⟨z, ⟨hzL, hz⟩, rfl⟩; refine ⟨L.add_mem hzL hy, fun u hu ↦ ?_⟩
    have h := hz (u - y) (L.sub_mem hu hy)
    rwa [show x - (u - y) = (x + y) - u by abel, show x - z = (x + y) - (z + y) by abel] at h

section Proper
variable [ProperSpace E] (L : Submodule ℤ E) [DiscreteTopology L]

/-- In a proper discrete lattice, the set of nearest lattice points to `x` is finite. -/
theorem nearestLatticePoints_finite (x : E) : (nearestLatticePoints L x).Finite := by
  refine (L.toAddSubgroup.finite_inter
    (Metric.isBounded_closedBall (x := x) (r := ‖x‖))).subset fun y ⟨hyL, hy⟩ ↦ ⟨?_, hyL⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; simpa using hy 0 L.zero_mem

/-- In a proper discrete lattice, the set of nearest lattice points to `x` is nonempty. -/
theorem nearestLatticePoints_nonempty (x : E) : (nearestLatticePoints L x).Nonempty := by
  obtain ⟨y, ⟨_, hyL⟩, hymin⟩ := Set.exists_min_image _ (fun y ↦ ‖x - y‖)
    (L.toAddSubgroup.finite_inter (Metric.isBounded_closedBall (x := x) (r := ‖x‖)))
    ⟨0, by simp [Metric.mem_closedBall, L.zero_mem]⟩
  refine ⟨y, hyL, fun z hzL ↦ ?_⟩
  by_cases hz : ‖x - z‖ ≤ ‖x‖
  · exact hymin z ⟨by rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev], hzL⟩
  · exact (hymin 0 ⟨by simp [Metric.mem_closedBall], L.zero_mem⟩).trans
      (by simpa using (not_le.mp hz).le)

end Proper
end NearestPoints

section MinDistPredicate

/-- A lattice quantizer `Q` for `L` is a **minimum-distance quantizer** if `‖x - Q x‖ ≤ ‖x - y‖`
for all `x ∈ E` and `y ∈ L`. -/
def IsMinDistQuantizer {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (L : Submodule ℤ E) (Q : E → E) : Prop :=
  IsLatticeQuantizer L Q ∧ ∀ x : E, ∀ y ∈ L, ‖x - Q x‖ ≤ ‖x - y‖

/-- Definitional unfolding of `PaperLib.InformationTheory.IsMinDistQuantizer`. -/
theorem isMinDistQuantizer_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (L : Submodule ℤ E) (Q : E → E) : IsMinDistQuantizer L Q =
      (IsLatticeQuantizer L Q ∧ ∀ x : E, ∀ y ∈ L, ‖x - Q x‖ ≤ ‖x - y‖) := by rfl

/-- Characterization of `PaperLib.InformationTheory.IsMinDistQuantizer`. -/
@[grind =] theorem isMinDistQuantizer_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (L : Submodule ℤ E) (Q : E → E) : IsMinDistQuantizer L Q ↔
      IsLatticeQuantizer L Q ∧ ∀ x : E, ∀ y ∈ L, ‖x - Q x‖ ≤ ‖x - y‖ := by exact Iff.rfl

/-- Every minimum-distance quantizer is a lattice quantizer. -/
theorem IsMinDistQuantizer.toIsLatticeQuantizer {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    IsLatticeQuantizer L Q := hQ.1

/-- Minimum-distance optimality property `‖x - Q x‖ ≤ ‖x - y‖` for `y ∈ L`. -/
theorem IsMinDistQuantizer.norm_sub_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) (x : E) {y : E}
    (hy : y ∈ L) : ‖x - Q x‖ ≤ ‖x - y‖ := hQ.2 x y hy

/-- Borel measurability of a minimum-distance quantizer. -/
theorem IsMinDistQuantizer.measurable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) : Measurable Q :=
  hQ.toIsLatticeQuantizer.measurable

/-- Lattice membership of values of a minimum-distance quantizer. -/
theorem IsMinDistQuantizer.map_mem {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) (x : E) : Q x ∈ L :=
  hQ.toIsLatticeQuantizer.map_mem x

/-- Lattice-shift equivariance of a minimum-distance quantizer. -/
theorem IsMinDistQuantizer.map_add_mem {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) (x : E) {y : E}
    (hy : y ∈ L) : Q (x + y) = Q x + y := hQ.toIsLatticeQuantizer.map_add_mem x hy

/-- Lattice-shift subtraction equivariance of a minimum-distance quantizer. -/
theorem IsMinDistQuantizer.map_sub_mem {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) (x : E) {y : E}
    (hy : y ∈ L) : Q (x - y) = Q x - y := hQ.toIsLatticeQuantizer.map_sub_mem x hy

/-- Measurability of the fundamental region of a minimum-distance quantizer. -/
theorem IsMinDistQuantizer.measurableSet_quantizerRegion {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} {Q : E → E}
    (hQ : IsMinDistQuantizer L Q) : MeasurableSet (quantizerRegion Q) :=
  hQ.toIsLatticeQuantizer.measurableSet_quantizerRegion

/-- For any minimum-distance quantizer `Q`, `x - Q x` lies in `ZLattice.voronoiCell L`. -/
theorem IsMinDistQuantizer.sub_map_mem_voronoiCell {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) (x : E) :
    x - Q x ∈ ZLattice.voronoiCell L :=
  (mem_nearestLatticePoints_iff_sub_mem_voronoiCell.mp
    ⟨hQ.map_mem x, fun _ hz ↦ hQ.norm_sub_le x hz⟩).2

/-- The fundamental decision region `Ω(Q)` of any minimum-distance quantizer is contained in the
closed Voronoi cell `ZLattice.voronoiCell L`. -/
theorem IsMinDistQuantizer.quantizerRegion_subset_voronoiCell {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    quantizerRegion Q ⊆ ZLattice.voronoiCell L := fun x hx ↦ by
  simpa [mem_quantizerRegion_iff.mp hx] using hQ.sub_map_mem_voronoiCell x

end MinDistPredicate

section LexVoronoiQuantizer

private lemma toLex_le_toLex_add_iff {n : ℕ} (a b c : Fin n → ℝ) :
    toLex (a + c) ≤ toLex (b + c) ↔ toLex a ≤ toLex b := by
  have hlt : toLex (a + c) < toLex (b + c) ↔ toLex a < toLex b := by
    change Pi.Lex (· < ·) (· < ·) (a + c) (b + c) ↔ Pi.Lex (· < ·) (· < ·) a b
    simp only [Pi.Lex, Pi.add_apply, add_left_inj, add_lt_add_iff_right]
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]; exact or_congr hlt (by simp)

/-- Existence and uniqueness of the lexicographically smallest nearest lattice point to `x`. -/
theorem existsUnique_lex_min_nearestLatticePoints {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃! y ∈ nearestLatticePoints L x,
      ∀ z ∈ nearestLatticePoints L x, toLex y.ofLp ≤ toLex z.ofLp := by
  obtain ⟨y, hyN, hymin⟩ := Set.exists_min_image _
    (fun y : EuclideanSpace ℝ (Fin n) ↦ toLex y.ofLp)
    (nearestLatticePoints_finite L x) (nearestLatticePoints_nonempty L x)
  exact ⟨y, ⟨hyN, hymin⟩, fun z ⟨hzN, hzmin⟩ ↦
    WithLp.ofLp_injective 2 (toLex.injective (le_antisymm (hzmin y hyN) (hymin z hzN)))⟩

/-- Canonical lexicographic minimum-distance Voronoi quantizer on `EuclideanSpace ℝ (Fin n)`. -/
def lexVoronoiQuantizer {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (existsUnique_lex_min_nearestLatticePoints L x).choose

/-- Characterization specification for `lexVoronoiQuantizer`. -/
theorem lexVoronoiQuantizer_spec {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] (x : EuclideanSpace ℝ (Fin n)) :
    lexVoronoiQuantizer L x ∈ nearestLatticePoints L x ∧
      ∀ z ∈ nearestLatticePoints L x, toLex (lexVoronoiQuantizer L x).ofLp ≤ toLex z.ofLp :=
  (existsUnique_lex_min_nearestLatticePoints L x).choose_spec.1

/-- Uniqueness characterization `lexVoronoiQuantizer L x = y`. -/
theorem lexVoronoiQuantizer_eq_iff {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] (x y : EuclideanSpace ℝ (Fin n)) :
    lexVoronoiQuantizer L x = y ↔ y ∈ nearestLatticePoints L x ∧
      ∀ z ∈ nearestLatticePoints L x, toLex y.ofLp ≤ toLex z.ofLp :=
  ⟨fun h ↦ h ▸ lexVoronoiQuantizer_spec L x, fun hy ↦
    (existsUnique_lex_min_nearestLatticePoints L x).unique (lexVoronoiQuantizer_spec L x) hy⟩

/-- Every value of `lexVoronoiQuantizer L` belongs to `L`. -/
theorem lexVoronoiQuantizer_mem {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] (x : EuclideanSpace ℝ (Fin n)) : lexVoronoiQuantizer L x ∈ L :=
  (lexVoronoiQuantizer_spec L x).1.1

/-- Distance minimality of `lexVoronoiQuantizer L`. -/
theorem norm_sub_lexVoronoiQuantizer_le {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ L) : ‖x - lexVoronoiQuantizer L x‖ ≤ ‖x - y‖ :=
  (lexVoronoiQuantizer_spec L x).1.2 y hy

/-- Lattice-shift equivariance of `lexVoronoiQuantizer L`. -/
theorem lexVoronoiQuantizer_add_mem {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ L) : lexVoronoiQuantizer L (x + y) = lexVoronoiQuantizer L x + y := by
  rw [lexVoronoiQuantizer_eq_iff, nearestLatticePoints_add_mem L x hy]
  exact ⟨⟨_, (lexVoronoiQuantizer_spec L x).1, rfl⟩, fun _ ⟨z, hzN, hzx⟩ ↦ hzx ▸
    (toLex_le_toLex_add_iff _ _ _).mpr ((lexVoronoiQuantizer_spec L x).2 z hzN)⟩

private lemma lexVoronoiQuantizer_eq_iff_fiber {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ L) :
    lexVoronoiQuantizer L x = y ↔ (∀ z ∈ L, ‖x - y‖ ≤ ‖x - z‖) ∧
      (∀ z ∈ L, toLex z.ofLp < toLex y.ofLp → ‖x - y‖ < ‖x - z‖) := by
  rw [lexVoronoiQuantizer_eq_iff]
  exact ⟨fun ⟨⟨_, hnear⟩, hmin⟩ ↦ ⟨hnear, fun z hzL hlt ↦ lt_of_not_ge fun hle ↦
      absurd hlt (not_lt.mpr (hmin z ⟨hzL, fun w hw ↦ hle.trans (hnear w hw)⟩))⟩,
    fun ⟨hnear, hstrict⟩ ↦ ⟨⟨hy, hnear⟩, fun z ⟨hzL, hznear⟩ ↦
      le_of_not_gt fun hlt ↦ absurd (hznear y hy) (not_le.mpr (hstrict z hzL hlt))⟩⟩

/-- Borel measurability of `lexVoronoiQuantizer L`. -/
theorem measurable_lexVoronoiQuantizer {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] : Measurable (lexVoronoiQuantizer L) := by
  have _ : Countable L := countable_of_Lindelof_of_discrete
  have hfib : ∀ y : L, MeasurableSet (lexVoronoiQuantizer L ⁻¹' {(y : EuclideanSpace ℝ (Fin n))}) :=
    fun y ↦ by
      rw [show lexVoronoiQuantizer L ⁻¹' {(y : EuclideanSpace ℝ (Fin n))} =
          (⋂ z : L, {x : EuclideanSpace ℝ (Fin n) | ‖x - (y : _)‖ ≤ ‖x - (z : _)‖}) ∩
            (⋂ (z : L) (_ : toLex (z : EuclideanSpace ℝ (Fin n)).ofLp <
                toLex (y : EuclideanSpace ℝ (Fin n)).ofLp),
              {x : EuclideanSpace ℝ (Fin n) | ‖x - (y : _)‖ < ‖x - (z : _)‖}) by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall,
          lexVoronoiQuantizer_eq_iff_fiber L y.property]]
      exact (MeasurableSet.iInter fun _ ↦ (isClosed_le (continuous_id.sub continuous_const).norm
        (continuous_id.sub continuous_const).norm).measurableSet).inter
        (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
          (isOpen_lt (continuous_id.sub continuous_const).norm
            (continuous_id.sub continuous_const).norm).measurableSet)
  intro S _
  rw [show lexVoronoiQuantizer L ⁻¹' S =
      ⋃ y : {y : L // (y : EuclideanSpace ℝ (Fin n)) ∈ S},
        lexVoronoiQuantizer L ⁻¹' {(y.val : EuclideanSpace ℝ (Fin n))} by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨⟨⟨lexVoronoiQuantizer L x, lexVoronoiQuantizer_mem L x⟩, hx⟩, rfl⟩,
      fun ⟨⟨_, hyS⟩, hy⟩ ↦ hy ▸ hyS⟩]
  exact MeasurableSet.iUnion fun y ↦ hfib y.val

/-- `lexVoronoiQuantizer L` is a Borel-measurable minimum-distance quantizer for `L`. -/
theorem isMinDistQuantizer_lexVoronoiQuantizer {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    IsMinDistQuantizer L (lexVoronoiQuantizer L) :=
  ⟨⟨measurable_lexVoronoiQuantizer L, lexVoronoiQuantizer_mem L,
      fun x _ hy ↦ lexVoronoiQuantizer_add_mem L x hy⟩,
    fun x _ hy ↦ norm_sub_lexVoronoiQuantizer_le L x hy⟩

/-- Every discrete lattice `L` in `E` admits a Borel-measurable minimum-distance quantizer. -/
theorem exists_isMinDistQuantizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] : ∃ Q : E → E, IsMinDistQuantizer L Q := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ZLattice.comap ℝ L e.symm.toLinearMap
  have _ : DiscreteTopology L' :=
    ZLattice.comap_discreteTopology ℝ L e.symm.continuous e.symm.injective
  have hQ₀ := isMinDistQuantizer_lexVoronoiQuantizer L'
  refine ⟨fun x ↦ e.symm (lexVoronoiQuantizer L' (e x)),
    ⟨⟨e.symm.continuous.measurable.comp (hQ₀.measurable.comp e.continuous.measurable),
      fun x ↦ by simpa [L'] using hQ₀.map_mem (e x), fun x y hy ↦ ?_⟩, fun x y hy ↦ ?_⟩⟩
  · dsimp only
    rw [map_add, hQ₀.map_add_mem (e x) (by simpa [L'] using hy), map_add, e.symm_apply_apply]
  · calc ‖x - e.symm (lexVoronoiQuantizer L' (e x))‖
        = ‖e x - lexVoronoiQuantizer L' (e x)‖ := by rw [← e.norm_map, map_sub, e.apply_symm_apply]
      _ ≤ ‖e x - e y‖ := hQ₀.norm_sub_le (e x) (by simpa [L'] using hy)
      _ = ‖x - y‖ := by rw [← map_sub, e.norm_map]

end LexVoronoiQuantizer

section VoronoiMoments

section GeneralSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical Voronoi second moment `E(L) = (∫_{V(L)} ‖x‖² dx) / vol(V(L))`. -/
def voronoiSecondMoment (L : Submodule ℤ E) : ℝ :=
  (∫ x in ZLattice.voronoiCell L, ‖x‖ ^ 2) / volume.real (ZLattice.voronoiCell L)

/-- Definitional unfolding of `PaperLib.InformationTheory.voronoiSecondMoment`. -/
theorem voronoiSecondMoment_def (L : Submodule ℤ E) : voronoiSecondMoment L =
    (∫ x in ZLattice.voronoiCell L, ‖x‖ ^ 2) / volume.real (ZLattice.voronoiCell L) := by rfl

/-- Canonical Voronoi normalized second moment `G(L) = E(L) / (n * vol(V(L))^(2/n))`. -/
def voronoiNSM (L : Submodule ℤ E) : ℝ := voronoiSecondMoment L /
    ((Module.finrank ℝ E : ℝ) *
      volume.real (ZLattice.voronoiCell L) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)))

/-- Definitional unfolding of `PaperLib.InformationTheory.voronoiNSM`. -/
theorem voronoiNSM_def (L : Submodule ℤ E) : voronoiNSM L = voronoiSecondMoment L /
    ((Module.finrank ℝ E : ℝ) *
      volume.real (ZLattice.voronoiCell L) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ))) := by rfl

/-- Nonnegativity of `voronoiSecondMoment`. -/
theorem voronoiSecondMoment_nonneg (L : Submodule ℤ E) : 0 ≤ voronoiSecondMoment L :=
  div_nonneg (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) ENNReal.toReal_nonneg

/-- Nonnegativity of `voronoiNSM`. -/
theorem voronoiNSM_nonneg (L : Submodule ℤ E) : 0 ≤ voronoiNSM L :=
  div_nonneg (voronoiSecondMoment_nonneg L)
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- On the compact Voronoi cell of a full lattice, `x ↦ ‖x‖ ^ 2` is integrable. -/
theorem integrableOn_norm_sq_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (ZLattice.voronoiCell L) volume :=
  (continuous_norm.pow 2).continuousOn.integrableOn_compact (ZLattice.isCompact_voronoiCell L)

/-- On the compact Voronoi cell of a full lattice, `x ↦ x` is integrable. -/
theorem integrableOn_id_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IntegrableOn (fun x : E ↦ x) (ZLattice.voronoiCell L) volume :=
  continuous_id.continuousOn.integrableOn_compact (ZLattice.isCompact_voronoiCell L)

/-- **Almost-everywhere uniqueness**: `Ω(Q) = V(L)` a.e. for any `IsMinDistQuantizer L Q`. -/
theorem IsMinDistQuantizer.quantizerRegion_ae_eq_voronoiCell {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    quantizerRegion Q =ᵐ[volume] ZLattice.voronoiCell L := by
  have hsub := hQ.quantizerRegion_subset_voronoiCell
  have hdiff0 : volume (ZLattice.voronoiCell L \ quantizerRegion Q) = 0 := by
    rw [measure_sdiff hsub hQ.measurableSet_quantizerRegion.nullMeasurableSet
      hQ.toIsLatticeQuantizer.volume_quantizerRegion_ne_top,
      hQ.toIsLatticeQuantizer.volume_quantizerRegion_eq_volume_voronoiCell, tsub_self]
  exact (ae_eq_set.mpr ⟨hdiff0, by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩).symm

/-- Every minimum-distance quantizer shares the canonical Voronoi second moment `E(L)`. -/
theorem IsMinDistQuantizer.quantizerSecondMoment_eq_voronoiSecondMoment {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    quantizerSecondMoment Q = voronoiSecondMoment L := by
  have hae := hQ.quantizerRegion_ae_eq_voronoiCell
  rw [quantizerSecondMoment_def, voronoiSecondMoment_def, setIntegral_congr_set hae,
    measureReal_congr hae]

/-- Every minimum-distance quantizer shares the canonical Voronoi NSM `G(L)`. -/
theorem IsMinDistQuantizer.quantizerNSM_eq_voronoiNSM {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    quantizerNSM Q = voronoiNSM L := by
  rw [quantizerNSM_def, voronoiNSM_def, hQ.quantizerSecondMoment_eq_voronoiSecondMoment,
    measureReal_congr hQ.quantizerRegion_ae_eq_voronoiCell]

/-- **Centroid symmetry**: `∫_{V(L)} x dx = 0`. -/
theorem integral_voronoiCell_eq_zero (L : Submodule ℤ E) :
    ∫ x in ZLattice.voronoiCell L, x = 0 := by
  have hsmul : (-1 : ℝ) • ZLattice.voronoiCell L = ZLattice.voronoiCell L := by
    ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    simp only [inv_neg, inv_one, neg_smul, one_smul]
    exact ⟨fun hx ↦ by simpa using ZLattice.neg_mem_voronoiCell hx, ZLattice.neg_mem_voronoiCell⟩
  have h := (volume : Measure E).setIntegral_comp_smul (fun x : E ↦ x)
    (ZLattice.voronoiCell L) (R := (-1 : ℝ)) (by norm_num)
  rw [hsmul, show |((-1 : ℝ) ^ Module.finrank ℝ E)⁻¹| = 1 by simp, one_smul] at h
  simp_rw [neg_smul, one_smul] at h
  rw [integral_neg, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h

/-- Strict positivity of the Voronoi second moment in positive ambient dimension. -/
theorem voronoiSecondMoment_pos (hdim : 0 < Module.finrank ℝ E) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : 0 < voronoiSecondMoment L := by
  obtain ⟨Q, hQ⟩ := exists_isMinDistQuantizer L
  rw [← hQ.quantizerSecondMoment_eq_voronoiSecondMoment]
  exact quantizerSecondMoment_pos hdim hQ.toIsLatticeQuantizer
    ((integrableOn_norm_sq_voronoiCell L).congr_set_ae hQ.quantizerRegion_ae_eq_voronoiCell)

/-- Strict positivity of the Voronoi NSM in positive ambient dimension. -/
theorem voronoiNSM_pos (hdim : 0 < Module.finrank ℝ E) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : 0 < voronoiNSM L :=
  div_pos (voronoiSecondMoment_pos hdim L) (mul_pos (Nat.cast_pos.mpr hdim) (Real.rpow_pos_of_pos
    (by rw [ZLattice.volume_voronoiCell_eq_covolume]; exact ZLattice.covolume_pos L volume) _))

end GeneralSpace

section CoordinateCorrelation
variable {n : ℕ}

/-- Canonical Voronoi correlation matrix `R(L)_{ij} = (∫_{V(L)} x_i x_j dx) / vol(V(L))`. -/
def voronoiCorrelationMatrix (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (∫ x in ZLattice.voronoiCell L, x i * x j) /
    volume.real (ZLattice.voronoiCell L)

/-- Definitional unfolding of `PaperLib.InformationTheory.voronoiCorrelationMatrix`. -/
theorem voronoiCorrelationMatrix_def (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    voronoiCorrelationMatrix L = Matrix.of fun i j ↦
      (∫ x in ZLattice.voronoiCell L, x i * x j) / volume.real (ZLattice.voronoiCell L) := by rfl

@[simp, grind =] theorem voronoiCorrelationMatrix_apply
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    voronoiCorrelationMatrix L i j =
      (∫ x in ZLattice.voronoiCell L, x i * x j) / volume.real (ZLattice.voronoiCell L) := by rfl

/-- Integrability of coordinate products `x_i * x_j` on `ZLattice.voronoiCell L`. -/
theorem integrableOn_mul_coords_voronoiCell (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] (i j : Fin n) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) (ZLattice.voronoiCell L) volume :=
  integrableOn_mul_coords_of_norm_sq (integrableOn_norm_sq_voronoiCell L) i j

/-- Every minimum-distance quantizer shares the canonical Voronoi correlation matrix `R(L)`. -/
theorem IsMinDistQuantizer.quantizerCorrelationMatrix_eq_voronoiCorrelationMatrix
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hQ : IsMinDistQuantizer L Q) :
    quantizerCorrelationMatrix Q = voronoiCorrelationMatrix L := by
  have hae := hQ.quantizerRegion_ae_eq_voronoiCell
  ext i j; simp only [quantizerCorrelationMatrix_apply, voronoiCorrelationMatrix_apply,
    setIntegral_congr_set hae, measureReal_congr hae]

/-- Symmetry of the Voronoi correlation matrix `R(L)`. -/
theorem isSymm_voronoiCorrelationMatrix (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    (voronoiCorrelationMatrix L).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, voronoiCorrelationMatrix_apply, mul_comm]

/-- Trace identity `tr R(L) = E(L)` for the Voronoi correlation matrix. -/
theorem trace_voronoiCorrelationMatrix (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (voronoiCorrelationMatrix L).trace = voronoiSecondMoment L := by
  have hQ := isMinDistQuantizer_lexVoronoiQuantizer L
  rw [← hQ.quantizerCorrelationMatrix_eq_voronoiCorrelationMatrix,
    ← hQ.quantizerSecondMoment_eq_voronoiSecondMoment]
  exact trace_quantizerCorrelationMatrix
    ((integrableOn_norm_sq_voronoiCell L).congr_set_ae hQ.quantizerRegion_ae_eq_voronoiCell)

/-- Positive definiteness of the Voronoi correlation matrix `R(L)` for a full discrete lattice. -/
theorem posDef_voronoiCorrelationMatrix (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] : (voronoiCorrelationMatrix L).PosDef := by
  have hQ := isMinDistQuantizer_lexVoronoiQuantizer L
  rw [← hQ.quantizerCorrelationMatrix_eq_voronoiCorrelationMatrix]
  exact posDef_quantizerCorrelationMatrix hQ.toIsLatticeQuantizer
    ((integrableOn_norm_sq_voronoiCell L).congr_set_ae hQ.quantizerRegion_ae_eq_voronoiCell)

end CoordinateCorrelation
end VoronoiMoments
end VoronoiQuantizer
end PaperLib.InformationTheory
end
