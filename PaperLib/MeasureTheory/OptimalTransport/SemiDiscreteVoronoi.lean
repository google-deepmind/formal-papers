module

public import PaperLib.MeasureTheory.OptimalTransport.QuantizationCoupling
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Semi-Discrete Wasserstein Quantization and Voronoi Partition Optimality

This module develops semi-discrete optimal transport and Voronoi partition quantization on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, building directly on
`TauCeti.wassersteinEDist`, `TauCeti.wassersteinQuantizationError`, `TauCeti.HasFiniteMoment`,
`MeasureTheory.quantizedMeasure`, and `MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment`:

1. **Voronoi partition cells and Euclidean bisector nullity**: on any pseudometric space `X`, given
   an ambient set `Ω : Set X` and finite generator set `S : Finset X`, `MeasureTheory.voronoiCellIn`
   defines the closed Voronoi cell restricted to `Ω`, and `MeasureTheory.disjointVoronoiCellIn`
   breaks distance ties deterministically via `WellOrderingRel` to produce a pairwise disjoint
   Borel measurable partition covering `Ω` and contained in the closed cells. Whenever pairwise
   bisectors `{x ∈ Ω | dist x z = dist x w}` (`w ≠ z`) are `μ`-null, closed and disjointified
   Voronoi cells agree `μ`-almost everywhere. On any finite-dimensional real inner product space
   `E` (and in particular `EuclideanSpace ℝ (Fin d)`), distinct-point bisectors are proper affine
   hyperplanes and therefore have Lebesgue measure `0` (`MeasureTheory.volume_bisector_eq_zero`),
   giving `μ`-almost-everywhere agreement for every `μ ≪ volume`.
2. **Fixed-generator optimal mass allocation and Voronoi distortion**: for `1 ≤ p` (`p : ℝ`), a
   probability measure `μ` with finite `p`-moment supported on a measurable set `Ω` (`μ Ωᶜ = 0`),
   and a nonempty generator set `S : Finset X`, `MeasureTheory.voronoiQuantizedMeasure` assigns
   each generator `z ∈ S` the mass of its disjointified Voronoi cell. We prove the exact
   `p`-Wasserstein identity equating `(W_p(μ, voronoiQuantizedMeasure Ω S μ)).toReal ^ p` with
   `∫ x in Ω, (S.inf' hS fun z ↦ dist x z) ^ p ∂μ` and with the cellwise distortion sum over
   `disjointVoronoiCellIn Ω S z` (and `voronoiCellIn Ω S z` under null bisectors), global
   optimality over all probability measures carried by `S` (in particular over nonnegative
   probability weights on `S`), and the fact that the infimum over strictly positive probability
   weights on `S` attains the same optimal value via convex mixing with the uniform law on `S`.
3. **$N$-point quantization equivalence**: we express
   `(TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ).toReal ^ p` as the infimum of
   the Voronoi `p`-distortion over nonempty `S : Finset X` with `S.card ≤ N`, and—whenever `Ω`
   contains at least `N` points (in particular, any nonempty open convex set in
   `EuclideanSpace ℝ (Fin d)` with `1 ≤ d`, `1 ≤ N`)—over exact `N`-element subsets `S ⊆ Ω`.
4. **Non-vacuity and sharpness witnesses**: concrete positive and negative witnesses on `ℝ` and
   `EuclideanSpace ℝ (Fin 1)` exhibiting exact Voronoi cells, bisector nullity, optimal mass
   allocation strictly beating non-optimal weights, and sharp `N`-point quantization.

## Main declarations

- `MeasureTheory.voronoiCellIn`, `MeasureTheory.voronoiCellIn_def`,
  `MeasureTheory.mem_voronoiCellIn_iff`, `MeasureTheory.voronoiCellIn_subset`,
  `MeasureTheory.measurableSet_voronoiCellIn`, `MeasureTheory.biUnion_voronoiCellIn`,
  `MeasureTheory.dist_eq_inf'_of_mem_voronoiCellIn`.
- `MeasureTheory.disjointVoronoiCellIn`, `MeasureTheory.disjointVoronoiCellIn_def`,
  `MeasureTheory.mem_disjointVoronoiCellIn_iff`, `MeasureTheory.disjointVoronoiCellIn_subset`,
  `MeasureTheory.disjointVoronoiCellIn_subset_ambient`,
  `MeasureTheory.measurableSet_disjointVoronoiCellIn`,
  `MeasureTheory.pairwiseDisjoint_disjointVoronoiCellIn`,
  `MeasureTheory.biUnion_disjointVoronoiCellIn`,
  `MeasureTheory.voronoiCellIn_ae_eq_disjointVoronoiCellIn`,
  `MeasureTheory.measure_voronoiCellIn_eq_disjointVoronoiCellIn`.
- `MeasureTheory.bisector_eq_affineSubspace`, `MeasureTheory.addHaar_bisector_eq_zero`,
  `MeasureTheory.volume_bisector_eq_zero`, `MeasureTheory.volume_bisector_euclidean_eq_zero`,
  `MeasureTheory.voronoiCellIn_ae_eq_disjointVoronoiCellIn_of_absolutelyContinuous`.
- `MeasureTheory.voronoiQuantizedMeasure`, `MeasureTheory.voronoiQuantizedMeasure_def`,
  `MeasureTheory.voronoiQuantizedMeasure_eq_quantizedMeasure`,
  `MeasureTheory.voronoiQuantizedMeasure_eq_sum_voronoiCellIn`,
  `MeasureTheory.isProbabilityMeasure_voronoiQuantizedMeasure`,
  `MeasureTheory.voronoiQuantizedMeasure_compl_eq_zero`,
  `MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_eq_eLpNorm_infEDist`,
  `MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'`,
  `MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn`,
  `MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_voronoiCellIn`,
  `MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_le`,
  `MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_le_weighted`,
  `MeasureTheory.iInf_pos_weights_wassersteinEDist_eq_voronoiQuantizedMeasure`.
- `MeasureTheory.wassersteinQuantizationError_toReal_rpow_eq_iInf_disjointVoronoiCellIn`,
  `MeasureTheory.wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq`,
  `MeasureTheory.wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq_univ`,
  `MeasureTheory.wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq_of_isConvex_euclidean`,
  `MeasureTheory.wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq_of_isOpen_euclidean`.
- `MeasureTheory.exists_voronoiQuantizedMeasure_real_witness`,
  `MeasureTheory.exists_nonoptimal_weight_strict_ineq_witness`,
  `MeasureTheory.exists_euclidean_bisector_null_witness`.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Voronoi partition cells and Euclidean bisector nullity -/

section VoronoiCells

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed Voronoi cell of a generator `z` relative to a finite generator set `S` restricted to an
ambient set `Ω`: `{x ∈ Ω | ∀ w ∈ S, dist x z ≤ dist x w}`. -/
def voronoiCellIn (Ω : Set X) (S : Finset X) (z : X) : Set X :=
  {x ∈ Ω | ∀ w ∈ S, dist x z ≤ dist x w}

/-- Definitional equation for `MeasureTheory.voronoiCellIn`. -/
theorem voronoiCellIn_def (Ω : Set X) (S : Finset X) (z : X) :
    voronoiCellIn Ω S z = {x ∈ Ω | ∀ w ∈ S, dist x z ≤ dist x w} :=
  rfl

@[simp, grind =]
theorem mem_voronoiCellIn_iff {Ω : Set X} {S : Finset X} {z x : X} :
    x ∈ voronoiCellIn Ω S z ↔ x ∈ Ω ∧ ∀ w ∈ S, dist x z ≤ dist x w :=
  Iff.rfl

/-- Every closed Voronoi cell restricted to `Ω` is contained in `Ω`. -/
theorem voronoiCellIn_subset (Ω : Set X) (S : Finset X) (z : X) :
    voronoiCellIn Ω S z ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- On a Borel measurable pseudometric space, `voronoiCellIn Ω S z` is measurable whenever `Ω` is
measurable. -/
theorem measurableSet_voronoiCellIn [MeasurableSpace X] [OpensMeasurableSpace X] {Ω : Set X}
    (hΩ : MeasurableSet Ω) (S : Finset X) (z : X) :
    MeasurableSet (voronoiCellIn Ω S z) := by
  have heq : voronoiCellIn Ω S z = Ω ∩ ⋂ w ∈ S, {x : X | dist x z ≤ dist x w} := by
    ext x; simp [mem_voronoiCellIn_iff]
  rw [heq]
  exact hΩ.inter (Finset.measurableSet_biInter S fun w _ ↦
    (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet)

/-- The closed Voronoi cells over a nonempty finite generator set `S` cover `Ω`. -/
theorem biUnion_voronoiCellIn (Ω : Set X) {S : Finset X} (hS : S.Nonempty) :
    ⋃ z ∈ S, voronoiCellIn Ω S z = Ω := by
  ext x
  simp only [mem_iUnion, exists_prop, mem_voronoiCellIn_iff]
  refine ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  obtain ⟨z, hzS, hzmin⟩ := S.exists_min_image (fun w ↦ dist x w) hS
  exact ⟨z, hzS, hx, hzmin⟩

/-- Every point `x` in the closed Voronoi cell of `z ∈ S` attains the minimum distance to `S`. -/
theorem dist_eq_inf'_of_mem_voronoiCellIn {Ω : Set X} {S : Finset X} (hS : S.Nonempty)
    {z x : X} (hz : z ∈ S) (hx : x ∈ voronoiCellIn Ω S z) :
    dist x z = S.inf' hS fun w ↦ dist x w :=
  le_antisymm (Finset.le_inf' hS (fun w ↦ dist x w) fun w hw ↦ hx.2 w hw)
    (Finset.inf'_le (fun w ↦ dist x w) hz)

/-- Deterministically disjointified Borel Voronoi cell of `z` relative to `S` inside `Ω`,
breaking distance ties using `WellOrderingRel` on `X`. -/
def disjointVoronoiCellIn (Ω : Set X) (S : Finset X) (z : X) : Set X :=
  {x ∈ Ω | (∀ w ∈ S, dist x z ≤ dist x w) ∧
    ∀ w ∈ S, dist x w = dist x z → ¬ WellOrderingRel w z}

/-- Definitional equation for `MeasureTheory.disjointVoronoiCellIn`. -/
theorem disjointVoronoiCellIn_def (Ω : Set X) (S : Finset X) (z : X) :
    disjointVoronoiCellIn Ω S z =
      {x ∈ Ω | (∀ w ∈ S, dist x z ≤ dist x w) ∧
        ∀ w ∈ S, dist x w = dist x z → ¬ WellOrderingRel w z} :=
  rfl

@[simp, grind =]
theorem mem_disjointVoronoiCellIn_iff {Ω : Set X} {S : Finset X} {z x : X} :
    x ∈ disjointVoronoiCellIn Ω S z ↔
      x ∈ Ω ∧ (∀ w ∈ S, dist x z ≤ dist x w) ∧
        ∀ w ∈ S, dist x w = dist x z → ¬ WellOrderingRel w z :=
  Iff.rfl

/-- Every disjointified Voronoi cell is contained in the corresponding closed Voronoi cell. -/
theorem disjointVoronoiCellIn_subset (Ω : Set X) (S : Finset X) (z : X) :
    disjointVoronoiCellIn Ω S z ⊆ voronoiCellIn Ω S z :=
  fun _ hx ↦ ⟨hx.1, hx.2.1⟩

/-- Every disjointified Voronoi cell restricted to `Ω` is contained in `Ω`. -/
theorem disjointVoronoiCellIn_subset_ambient (Ω : Set X) (S : Finset X) (z : X) :
    disjointVoronoiCellIn Ω S z ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- On a Borel measurable pseudometric space, `disjointVoronoiCellIn Ω S z` is measurable whenever
`Ω` is measurable. -/
theorem measurableSet_disjointVoronoiCellIn [MeasurableSpace X] [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (S : Finset X) (z : X) :
    MeasurableSet (disjointVoronoiCellIn Ω S z) := by
  classical
  have heq : disjointVoronoiCellIn Ω S z =
      voronoiCellIn Ω S z ∩
        ⋂ w ∈ S, if WellOrderingRel w z then {x : X | dist x w ≠ dist x z} else Set.univ := by
    ext x
    simp only [mem_disjointVoronoiCellIn_iff, mem_inter_iff, mem_voronoiCellIn_iff, mem_iInter]
    constructor
    · rintro ⟨hxΩ, hmin, htie⟩
      refine ⟨⟨hxΩ, hmin⟩, fun w hw ↦ ?_⟩
      by_cases hrel : WellOrderingRel w z
      · simp only [hrel, ↓reduceIte, mem_ofPred_eq]
        exact fun heq ↦ htie w hw heq hrel
      · simp [hrel]
    · rintro ⟨⟨hxΩ, hmin⟩, htie⟩
      refine ⟨hxΩ, hmin, fun w hw heq hrel ↦ ?_⟩
      have h := htie w hw
      simp only [hrel, ↓reduceIte, mem_ofPred_eq] at h
      exact h heq
  rw [heq]
  refine (measurableSet_voronoiCellIn hΩ S z).inter (Finset.measurableSet_biInter S fun w _ ↦ ?_)
  by_cases hrel : WellOrderingRel w z
  · simp only [hrel, ↓reduceIte]
    exact (isClosed_eq (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).isOpen_compl.measurableSet
  · simp [hrel]

/-- Distinct generators in `S` have disjoint `disjointVoronoiCellIn` cells. -/
theorem pairwiseDisjoint_disjointVoronoiCellIn (Ω : Set X) (S : Finset X) :
    (S : Set X).PairwiseDisjoint (disjointVoronoiCellIn Ω S) := by
  intro z₁ hz₁ z₂ hz₂ hne
  refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
  have hdist : dist x z₁ = dist x z₂ :=
    le_antisymm (hx₁.2.1 z₂ hz₂) (hx₂.2.1 z₁ hz₁)
  rcases trichotomous_of WellOrderingRel z₁ z₂ with h12 | rfl | h21
  · exact hx₂.2.2 z₁ hz₁ hdist h12
  · exact hne rfl
  · exact hx₁.2.2 z₂ hz₂ hdist.symm h21

/-- The disjointified Voronoi cells over a nonempty finite generator set `S` cover `Ω`. -/
theorem biUnion_disjointVoronoiCellIn (Ω : Set X) {S : Finset X} (hS : S.Nonempty) :
    ⋃ z ∈ S, disjointVoronoiCellIn Ω S z = Ω := by
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨_, _, hx⟩ ↦ hx.1, fun hxΩ ↦ ?_⟩
  let M : Set X := {z | z ∈ S ∧ ∀ w ∈ S, dist x z ≤ dist x w}
  have hMne : M.Nonempty := by
    obtain ⟨z, hzS, hzmin⟩ := S.exists_min_image (fun w ↦ dist x w) hS
    exact ⟨z, hzS, hzmin⟩
  let z := WellOrderingRel.isWellOrder.wf.min M hMne
  have hzM : z ∈ M := WellFounded.min_mem _ M hMne
  refine ⟨z, hzM.1, hxΩ, hzM.2, fun w hw heq hrel ↦ ?_⟩
  have hwM : w ∈ M := ⟨hw, fun u hu ↦ by rw [heq]; exact hzM.2 u hu⟩
  exact WellOrderingRel.isWellOrder.wf.not_lt_min M hwM hrel

/-- If every bisector `{x ∈ Ω | dist x z = dist x w}` for `w ∈ S`, `w ≠ z` has `μ`-measure zero,
then the closed Voronoi cell `voronoiCellIn Ω S z` agrees `μ`-almost everywhere with
`disjointVoronoiCellIn Ω S z`. -/
theorem voronoiCellIn_ae_eq_disjointVoronoiCellIn [MeasurableSpace X] {μ : Measure X}
    {Ω : Set X} {S : Finset X} {z : X}
    (hbis : ∀ w ∈ S, w ≠ z → μ {x ∈ Ω | dist x z = dist x w} = 0) :
    voronoiCellIn Ω S z =ᵐ[μ] disjointVoronoiCellIn Ω S z := by
  classical
  rw [ae_eq_set]
  refine ⟨?_, measure_mono_null (sdiff_eq_empty.2 (disjointVoronoiCellIn_subset Ω S z)).subset
    measure_empty⟩
  have hsub : voronoiCellIn Ω S z \ disjointVoronoiCellIn Ω S z ⊆
      ⋃ w ∈ S.erase z, {x ∈ Ω | dist x z = dist x w} := by
    intro x ⟨hxV, hxnot⟩
    rw [mem_disjointVoronoiCellIn_iff] at hxnot
    push Not at hxnot
    obtain ⟨w, hwS, heq, hrel⟩ := hxnot hxV.1 hxV.2
    have hwne : w ≠ z := fun h ↦ (irrefl_of WellOrderingRel z) (h ▸ hrel)
    exact mem_iUnion₂.2 ⟨w, Finset.mem_erase.2 ⟨hwne, hwS⟩, hxV.1, heq.symm⟩
  refine measure_mono_null hsub ?_
  refine le_antisymm ?_ zero_le
  refine (measure_biUnion_finset_le (S.erase z) fun w ↦ {x ∈ Ω | dist x z = dist x w}).trans ?_
  exact le_of_eq <| Finset.sum_eq_zero fun w hw ↦
    hbis w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)

/-- Under null bisectors, closed and disjointified Voronoi cells have the same `μ`-measure. -/
theorem measure_voronoiCellIn_eq_disjointVoronoiCellIn [MeasurableSpace X] {μ : Measure X}
    {Ω : Set X} {S : Finset X} {z : X}
    (hbis : ∀ w ∈ S, w ≠ z → μ {x ∈ Ω | dist x z = dist x w} = 0) :
    μ (voronoiCellIn Ω S z) = μ (disjointVoronoiCellIn Ω S z) :=
  measure_congr (voronoiCellIn_ae_eq_disjointVoronoiCellIn hbis)

end VoronoiCells

/-! ### 2. Bisector hyperplanes and Lebesgue nullity in Euclidean spaces -/

section EuclideanBisector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, the equidistant bisector `{x : E | dist x z = dist x w}` of two
points `z ≠ w` is a proper affine subspace (an affine hyperplane orthogonal to `z - w`). -/
theorem bisector_eq_affineSubspace {z w : E} (hzw : z ≠ w) :
    ∃ A : AffineSubspace ℝ E, A ≠ ⊤ ∧ {x : E | dist x z = dist x w} = (A : Set E) := by
  let L : E →ₗ[ℝ] ℝ := innerSL ℝ (z - w)
  let c : ℝ := (‖z‖ ^ 2 - ‖w‖ ^ 2) / 2
  have hchar : ∀ x : E, dist x z = dist x w ↔ L x = c := fun x ↦ by
    have hsq : dist x z = dist x w ↔ ‖x - z‖ ^ 2 = ‖x - w‖ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      exact ⟨fun h ↦ by rw [h], fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h⟩
    rw [hsq, norm_sub_sq_real, norm_sub_sq_real]
    have hL : L x = ⟪z - w, x⟫_ℝ := rfl
    rw [hL, inner_sub_left, real_inner_comm z x, real_inner_comm w x]
    dsimp only [c]
    constructor <;> intro h <;> linarith
  let m : E := (2 : ℝ)⁻¹ • (z + w)
  have hm : L m = c := by
    have hL : L m = ⟪z - w, (2 : ℝ)⁻¹ • (z + w)⟫_ℝ := rfl
    rw [hL, inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w z]
    dsimp only [c]; ring
  let A : AffineSubspace ℝ E := AffineSubspace.mk' m (LinearMap.ker L)
  refine ⟨A, ?_, ?_⟩
  · intro htop
    have hmem : m + (z - w) ∈ A := htop ▸ AffineSubspace.mem_top ℝ E _
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at hmem
    have hnorm : ‖z - w‖ ^ 2 = 0 := by
      have hL : L (z - w) = ⟪z - w, z - w⟫_ℝ := rfl
      rw [← real_inner_self_eq_norm_sq, ← hL]
      exact hmem
    exact hzw (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)))
  · ext x
    rw [mem_ofPred_eq, hchar, SetLike.mem_coe, AffineSubspace.mem_mk',
      vsub_eq_sub, LinearMap.mem_ker, map_sub, hm, sub_eq_zero]

/-- In any finite-dimensional real inner product space, every distinct-point bisector has measure
zero under any additive Haar measure. -/
theorem addHaar_bisector_eq_zero [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {z w : E} (hzw : z ≠ w) :
    μ {x : E | dist x z = dist x w} = 0 := by
  obtain ⟨A, hAtop, hAeq⟩ := bisector_eq_affineSubspace hzw
  rw [hAeq]
  exact Measure.addHaar_affineSubspace μ A hAtop

/-- In any finite-dimensional real inner product space, every distinct-point bisector has Lebesgue
volume zero. -/
theorem volume_bisector_eq_zero [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {z w : E} (hzw : z ≠ w) :
    volume {x : E | dist x z = dist x w} = 0 :=
  addHaar_bisector_eq_zero volume hzw

/-- On `EuclideanSpace ℝ (Fin d)`, the equidistant bisector of any two distinct points `z ≠ w` has
Lebesgue volume `0`. -/
theorem volume_bisector_euclidean_eq_zero {d : ℕ} {z w : EuclideanSpace ℝ (Fin d)} (hzw : z ≠ w) :
    volume {x : EuclideanSpace ℝ (Fin d) | dist x z = dist x w} = 0 :=
  addHaar_bisector_eq_zero volume hzw

/-- For any measure `μ ≪ volume` on `EuclideanSpace ℝ (Fin d)`, closed and disjointified Voronoi
cells restricted to any ambient set `Ω` agree `μ`-almost everywhere. -/
theorem voronoiCellIn_ae_eq_disjointVoronoiCellIn_of_absolutelyContinuous {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (S : Finset (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    voronoiCellIn Ω S z =ᵐ[μ] disjointVoronoiCellIn Ω S z :=
  voronoiCellIn_ae_eq_disjointVoronoiCellIn fun _ _ hwz ↦
    hμ (measure_mono_null (fun _ hx ↦ hx.2) (volume_bisector_euclidean_eq_zero hwz.symm))

end EuclideanBisector

/-! ### 3. Fixed-generator optimal mass allocation and semi-discrete quantization -/

section SemiDiscreteVoronoi

variable {X : Type*} [PseudoMetricSpace X]

private lemma biUnion_subtype_disjointVoronoiCellIn (Ω : Set X) {S : Finset X} (hS : S.Nonempty) :
    (⋃ z : S, disjointVoronoiCellIn Ω S z.val) = Ω := by
  rw [← biUnion_disjointVoronoiCellIn Ω hS]
  ext x
  simp [mem_iUnion, Subtype.exists]

private lemma pairwise_disjoint_subtype_disjointVoronoiCellIn (Ω : Set X) (S : Finset X) :
    Pairwise (Disjoint on fun z : S ↦ disjointVoronoiCellIn Ω S z.val) := fun _ _ hne ↦
  pairwiseDisjoint_disjointVoronoiCellIn Ω S (by exact Subtype.coe_prop _)
    (by exact Subtype.coe_prop _) (Subtype.coe_ne_coe.2 hne)

private lemma infEDist_eq_ofReal_inf' {S : Finset X} (hS : S.Nonempty) (x : X) :
    Metric.infEDist x (S : Set X) = ENNReal.ofReal (S.inf' hS fun z ↦ dist x z) := by
  obtain ⟨z₀, hz₀, hmin⟩ := S.exists_min_image (fun z ↦ dist x z) hS
  have hinf : S.inf' hS (fun z ↦ dist x z) = dist x z₀ :=
    le_antisymm (Finset.inf'_le (fun z ↦ dist x z) hz₀) (Finset.le_inf' hS _ hmin)
  rw [hinf, ← edist_dist]
  refine le_antisymm (Metric.infEDist_le_edist_of_mem hz₀) (Metric.le_infEDist.2 fun w hw ↦ ?_)
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (hmin w hw)

private lemma inf'_dist_nonneg {S : Finset X} (hS : S.Nonempty) (x : X) :
    0 ≤ S.inf' hS fun z ↦ dist x z :=
  Finset.le_inf' hS _ fun _ _ ↦ dist_nonneg

private lemma continuous_inf'_dist {S : Finset X} (hS : S.Nonempty) :
    Continuous fun x : X ↦ S.inf' hS fun z ↦ dist x z := by
  induction S using Finset.cons_induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | cons a t hat ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using continuous_id.dist continuous_const
      · have heq : (fun x : X ↦ (Finset.cons a t hat).inf' hS fun z ↦ dist x z) =
            fun x : X ↦ min (dist x a) (t.inf' ht fun z ↦ dist x z) := by
          ext x; exact Finset.inf'_cons ht (fun z ↦ dist x z)
        rw [heq]
        exact (continuous_id.dist continuous_const).min (ih ht)

omit [PseudoMetricSpace X] in
private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace X] (s : Finset α)
    (ν : α → Measure X) (t : Set X) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a b ha ih => simp [Finset.sum_insert ha, ih]

variable [MeasurableSpace X]

/-- Voronoi quantized measure associated with an ambient set `Ω`, finite generator set `S`, and
measure `μ`: `∑ z ∈ S, μ (disjointVoronoiCellIn Ω S z) • Measure.dirac z`. -/
def voronoiQuantizedMeasure (Ω : Set X) (S : Finset X) (μ : Measure X) : Measure X :=
  ∑ z ∈ S, μ (disjointVoronoiCellIn Ω S z) • Measure.dirac z

/-- Definitional equation for `MeasureTheory.voronoiQuantizedMeasure`. -/
theorem voronoiQuantizedMeasure_def (Ω : Set X) (S : Finset X) (μ : Measure X) :
    voronoiQuantizedMeasure Ω S μ =
      ∑ z ∈ S, μ (disjointVoronoiCellIn Ω S z) • Measure.dirac z :=
  rfl

/-- Identifies `voronoiQuantizedMeasure Ω S μ` with `quantizedMeasure` indexed by the subtype
`S` using disjointified Voronoi cells. -/
theorem voronoiQuantizedMeasure_eq_quantizedMeasure (Ω : Set X) (S : Finset X) (μ : Measure X) :
    voronoiQuantizedMeasure Ω S μ =
      quantizedMeasure μ (fun z : S ↦ disjointVoronoiCellIn Ω S z.val) Subtype.val := by
  rw [voronoiQuantizedMeasure_def, quantizedMeasure_def, ← Finset.sum_coe_sort S]

/-- When all pairwise bisectors on `Ω` have `μ`-measure zero, `voronoiQuantizedMeasure Ω S μ`
coincides with `∑ z ∈ S, μ (voronoiCellIn Ω S z) • Measure.dirac z`. -/
theorem voronoiQuantizedMeasure_eq_sum_voronoiCellIn {Ω : Set X} {S : Finset X} {μ : Measure X}
    (hbis : ∀ z ∈ S, ∀ w ∈ S, w ≠ z → μ {x ∈ Ω | dist x z = dist x w} = 0) :
    voronoiQuantizedMeasure Ω S μ =
      ∑ z ∈ S, μ (voronoiCellIn Ω S z) • Measure.dirac z := by
  rw [voronoiQuantizedMeasure_def]
  exact Finset.sum_congr rfl fun z hz ↦ by
    rw [measure_voronoiCellIn_eq_disjointVoronoiCellIn (hbis z hz)]

/-- If `μ` is a probability measure supported on a measurable set `Ω` (`μ Ωᶜ = 0`) and `S` is
nonempty, then `voronoiQuantizedMeasure Ω S μ` is a probability measure. -/
theorem isProbabilityMeasure_voronoiQuantizedMeasure [OpensMeasurableSpace X] {Ω : Set X}
    (hΩ : MeasurableSet Ω) {S : Finset X} (hS : S.Nonempty) {μ : Measure X}
    [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0) :
    IsProbabilityMeasure (voronoiQuantizedMeasure Ω S μ) := by
  rw [voronoiQuantizedMeasure_eq_quantizedMeasure]
  exact isProbabilityMeasure_quantizedMeasure
    (fun z ↦ measurableSet_disjointVoronoiCellIn hΩ S z.val)
    (pairwise_disjoint_subtype_disjointVoronoiCellIn Ω S)
    (by rwa [biUnion_subtype_disjointVoronoiCellIn Ω hS]) Subtype.val

/-- `voronoiQuantizedMeasure Ω S μ` is supported on `S` (assigns measure `0` to `(S : Set X)ᶜ`). -/
theorem voronoiQuantizedMeasure_compl_eq_zero [MeasurableSingletonClass X] (Ω : Set X)
    (S : Finset X) (μ : Measure X) :
    voronoiQuantizedMeasure Ω S μ ((S : Set X)ᶜ) = 0 := by
  rw [voronoiQuantizedMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' z S.measurableSet.compl,
    indicator_of_notMem (by simp [hz]), mul_zero]

section VoronoiOptimal

variable [OpensMeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
private lemma integrable_inf'_dist_rpow {p : ℝ} (hp : 1 ≤ p) {S : Finset X} (hS : S.Nonempty)
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    Integrable (fun x : X ↦ (S.inf' hS fun z ↦ dist x z) ^ p) μ := by
  have ⟨z₀, hz₀⟩ := hS
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hint : Integrable (fun x : X ↦ dist x z₀ ^ p) μ :=
    integrable_dist_rpow_of_hasFiniteMoment hμ hp0 (by simp [ENNReal.toReal_ofReal hp0]) z₀
  refine hint.mono' ((continuous_inf'_dist hS).measurable.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (inf'_dist_nonneg hS x) p)]
  exact Real.rpow_le_rpow (inf'_dist_nonneg hS x) (Finset.inf'_le (fun z ↦ dist x z) hz₀) hp0

/-- Exact `p`-Wasserstein distance (`0 < p < ∞`) between `μ` and `voronoiQuantizedMeasure Ω S μ`:
it equals the `L^p(μ)` seminorm of `x ↦ Metric.infEDist x S`. -/
theorem wassersteinEDist_voronoiQuantizedMeasure_eq_eLpNorm_infEDist {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hq : q ≠ ∞) {Ω : Set X} (hΩ : MeasurableSet Ω) {S : Finset X}
    (hS : S.Nonempty) {μ : Measure X} [IsFiniteMeasure μ] (hμΩ : μ Ωᶜ = 0) :
    TauCeti.wassersteinEDist q μ (voronoiQuantizedMeasure Ω S μ) =
      eLpNorm (fun x ↦ Metric.infEDist x (S : Set X)) q μ := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  refine le_antisymm ?_
    (TauCeti.eLpNorm_infEDist_le_wassersteinEDist
      (mem_ae_iff.2 (voronoiQuantizedMeasure_compl_eq_zero Ω S μ)) q)
  refine (ENNReal.rpow_le_rpow_iff hq_pos).1 ?_
  rw [voronoiQuantizedMeasure_eq_quantizedMeasure]
  have hcover : μ (⋃ z : S, disjointVoronoiCellIn Ω S z.val)ᶜ = 0 := by
    rwa [biUnion_subtype_disjointVoronoiCellIn Ω hS]
  have hle := wassersteinEDist_quantizedMeasure_rpow_le hq0 hq
    (fun z : S ↦ measurableSet_disjointVoronoiCellIn hΩ S z.val)
    (pairwise_disjoint_subtype_disjointVoronoiCellIn Ω S) hcover Subtype.val
  refine hle.trans_eq ?_
  rw [TauCeti.eLpNorm_rpow_eq_lintegral hq0 hq
    (Metric.continuous_infEDist (s := (S : Set X))).measurable.aemeasurable]
  have hres : μ.restrict (⋃ z : S, disjointVoronoiCellIn Ω S z.val) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hcover)
  have hcell : ∀ z : S,
      ∫⁻ x in disjointVoronoiCellIn Ω S z.val, edist x z.val ^ q.toReal ∂μ =
        ∫⁻ x in disjointVoronoiCellIn Ω S z.val, Metric.infEDist x (S : Set X) ^ q.toReal ∂μ := by
    intro z
    refine setLIntegral_congr_fun (measurableSet_disjointVoronoiCellIn hΩ S z.val) fun x hx ↦ ?_
    have hdist : edist x z.val = Metric.infEDist x (S : Set X) := by
      refine le_antisymm (Metric.le_infEDist.2 fun w hw ↦ ?_)
          (Metric.infEDist_le_edist_of_mem z.property)
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hx.2.1 w hw)
    rw [hdist]
  simp_rw [hcell]
  rw [Finset.sum_coe_sort S fun z ↦
      ∫⁻ x in disjointVoronoiCellIn Ω S z, Metric.infEDist x (S : Set X) ^ q.toReal ∂μ,
    ← lintegral_biUnion_finset (pairwiseDisjoint_disjointVoronoiCellIn Ω S)
      (fun z _ ↦ measurableSet_disjointVoronoiCellIn hΩ S z),
    biUnion_disjointVoronoiCellIn Ω hS,
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμΩ)]

/-- Exact real `p`-th power Wasserstein formula for `voronoiQuantizedMeasure Ω S μ` as the set
integral of `(S.inf' hS fun z ↦ dist x z) ^ p` over `Ω`. -/
theorem wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set X} (hΩ : MeasurableSet Ω) {S : Finset X} (hS : S.Nonempty)
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hμΩ : μ Ωᶜ = 0) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (voronoiQuantizedMeasure Ω S μ)).toReal ^ p =
      ∫ x in Ω, (S.inf' hS fun z ↦ dist x z) ^ p ∂μ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [wassersteinEDist_voronoiQuantizedMeasure_eq_eLpNorm_infEDist hq0 hqtop hΩ hS hμΩ]
  have hpow :
      eLpNorm (fun x ↦ Metric.infEDist x (S : Set X)) (ENNReal.ofReal p) μ ^ p =
        ENNReal.ofReal (∫ x, (S.inf' hS fun z ↦ dist x z) ^ p ∂μ) := by
    have hm : AEMeasurable (fun x : X ↦ Metric.infEDist x (S : Set X)) μ :=
      (Metric.continuous_infEDist (s := (S : Set X))).measurable.aemeasurable
    have hlp := TauCeti.eLpNorm_rpow_eq_lintegral hq0 hqtop hm
    rw [ENNReal.toReal_ofReal hp_pos.le] at hlp
    rw [hlp, ofReal_integral_eq_lintegral_ofReal (integrable_inf'_dist_rpow hp hS hμ)
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (inf'_dist_nonneg hS x) p)]
    refine lintegral_congr fun x ↦ ?_
    rw [infEDist_eq_ofReal_inf' hS x,
      ENNReal.ofReal_rpow_of_nonneg (inf'_dist_nonneg hS x) hp_pos.le]
  have hres : μ.restrict Ω = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμΩ)
  rw [hres, ENNReal.toReal_rpow, hpow,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (inf'_dist_nonneg hS x) p)]

/-- Exact real `p`-th power Wasserstein formula for `voronoiQuantizedMeasure Ω S μ` as the sum of
cellwise `p`-distortions over `disjointVoronoiCellIn Ω S z`. -/
theorem wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set X} (hΩ : MeasurableSet Ω) {S : Finset X} (hS : S.Nonempty)
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hμΩ : μ Ωᶜ = 0) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (voronoiQuantizedMeasure Ω S μ)).toReal ^ p =
      ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ := by
  rw [wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf' hp hΩ hS hμ hμΩ]
  have hint := integrable_inf'_dist_rpow hp hS hμ
  calc
    ∫ x in Ω, (S.inf' hS fun z ↦ dist x z) ^ p ∂μ
        = ∫ x in ⋃ z : S, disjointVoronoiCellIn Ω S z.val, (S.inf' hS fun z ↦ dist x z) ^ p ∂μ := by
          rw [biUnion_subtype_disjointVoronoiCellIn Ω hS]
    _ = ∑ z : S, ∫ x in disjointVoronoiCellIn Ω S z.val, (S.inf' hS fun w ↦ dist x w) ^ p ∂μ :=
          integral_iUnion_fintype (fun z : S ↦ measurableSet_disjointVoronoiCellIn hΩ S z.val)
            (pairwise_disjoint_subtype_disjointVoronoiCellIn Ω S) (fun _ ↦ hint.integrableOn)
    _ = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, (S.inf' hS fun w ↦ dist x w) ^ p ∂μ :=
          Finset.sum_coe_sort S fun z ↦
            ∫ x in disjointVoronoiCellIn Ω S z, (S.inf' hS fun w ↦ dist x w) ^ p ∂μ
    _ = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          refine setIntegral_congr_fun (measurableSet_disjointVoronoiCellIn hΩ S z) fun x hx ↦ ?_
          rw [dist_eq_inf'_of_mem_voronoiCellIn hS hz (disjointVoronoiCellIn_subset Ω S z hx)]

/-- Under null bisectors, the real `p`-th power Wasserstein distance to
`voronoiQuantizedMeasure Ω S μ` equals the sum of cellwise `p`-distortions over the closed
Voronoi cells `voronoiCellIn Ω S z`. -/
theorem wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_voronoiCellIn
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set X} (hΩ : MeasurableSet Ω) {S : Finset X} (hS : S.Nonempty)
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hμΩ : μ Ωᶜ = 0)
    (hbis : ∀ z ∈ S, ∀ w ∈ S, w ≠ z → μ {x ∈ Ω | dist x z = dist x w} = 0) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (voronoiQuantizedMeasure Ω S μ)).toReal ^ p =
      ∑ z ∈ S, ∫ x in voronoiCellIn Ω S z, dist x z ^ p ∂μ := by
  rw [wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
    hp hΩ hS hμ hμΩ]
  exact Finset.sum_congr rfl fun z hz ↦
    setIntegral_congr_set (voronoiCellIn_ae_eq_disjointVoronoiCellIn (hbis z hz)).symm

/-- **Fixed-generator mass optimality**: `voronoiQuantizedMeasure Ω S μ` minimizes
`TauCeti.wassersteinEDist q μ ν` (`0 < q < ∞`) over all measures `ν` carried by `S`
(`ν (S : Set X)ᶜ = 0`). -/
theorem wassersteinEDist_voronoiQuantizedMeasure_le {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {Ω : Set X} (hΩ : MeasurableSet Ω) {S : Finset X} (hS : S.Nonempty) {μ ν : Measure X}
    [IsFiniteMeasure μ] (hμΩ : μ Ωᶜ = 0) (hνS : ν (S : Set X)ᶜ = 0) :
    TauCeti.wassersteinEDist q μ (voronoiQuantizedMeasure Ω S μ) ≤
      TauCeti.wassersteinEDist q μ ν := by
  rw [wassersteinEDist_voronoiQuantizedMeasure_eq_eLpNorm_infEDist hq0 hq hΩ hS hμΩ]
  exact TauCeti.eLpNorm_infEDist_le_wassersteinEDist (mem_ae_iff.2 hνS) q

/-- **Optimal mass allocation over nonnegative weights on `S`**: for any weight function
`m : X → ℝ`, `voronoiQuantizedMeasure Ω S μ` achieves a Wasserstein distance at most that of
`∑ z ∈ S, ENNReal.ofReal (m z) • Measure.dirac z`. -/
theorem wassersteinEDist_voronoiQuantizedMeasure_le_weighted {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) {Ω : Set X} (hΩ : MeasurableSet Ω) {S : Finset X} (hS : S.Nonempty)
    {μ : Measure X} [IsFiniteMeasure μ] (hμΩ : μ Ωᶜ = 0) {m : X → ℝ} :
    TauCeti.wassersteinEDist q μ (voronoiQuantizedMeasure Ω S μ) ≤
      TauCeti.wassersteinEDist q μ (∑ z ∈ S, ENNReal.ofReal (m z) • Measure.dirac z) := by
  refine wassersteinEDist_voronoiQuantizedMeasure_le hq0 hq hΩ hS hμΩ ?_
  rw [finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' z S.measurableSet.compl,
    indicator_of_notMem (by simp [hz]), mul_zero]

/-- **Strict-positivity weight approximation**: on a second-countable pseudometric space, the
infimum of `TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (∑ z ∈ S, ENNReal.ofReal (m z) •
Measure.dirac z)` over strictly positive probability weights `m` on `S` (`∀ z ∈ S, 0 < m z`,
`∑ z ∈ S, m z = 1`) equals
`TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (voronoiQuantizedMeasure Ω S μ)`. -/
theorem iInf_pos_weights_wassersteinEDist_eq_voronoiQuantizedMeasure [SecondCountableTopology X]
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set X} (hΩ : MeasurableSet Ω) {S : Finset X} (hS : S.Nonempty)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hμΩ : μ Ωᶜ = 0) :
    (⨅ (m : X → ℝ) (_ : ∀ z ∈ S, 0 < m z) (_ : ∑ z ∈ S, m z = 1),
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (∑ z ∈ S, ENNReal.ofReal (m z) • Measure.dirac z)) =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (voronoiQuantizedMeasure Ω S μ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_
    (le_iInf₂ fun _ _ ↦ le_iInf fun _ ↦
      wassersteinEDist_voronoiQuantizedMeasure_le_weighted hq0 hqtop hΩ hS hμΩ)
  let ν₀ : Measure X := voronoiQuantizedMeasure Ω S μ
  let ν₁ : Measure X := ∑ z ∈ S, ENNReal.ofReal ((S.card : ℝ)⁻¹) • Measure.dirac z
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_voronoiQuantizedMeasure hΩ hS hμΩ
  have hν₁_prob : IsProbabilityMeasure ν₁ := by
    refine ⟨?_⟩
    rw [show ν₁ univ = ∑ z ∈ S, (ENNReal.ofReal ((S.card : ℝ)⁻¹) • Measure.dirac z) univ from
      finset_sum_measure_apply S _ univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
      Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_inv_cancel₀ hcard_pos.ne', ENNReal.ofReal_one]
  have ⟨z₀, _⟩ := hS
  have hν₁_compl : ν₁ (S : Set X)ᶜ = 0 := by
    rw [show ν₁ ((S : Set X)ᶜ) =
        ∑ z ∈ S, (ENNReal.ofReal ((S.card : ℝ)⁻¹) • Measure.dirac z) ((S : Set X)ᶜ) from
      finset_sum_measure_apply S _ _]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' z S.measurableSet.compl,
      indicator_of_notMem (by simp [hz]), mul_zero]
  have hν₁_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν₁ :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) z₀ (mem_ae_iff.2 hν₁_compl)
  have hW₁_ne_top : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν₁ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ).1
      hν₁_mom
  have hW₁_pow_ne_top : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν₁ ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp_pos.le hW₁_ne_top
  refine (ENNReal.rpow_le_rpow_iff hp_pos).1 ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let M : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν₁ ^ p).toReal + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.2 hδ
  let ε : ℝ := min (1 / 2) ((δ : ℝ) / M)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos hM_pos)
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεM_le : ε * (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν₁ ^ p).toReal ≤ (δ : ℝ) := by
    calc
      ε * (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν₁ ^ p).toReal
          ≤ ((δ : ℝ) / M) * M :=
            mul_le_mul (min_le_right _ _) (by linarith) ENNReal.toReal_nonneg
              (div_nonneg hδ_pos.le hM_pos.le)
      _ = (δ : ℝ) := div_mul_cancel₀ _ hM_pos.ne'
  let m : X → ℝ := fun z ↦
    (1 - ε) * (μ (disjointVoronoiCellIn Ω S z)).toReal + ε * (S.card : ℝ)⁻¹
  have hm_pos : ∀ z ∈ S, 0 < m z := fun _ _ ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
      (mul_pos hε_pos (inv_pos.2 hcard_pos))
  have hsum_cells : ∑ z ∈ S, (μ (disjointVoronoiCellIn Ω S z)).toReal = 1 := by
    have hsum : ∑ z ∈ S, μ (disjointVoronoiCellIn Ω S z) = 1 := by
      have h := measure_biUnion_finset (μ := μ) (s := S) (f := disjointVoronoiCellIn Ω S)
        (pairwiseDisjoint_disjointVoronoiCellIn Ω S)
        (fun z _ ↦ measurableSet_disjointVoronoiCellIn hΩ S z)
      rw [← h, biUnion_disjointVoronoiCellIn Ω hS]
      exact (prob_compl_eq_zero_iff hΩ).1 hμΩ
    rw [← ENNReal.toReal_sum fun z _ ↦ measure_ne_top μ _, hsum, ENNReal.toReal_one]
  have hm_sum : ∑ z ∈ S, m z = 1 := by
    simp only [m, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cells, mul_one, Finset.sum_const,
      nsmul_eq_mul]
    have hcard_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hcard_ne]
    ring
  have hmix : ∑ z ∈ S, ENNReal.ofReal (m z) • Measure.dirac z =
      ENNReal.ofReal (1 - ε) • ν₀ + ENNReal.ofReal ε • ν₁ := by
    simp only [ν₀, ν₁, voronoiQuantizedMeasure_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    rw [show m z = (1 - ε) * (μ (disjointVoronoiCellIn Ω S z)).toReal +
        ε * (S.card : ℝ)⁻¹ from rfl,
      ENNReal.ofReal_add (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
        (mul_nonneg hε_pos.le (inv_nonneg.2 hcard_pos.le)),
      ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_mul hε_pos.le]
  have hab : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hε_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hconv := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := ENNReal.ofReal p)
    measurable_edist hab μ ν₀ ν₁
  rw [ENNReal.toReal_ofReal hp_pos.le] at hconv
  have hle_iInf : (⨅ (m' : X → ℝ) (_ : ∀ z ∈ S, 0 < m' z) (_ : ∑ z ∈ S, m' z = 1),
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (∑ z ∈ S, ENNReal.ofReal (m' z) • Measure.dirac z)) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
        (∑ z ∈ S, ENNReal.ofReal (m z) • Measure.dirac z) :=
    iInf_le_of_le m (iInf_le_of_le hm_pos (iInf_le _ hm_sum))
  calc
    (⨅ (m' : X → ℝ) (_ : ∀ z ∈ S, 0 < m' z) (_ : ∑ z ∈ S, m' z = 1),
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
          (∑ z ∈ S, ENNReal.ofReal (m' z) • Measure.dirac z)) ^ p
        ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
            (ENNReal.ofReal (1 - ε) • ν₀ + ENNReal.ofReal ε • ν₁) ^ p := by
          rw [← hmix]
          exact ENNReal.rpow_le_rpow hle_iInf hp_pos.le
    _ ≤ ENNReal.ofReal (1 - ε) * TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν₀ ^ p +
          ENNReal.ofReal ε * TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν₁ ^ p := hconv
    _ ≤ 1 * TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν₀ ^ p + (δ : ℝ≥0∞) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right
              (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)) zero_le
          · rw [← ENNReal.ofReal_toReal hW₁_pow_ne_top, ← ENNReal.ofReal_mul hε_pos.le,
              ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal hεM_le
    _ = TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν₀ ^ p + (δ : ℝ≥0∞) := by rw [one_mul]

end VoronoiOptimal

/-! ### 4. $N$-point quantization equivalence -/

section NPointQuantization

private lemma exists_superset_subset_card_eq {α : Type*} {Ω : Set α} {S : Finset α} {N : ℕ}
    (hSΩ : (S : Set α) ⊆ Ω) (hSN : S.card ≤ N)
    (hΩN : ∃ T : Finset α, (T : Set α) ⊆ Ω ∧ T.card = N) :
    ∃ S' : Finset α, S ⊆ S' ∧ (S' : Set α) ⊆ Ω ∧ S'.card = N := by
  classical
  obtain ⟨T, hTΩ, hTcard⟩ := hΩN
  have hle : N - S.card ≤ (T \ S).card := by
    have h1 : T.card ≤ (T \ S).card + S.card := by
      calc
        T.card ≤ (T ∪ S).card := Finset.card_le_card Finset.subset_union_left
        _ = (T \ S).card + S.card := by
          rw [← Finset.sdiff_union_self_eq_union,
            Finset.card_union_of_disjoint Finset.sdiff_disjoint]
    omega
  obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨S ∪ U, Finset.subset_union_left, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hxS | hxU
    · exact hSΩ hxS
    · exact hTΩ (Finset.mem_sdiff.1 (hUT hxU)).1
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hUT), hUcard]
    omega

variable [OpensMeasurableSpace X] [MeasurableSingletonClass X] [SecondCountableTopology X]

/-- **$N$-point quantization equivalence (subsets of size at most `N`)**: for `1 ≤ p`, `1 ≤ N`, and
a probability measure `μ` with finite `p`-moment supported on a measurable set `Ω`, the `p`-th power
of `TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ` equals the infimum of the Voronoi
`p`-distortion over all nonempty finite generator sets `S : Finset X` with `S.card ≤ N`. -/
theorem wassersteinQuantizationError_toReal_rpow_eq_iInf_disjointVoronoiCellIn
    {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) {Ω : Set X} (hΩ : MeasurableSet Ω)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hμΩ : μ Ωᶜ = 0) :
    (TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ).toReal ^ p =
      sInf {v : ℝ | ∃ (S : Finset X), S.Nonempty ∧ S.card ≤ N ∧
        v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ} := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let V : Set ℝ := {v : ℝ | ∃ (S : Finset X), S.Nonempty ∧ S.card ≤ N ∧
    v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ}
  have hVne : V.Nonempty :=
    ⟨∑ z ∈ ({x₀} : Finset X), ∫ x in disjointVoronoiCellIn Ω {x₀} z, dist x z ^ p ∂μ,
      {x₀}, Finset.singleton_nonempty x₀, by simpa using hN, rfl⟩
  have hVbdd : BddBelow V := ⟨0, fun v ⟨S, _, _, hv⟩ ↦ by
    rw [hv]
    exact Finset.sum_nonneg fun z _ ↦
      setIntegral_nonneg (measurableSet_disjointVoronoiCellIn hΩ S z) fun _ _ ↦
        Real.rpow_nonneg dist_nonneg p⟩
  have hqeq := TauCeti.wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist
    (μ := μ) measurable_edist (ENNReal.ofReal p) N
  have hW_ne_top : ∀ (S : Finset X), S.Nonempty →
      eLpNorm (fun x ↦ Metric.infEDist x (S : Set X)) (ENNReal.ofReal p) μ ≠ ∞ := fun S hS ↦ by
    rw [← wassersteinEDist_voronoiQuantizedMeasure_eq_eLpNorm_infEDist hq0 hqtop hΩ hS hμΩ]
    have hprob := isProbabilityMeasure_voronoiQuantizedMeasure hΩ hS hμΩ
    have hmom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (voronoiQuantizedMeasure Ω S μ) :=
      TauCeti.hasFiniteMoment_of_ae_mem_finset x₀
        (mem_ae_iff.2 (voronoiQuantizedMeasure_compl_eq_zero Ω S μ))
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).1 hmom
  have hQ_ne_top : TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ ≠ ∞ := by
    rw [hqeq]
    exact ne_top_of_le_ne_top (hW_ne_top {x₀} (Finset.singleton_nonempty x₀))
      (iInf₂_le_of_le {x₀} (Finset.singleton_nonempty x₀) (iInf_le _ (by simpa using hN)))
  refine le_antisymm ?_ ?_
  · refine le_csInf hVne fun v ⟨S, hS, hSN, hv⟩ ↦ ?_
    rw [hv, ← wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
      hp hΩ hS hμ hμΩ]
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono ?_ ?_) hp_pos.le
    · rw [wassersteinEDist_voronoiQuantizedMeasure_eq_eLpNorm_infEDist hq0 hqtop hΩ hS hμΩ]
      exact hW_ne_top S hS
    · rw [hqeq, wassersteinEDist_voronoiQuantizedMeasure_eq_eLpNorm_infEDist hq0 hqtop hΩ hS hμΩ]
      exact iInf₂_le_of_le S hS (iInf_le _ hSN)
  · have hsInf_nonneg : 0 ≤ sInf V := le_csInf hVne fun v ⟨S, _, _, hv⟩ ↦ by
      rw [hv]
      exact Finset.sum_nonneg fun z _ ↦
        setIntegral_nonneg (measurableSet_disjointVoronoiCellIn hΩ S z) fun _ _ ↦
          Real.rpow_nonneg dist_nonneg p
    have hpow_le : ENNReal.ofReal (sInf V) ≤
        TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ ^ p := by
      rw [hqeq]
      have hroot : ENNReal.ofReal (sInf V) ^ p⁻¹ ≤
          ⨅ (S : Finset X) (_ : S.Nonempty) (_ : S.card ≤ N),
            eLpNorm (fun x ↦ Metric.infEDist x (S : Set X)) (ENNReal.ofReal p) μ := by
        refine le_iInf₂ fun S hS ↦ le_iInf fun hSN ↦ (ENNReal.rpow_le_rpow_iff hp_pos).1 ?_
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one,
          ← wassersteinEDist_voronoiQuantizedMeasure_eq_eLpNorm_infEDist hq0 hqtop hΩ hS hμΩ]
        have hWne : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ
            (voronoiQuantizedMeasure Ω S μ) ≠ ∞ := by
          rw [wassersteinEDist_voronoiQuantizedMeasure_eq_eLpNorm_infEDist hq0 hqtop hΩ hS hμΩ]
          exact hW_ne_top S hS
        rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hWne),
          ← ENNReal.toReal_rpow,
          wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
            hp hΩ hS hμ hμΩ]
        exact ENNReal.ofReal_le_ofReal (csInf_le hVbdd ⟨S, hS, hSN, rfl⟩)
      have h := ENNReal.rpow_le_rpow hroot hp_pos.le
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at h
    have hreal := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hQ_ne_top) hpow_le
    rwa [ENNReal.toReal_ofReal hsInf_nonneg, ← ENNReal.toReal_rpow] at hreal

/-- **$N$-point quantization equivalence on exact `N`-element subsets**: when `Ω` is a measurable
set with `μ Ωᶜ = 0` containing at least `N` points (`1 ≤ N`), and every generator set of size at
most `N` admits a competitor inside `Ω` with no larger distortion, the `p`-th power of
`TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ` equals the infimum of the Voronoi
`p`-distortion over exact `N`-element subsets `S ⊆ Ω`. -/
theorem wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq
    {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hΩ_card : ∃ T : Finset X, (T : Set X) ⊆ Ω ∧ T.card = N)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hμΩ : μ Ωᶜ = 0)
    (hproj : ∀ S : Finset X, S.Nonempty → S.card ≤ N →
      ∃ S' : Finset X, S'.Nonempty ∧ (S' : Set X) ⊆ Ω ∧ S'.card ≤ N ∧
        ∑ z ∈ S', ∫ x in disjointVoronoiCellIn Ω S' z, dist x z ^ p ∂μ ≤
          ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ) :
    (TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ).toReal ^ p =
      sInf {v : ℝ | ∃ (S : Finset X), (S : Set X) ⊆ Ω ∧ S.card = N ∧
        v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ} := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [wassersteinQuantizationError_toReal_rpow_eq_iInf_disjointVoronoiCellIn hp hN hΩ hμ hμΩ]
  let V₁ : Set ℝ := {v : ℝ | ∃ (S : Finset X), S.Nonempty ∧ S.card ≤ N ∧
    v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ}
  let V₂ : Set ℝ := {v : ℝ | ∃ (S : Finset X), (S : Set X) ⊆ Ω ∧ S.card = N ∧
    v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ}
  obtain ⟨T₀, hT₀Ω, hT₀card⟩ := hΩ_card
  have hV₂ne : V₂.Nonempty :=
    ⟨∑ z ∈ T₀, ∫ x in disjointVoronoiCellIn Ω T₀ z, dist x z ^ p ∂μ, T₀, hT₀Ω, hT₀card, rfl⟩
  have hV₁bdd : BddBelow V₁ := ⟨0, fun v ⟨S, _, _, hv⟩ ↦ by
    rw [hv]
    exact Finset.sum_nonneg fun z _ ↦
      setIntegral_nonneg (measurableSet_disjointVoronoiCellIn hΩ S z) fun _ _ ↦
        Real.rpow_nonneg dist_nonneg p⟩
  have hV₂sub : V₂ ⊆ V₁ :=
    fun _ ⟨S, _, hScard, hv⟩ ↦ ⟨S, Finset.card_pos.1 (by omega), hScard.le, hv⟩
  refine le_antisymm (csInf_le_csInf hV₁bdd hV₂ne hV₂sub) (le_csInf (hV₂ne.mono hV₂sub) ?_)
  rintro v ⟨S, hS, hSN, rfl⟩
  obtain ⟨S₀, hS₀ne, hS₀Ω, hS₀N, hS₀le⟩ := hproj S hS hSN
  obtain ⟨S', hS₀sub, hS'Ω, hS'card⟩ :=
    exists_superset_subset_card_eq hS₀Ω hS₀N ⟨T₀, hT₀Ω, hT₀card⟩
  have hS'ne : S'.Nonempty := Finset.card_pos.1 (by omega)
  have hmono : ∑ z ∈ S', ∫ x in disjointVoronoiCellIn Ω S' z, dist x z ^ p ∂μ ≤
      ∑ z ∈ S₀, ∫ x in disjointVoronoiCellIn Ω S₀ z, dist x z ^ p ∂μ := by
    rw [← wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
          hp hΩ hS'ne hμ hμΩ,
        ← wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
          hp hΩ hS₀ne hμ hμΩ,
        wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
          hp hΩ hS'ne hμ hμΩ,
        wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
          hp hΩ hS₀ne hμ hμΩ]
    refine setIntegral_mono_on (integrable_inf'_dist_rpow hp hS'ne hμ).integrableOn
      (integrable_inf'_dist_rpow hp hS₀ne hμ).integrableOn hΩ fun x _ ↦ ?_
    refine Real.rpow_le_rpow (inf'_dist_nonneg hS'ne x) ?_ hp_pos.le
    exact Finset.le_inf' hS₀ne _ fun z hz ↦ Finset.inf'_le (fun w ↦ dist x w) (hS₀sub hz)
  exact (csInf_le (hV₁bdd.mono hV₂sub) ⟨S', hS'Ω, hS'card, rfl⟩).trans (hmono.trans hS₀le)

/-- **Unconstrained `N`-point quantization on spaces with at least `N` points**: when `X` has at
least `N` points (`1 ≤ N`), `(TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ).toReal
^ p` equals the infimum of the Voronoi `p`-distortion over exact `N`-element subsets `S`. -/
theorem wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq_univ
    {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) (hX : ∃ T : Finset X, T.card = N)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    (TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ).toReal ^ p =
      sInf {v : ℝ | ∃ (S : Finset X), S.card = N ∧
        v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Set.univ S z, dist x z ^ p ∂μ} := by
  have h := wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq hp hN MeasurableSet.univ
    (by obtain ⟨T, hT⟩ := hX; exact ⟨T, subset_univ _, hT⟩) hμ (by simp)
    (fun S hS hSN ↦ ⟨S, hS, subset_univ _, hSN, le_rfl⟩)
  convert h using 2
  ext v; simp

private lemma exists_finset_card_eq_ball_euclidean {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
      (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball x₀ r ∧ T.card = N := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let f : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ x₀ + ((r / (2 * (N : ℝ))) * (k : ℝ)) • e₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hsub := add_left_cancel hij
    have hne0 : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
    have hsc := smul_left_injective ℝ hne0 hsub
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ (by positivity) hsc))
  refine ⟨Finset.univ.image f, ?_,
    by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]⟩
  intro y hy
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨k, _, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
    Real.norm_of_nonneg (by positivity)]
  have hk : (k : ℝ) < N := Nat.cast_lt.2 k.isLt
  calc
    r / (2 * (N : ℝ)) * (k : ℝ) < r / (2 * (N : ℝ)) * N := by gcongr
    _ = r / 2 := by field_simp
    _ < r := half_lt_self hr

/-- **Euclidean `N`-point quantization equivalence on closed convex domains**: for `1 ≤ d`,
`1 ≤ N`, a closed convex set `Ω ⊆ EuclideanSpace ℝ (Fin d)` with nonempty interior, and a
probability measure `μ` with finite `p`-moment supported on `Ω`,
`(TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ).toReal ^ p` equals the infimum of
the Voronoi `p`-distortion over exact `N`-element subsets `S ⊆ Ω`. -/
theorem wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq_of_isConvex_euclidean
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : (interior Ω).Nonempty)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) (hμΩ : μ Ωᶜ = 0) :
    (TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ).toReal ^ p =
      sInf {v : ℝ | ∃ (S : Finset (EuclideanSpace ℝ (Fin d))),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω ∧ S.card = N ∧
        v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ} := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨x₀, hx₀⟩ := hΩ_int
  have hΩ_ne : Ω.Nonempty := ⟨x₀, interior_subset hx₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  obtain ⟨T, hTball, hTcard⟩ := exists_finset_card_eq_ball_euclidean hd hN hr
  have hΩ_card : ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
      (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω ∧ T.card = N :=
    ⟨T, hTball.trans (hball.trans interior_subset), hTcard⟩
  have hproj : ∀ S : Finset (EuclideanSpace ℝ (Fin d)), S.Nonempty → S.card ≤ N →
      ∃ S' : Finset (EuclideanSpace ℝ (Fin d)), S'.Nonempty ∧
        (S' : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω ∧ S'.card ≤ N ∧
        ∑ z ∈ S', ∫ x in disjointVoronoiCellIn Ω S' z, dist x z ^ p ∂μ ≤
          ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ := by
    intro S hS hSN
    have hproj_pt : ∀ z : EuclideanSpace ℝ (Fin d),
        ∃ y ∈ Ω, ∀ x ∈ Ω, dist x y ≤ dist x z := fun z ↦ by
      obtain ⟨y, hyΩ, hymin⟩ := exists_norm_eq_iInf_of_complete_convex hΩ_ne hΩ_closed.isComplete
        hΩ_conv z
      refine ⟨y, hyΩ, fun x hxΩ ↦ ?_⟩
      have hinner : ⟪z - y, x - y⟫_ℝ ≤ 0 :=
        (norm_eq_iInf_iff_real_inner_le_zero hΩ_conv hyΩ).1 hymin x hxΩ
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖x - y‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
        have hid : ‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪x - y, z - y⟫_ℝ + ‖z - y‖ ^ 2 := by
          rw [show x - z = (x - y) - (z - y) by abel]
          exact norm_sub_sq_real (x - y) (z - y)
        have hinner' : ⟪x - y, z - y⟫_ℝ ≤ 0 := by rwa [real_inner_comm]
        linarith [hid, hinner', sq_nonneg ‖z - y‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    choose π hπΩ hπdist using hproj_pt
    let S' : Finset (EuclideanSpace ℝ (Fin d)) := S.image π
    have hS'ne : S'.Nonempty := hS.image π
    refine ⟨S', hS'ne, fun y hy ↦ by
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨z, _, rfl⟩; exact hπΩ z,
      Finset.card_image_le.trans hSN, ?_⟩
    rw [← wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
          hp hΩ_closed.measurableSet hS'ne hμ hμΩ,
        ← wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
          hp hΩ_closed.measurableSet hS hμ hμΩ,
        wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
          hp hΩ_closed.measurableSet hS'ne hμ hμΩ,
        wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
          hp hΩ_closed.measurableSet hS hμ hμΩ]
    refine setIntegral_mono_on (integrable_inf'_dist_rpow hp hS'ne hμ).integrableOn
      (integrable_inf'_dist_rpow hp hS hμ).integrableOn hΩ_closed.measurableSet fun x hxΩ ↦ ?_
    refine Real.rpow_le_rpow (inf'_dist_nonneg hS'ne x) ?_ hp_pos.le
    exact Finset.le_inf' hS _ fun z hz ↦
      (Finset.inf'_le (fun w ↦ dist x w) (Finset.mem_image_of_mem π hz)).trans (hπdist z x hxΩ)
  exact wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq hp hN hΩ_closed.measurableSet
    hΩ_card hμ hμΩ hproj

/-- **Euclidean `N`-point quantization equivalence on nonempty open convex domains**: for `1 ≤ d`,
`1 ≤ N`, a nonempty open convex set `Ω ⊆ EuclideanSpace ℝ (Fin d)`, and a probability measure `μ`
with finite `p`-moment supported on `Ω` (`μ Ωᶜ = 0`),
`(TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ).toReal ^ p` equals the infimum of
the Voronoi `p`-distortion over exact `N`-element subsets `S ⊆ Ω`. -/
theorem wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq_of_isOpen_euclidean
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_ne : Ω.Nonempty)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) (hμΩ : μ Ωᶜ = 0) :
    (TauCeti.wassersteinQuantizationError (ENNReal.ofReal p) N μ).toReal ^ p =
      sInf {v : ℝ | ∃ (S : Finset (EuclideanSpace ℝ (Fin d))),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω ∧ S.card = N ∧
        v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ} := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcl_int : (interior (closure Ω)).Nonempty :=
    hΩ_ne.mono (interior_maximal subset_closure hΩ_open)
  have hμcl : μ (closure Ω)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 subset_closure) hμΩ
  rw [wassersteinQuantizationError_toReal_rpow_eq_iInf_card_eq_of_isConvex_euclidean
    hd hp hN isClosed_closure hΩ_conv.closure hcl_int hμ hμcl]
  let Vcl : Set ℝ := {v : ℝ | ∃ (S : Finset (EuclideanSpace ℝ (Fin d))),
    (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ closure Ω ∧ S.card = N ∧
    v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn (closure Ω) S z, dist x z ^ p ∂μ}
  let Vop : Set ℝ := {v : ℝ | ∃ (S : Finset (EuclideanSpace ℝ (Fin d))),
    (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω ∧ S.card = N ∧
    v = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ}
  have hcell_eq : ∀ (S : Finset (EuclideanSpace ℝ (Fin d))), S.Nonempty →
      ∑ z ∈ S, ∫ x in disjointVoronoiCellIn (closure Ω) S z, dist x z ^ p ∂μ =
        ∑ z ∈ S, ∫ x in disjointVoronoiCellIn Ω S z, dist x z ^ p ∂μ := fun S hS ↦ by
    rw [← wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
          hp isClosed_closure.measurableSet hS hμ hμcl,
        ← wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
          hp hΩ_open.measurableSet hS hμ hμΩ,
        wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
          hp isClosed_closure.measurableSet hS hμ hμcl,
        wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
          hp hΩ_open.measurableSet hS hμ hμΩ,
        Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμcl),
        Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμΩ)]
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ_open x₀ hx₀
  obtain ⟨T, hTball, hTcard⟩ := exists_finset_card_eq_ball_euclidean hd hN hr
  have hVop_ne : Vop.Nonempty := ⟨_, T, hTball.trans hball, hTcard, rfl⟩
  have hVcl_bdd : BddBelow Vcl := ⟨0, fun v ⟨S, _, _, hv⟩ ↦ by
    rw [hv]
    exact Finset.sum_nonneg fun z _ ↦
      setIntegral_nonneg (measurableSet_disjointVoronoiCellIn isClosed_closure.measurableSet S z)
        fun _ _ ↦ Real.rpow_nonneg dist_nonneg p⟩
  have hVop_sub : Vop ⊆ Vcl := fun _ ⟨S, hSΩ, hScard, hv⟩ ↦
    ⟨S, hSΩ.trans subset_closure, hScard, hv.trans (hcell_eq S (Finset.card_pos.1 (by omega))).symm⟩
  refine le_antisymm (csInf_le_csInf hVcl_bdd hVop_ne hVop_sub)
    (le_csInf (hVop_ne.mono hVop_sub) ?_)
  rintro v ⟨S, hScl, hScard, rfl⟩
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  let shrink : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t z ↦ (1 - t) • z + t • x₀
  have hshrink_mem : ∀ {t : ℝ}, 0 < t → t < 1 → ∀ z ∈ S, shrink t z ∈ Ω := by
    intro t ht0 ht1 z hz
    have h1 : 0 < 1 - t := sub_pos.2 ht1
    obtain ⟨y, hyΩ, hyz⟩ := Metric.mem_closure_iff.1 (hScl hz) ((t / (1 - t)) * r) (by positivity)
    let w : EuclideanSpace ℝ (Fin d) := x₀ + ((1 - t) / t) • (z - y)
    have hwΩ : w ∈ Ω := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg h1.le ht0.le), ← dist_eq_norm]
      calc
        ((1 - t) / t) * dist z y < ((1 - t) / t) * ((t / (1 - t)) * r) := by gcongr
        _ = r := by field_simp
    have hcomb : shrink t z = (1 - t) • y + t • w := by
      simp only [shrink, w, smul_add, smul_smul, mul_div_cancel₀ _ ht0.ne', smul_sub]
      abel
    rw [hcomb]
    exact hΩ_conv hyΩ hwΩ h1.le ht0.le (by ring)
  have hshrink_inj : ∀ {t : ℝ}, t < 1 → Function.Injective (shrink t) := fun ht _ _ h ↦
    smul_right_injective _ (sub_ne_zero.2 ht.ne') (add_right_cancel h)
  let F : ℝ → ℝ := fun t ↦ ∫ x, (S.inf' hSne fun z ↦ dist x (shrink t z)) ^ p ∂μ
  have hF0 : F 0 = ∑ z ∈ S, ∫ x in disjointVoronoiCellIn (closure Ω) S z, dist x z ^ p ∂μ := by
    rw [hcell_eq S hSne,
      ← wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
        hp hΩ_open.measurableSet hSne hμ hμΩ,
      wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
        hp hΩ_open.measurableSet hSne hμ hμΩ,
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμΩ)]
    simp [F, shrink]
  have hFle : ∀ {t : ℝ}, 0 < t → t < 1 → sInf Vop ≤ F t := by
    intro t ht0 ht1
    let St : Finset (EuclideanSpace ℝ (Fin d)) := S.image (shrink t)
    have hSt_ne : St.Nonempty := hSne.image _
    have hFt : F t = ∑ z ∈ St, ∫ x in disjointVoronoiCellIn Ω St z, dist x z ^ p ∂μ := by
      rw [← wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
            hp hΩ_open.measurableSet hSt_ne hμ hμΩ,
          wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
            hp hΩ_open.measurableSet hSt_ne hμ hμΩ,
          Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμΩ)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hinf : S.inf' hSne (fun z ↦ dist x (shrink t z)) = St.inf' hSt_ne (fun w ↦ dist x w) :=
        le_antisymm
          (Finset.le_inf' hSt_ne _ fun w hw ↦ by
            rcases Finset.mem_image.1 hw with ⟨z, hz, rfl⟩
            exact Finset.inf'_le (fun z' ↦ dist x (shrink t z')) hz)
          (Finset.le_inf' hSne _ fun z hz ↦
            Finset.inf'_le (fun w ↦ dist x w) (Finset.mem_image_of_mem (shrink t) hz))
      dsimp only
      rw [hinf]
    rw [hFt]
    exact csInf_le (hVcl_bdd.mono hVop_sub) ⟨St, fun y hy ↦ by
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨z, hz, rfl⟩
      exact hshrink_mem ht0 ht1 z hz,
      by rw [Finset.card_image_of_injective _ (hshrink_inj ht1), hScard], rfl⟩
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hseq_pos : ∀ n, 0 < seq n := fun _ ↦ by positivity
  have hseq_lt : ∀ n, seq n < 1 := fun n ↦ by
    dsimp only [seq]; rw [div_lt_one (by positivity)]; linarith
  have hseq_lim : Tendsto seq atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n ↦ ?_
    simp only [seq, Nat.cast_add, Nat.cast_one]
    ring
  have ⟨z₀, hz₀⟩ := hSne
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (2 : ℝ) ^ p * (dist x z₀ ^ p + dist z₀ x₀ ^ p)
  have hbound_int : Integrable bound μ :=
    ((integrable_dist_rpow_of_hasFiniteMoment hμ hp_pos.le
      (by simp [ENNReal.toReal_ofReal hp_pos.le]) z₀).add (integrable_const _)).const_mul _
  have hF_lim : Tendsto (fun n ↦ F (seq n)) atTop (𝓝 (F 0)) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      have hSt_ne : (S.image (shrink (seq n))).Nonempty := hSne.image _
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
            (S.inf' hSne fun z ↦ dist x (shrink (seq n) z)) ^ p) =
          fun x ↦ ((S.image (shrink (seq n))).inf' hSt_ne fun w ↦ dist x w) ^ p := by
        ext x
        congr 1
        exact le_antisymm
          (Finset.le_inf' hSt_ne _ fun w hw ↦ by
            rcases Finset.mem_image.1 hw with ⟨z, hz, rfl⟩
            exact Finset.inf'_le (fun z' ↦ dist x (shrink (seq n) z')) hz)
          (Finset.le_inf' hSne _ fun z hz ↦
            Finset.inf'_le (fun w ↦ dist x w) (Finset.mem_image_of_mem (shrink (seq n)) hz))
      rw [heq]
      exact ((continuous_inf'_dist hSt_ne).measurable.pow_const p).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x ↦ ?_
      have hnn : 0 ≤ S.inf' hSne fun z ↦ dist x (shrink (seq n) z) :=
        Finset.le_inf' hSne _ fun _ _ ↦ dist_nonneg
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn p)]
      have h1 : S.inf' hSne (fun z ↦ dist x (shrink (seq n) z)) ≤ dist x z₀ + dist z₀ x₀ := by
        refine (Finset.inf'_le (fun z ↦ dist x (shrink (seq n) z)) hz₀).trans
          ((dist_triangle x z₀ (shrink (seq n) z₀)).trans ?_)
        gcongr
        rw [dist_eq_norm, dist_eq_norm,
          show z₀ - shrink (seq n) z₀ = seq n • (z₀ - x₀) by
            simp only [shrink, sub_smul, one_smul, smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg (hseq_pos n).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (hseq_lt n).le
      have h2 : (dist x z₀ + dist z₀ x₀) ^ p ≤ bound x := by
        have hmax : dist x z₀ + dist z₀ x₀ ≤ 2 * max (dist x z₀) (dist z₀ x₀) := by
          linarith [le_max_left (dist x z₀) (dist z₀ x₀), le_max_right (dist x z₀) (dist z₀ x₀)]
        calc
          (dist x z₀ + dist z₀ x₀) ^ p
              ≤ (2 * max (dist x z₀) (dist z₀ x₀)) ^ p :=
                Real.rpow_le_rpow (add_nonneg dist_nonneg dist_nonneg) hmax hp_pos.le
          _ = (2 : ℝ) ^ p * max (dist x z₀) (dist z₀ x₀) ^ p :=
                Real.mul_rpow (by norm_num) (le_max_of_le_left dist_nonneg)
          _ ≤ (2 : ℝ) ^ p * (dist x z₀ ^ p + dist z₀ x₀ ^ p) := by
                gcongr
                rcases max_cases (dist x z₀) (dist z₀ x₀) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
                · linarith [Real.rpow_nonneg (dist_nonneg (x := z₀) (y := x₀)) p]
                · linarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := z₀)) p]
      exact (Real.rpow_le_rpow hnn h1 hp_pos.le).trans h2
    · refine ae_of_all _ fun x ↦ ?_
      have hcont_inf : ∀ (U : Finset (EuclideanSpace ℝ (Fin d))) (hU : U.Nonempty),
          Continuous fun t : ℝ ↦ U.inf' hU fun z ↦ dist x (shrink t z) := by
        intro U
        induction U using Finset.cons_induction with
        | empty => intro hU; exact absurd hU Finset.not_nonempty_empty
        | cons a t hat ih =>
            intro hU
            rcases t.eq_empty_or_nonempty with rfl | ht
            · simpa [shrink] using continuous_const.dist
                (((continuous_const.sub continuous_id).smul continuous_const).add
                  (continuous_id.smul continuous_const))
            · have heq : (fun s : ℝ ↦ (Finset.cons a t hat).inf' hU fun z ↦
                    dist x (shrink s z)) =
                  fun s ↦ min (dist x (shrink s a)) (t.inf' ht fun z ↦ dist x (shrink s z)) := by
                ext s; exact Finset.inf'_cons ht (fun z ↦ dist x (shrink s z))
              rw [heq]
              exact (continuous_const.dist
                (((continuous_const.sub continuous_id).smul continuous_const).add
                  (continuous_id.smul continuous_const))).min (ih ht)
      exact (((hcont_inf S hSne).rpow_const fun _ ↦ Or.inr hp_pos.le).tendsto 0).comp hseq_lim
  rw [← hF0]
  exact ge_of_tendsto hF_lim (Eventually.of_forall fun n ↦ hFle (hseq_pos n) (hseq_lt n))

end NPointQuantization

end SemiDiscreteVoronoi

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Active semi-discrete Voronoi quantization witness on `ℝ`**: for `uniformIcoTwo` (the uniform
law on `[0, 2)`) and generators `S = {1/2, 3/2}`, the closed Voronoi cells split `[0, 2)` at `1`,
`voronoiQuantizedMeasure` assigns equal mass `1/2` to each generator, and the exact quadratic
Wasserstein distance squared equals `1/12`. -/
theorem exists_voronoiQuantizedMeasure_real_witness :
    let Ω : Set ℝ := Set.Ico 0 2
    let S : Finset ℝ := {1 / 2, 3 / 2}
    IsProbabilityMeasure uniformIcoTwo ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 2) uniformIcoTwo ∧
      uniformIcoTwo Ωᶜ = 0 ∧
      voronoiCellIn Ω S (1 / 2) = Set.Icc 0 1 ∧
      voronoiCellIn Ω S (3 / 2) = Set.Ico 1 2 ∧
      voronoiQuantizedMeasure Ω S uniformIcoTwo =
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 / 2 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (3 / 2 : ℝ) ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
        (voronoiQuantizedMeasure Ω S uniformIcoTwo)).toReal ^ (2 : ℝ) = 1 / 12 := by
  intro Ω S
  have hprob : IsProbabilityMeasure uniformIcoTwo := by
    refine ⟨?_⟩
    rw [uniformIcoTwo_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel (by simp) (by simp)]
  have hμΩ : uniformIcoTwo Ωᶜ = 0 := by
    rw [uniformIcoTwo_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty, mul_zero]
  have hmom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) uniformIcoTwo :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Ico (0 : ℝ) 2)
      (mem_ae_iff.2 hμΩ)
  have hV1 : voronoiCellIn Ω S (1 / 2) = Set.Icc 0 1 := by
    ext x
    simp only [voronoiCellIn_def, mem_ofPred_eq, Ω, S, mem_Ico, mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and, Real.dist_eq]
    constructor
    · rintro ⟨⟨hx0, _⟩, hle⟩
      refine ⟨hx0, ?_⟩
      by_contra hgt; push Not at hgt
      have h1 : |x - 1 / 2| = x - 1 / 2 := abs_of_nonneg (by linarith)
      have h2 : |x - 3 / 2| < x - 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    · rintro ⟨hx0, hx1⟩
      refine ⟨⟨hx0, by linarith⟩, ?_⟩
      rw [abs_of_nonpos (by linarith : x - 3 / 2 ≤ 0), abs_le]
      constructor <;> linarith
  have hV2 : voronoiCellIn Ω S (3 / 2) = Set.Ico 1 2 := by
    ext x
    simp only [voronoiCellIn_def, mem_ofPred_eq, Ω, S, mem_Ico, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, and_true, Real.dist_eq]
    constructor
    · rintro ⟨⟨_, hx2⟩, hle⟩
      refine ⟨?_, hx2⟩
      by_contra hlt; push Not at hlt
      have h1 : |x - 3 / 2| = 3 / 2 - x := by rw [abs_of_nonpos (by linarith)]; ring
      have h2 : |x - 1 / 2| < 3 / 2 - x := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    · rintro ⟨hx1, hx2⟩
      refine ⟨⟨by linarith, hx2⟩, ?_⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ x - 1 / 2), abs_le]
      constructor <;> linarith
  have hbis : ∀ z ∈ S, ∀ w ∈ S, w ≠ z → uniformIcoTwo {x ∈ Ω | dist x z = dist x w} = 0 := by
    intro z _ w _ hne
    have hsub : {x ∈ Ω | dist x z = dist x w} ⊆ {(z + w) / 2} := by
      intro x ⟨_, heq⟩
      rw [Real.dist_eq, Real.dist_eq, abs_eq_abs] at heq
      rcases heq with h1 | h2
      · exact (hne (by linarith)).elim
      · exact mem_singleton_iff.2 (by linarith)
    refine measure_mono_null hsub ?_
    rw [uniformIcoTwo_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton _)]
    exact mul_eq_zero_of_right _ (measure_mono_null inter_subset_left Real.volume_singleton)
  have hne12 : (1 / 2 : ℝ) ≠ 3 / 2 := by norm_num
  have hq : voronoiQuantizedMeasure Ω S uniformIcoTwo =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 / 2 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (3 / 2 : ℝ) := by
    rw [voronoiQuantizedMeasure_eq_sum_voronoiCellIn hbis, Finset.sum_pair hne12, hV1, hV2]
    have hm1 : uniformIcoTwo (Set.Icc (0 : ℝ) 1) = (2 : ℝ≥0∞)⁻¹ := by
      rw [uniformIcoTwo_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.2
          (fun _ hx ↦ mem_Ico.2 ⟨(mem_Icc.1 hx).1, by linarith [(mem_Icc.1 hx).2]⟩),
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    have hm2 : uniformIcoTwo (Set.Ico (1 : ℝ) 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [uniformIcoTwo_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.2
          (fun _ hx ↦ mem_Ico.2 ⟨by linarith [(mem_Ico.1 hx).1], (mem_Ico.1 hx).2⟩),
        Real.volume_Ico, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, mul_one]
    rw [hm1, hm2]
  have hS : S.Nonempty := ⟨1 / 2, Finset.mem_insert_self _ _⟩
  have hW : (TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
      (voronoiQuantizedMeasure Ω S uniformIcoTwo)).toReal ^ (2 : ℝ) = 1 / 12 := by
    rw [wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_voronoiCellIn
      (by norm_num : (1 : ℝ) ≤ 2) measurableSet_Ico hS hmom hμΩ hbis,
      Finset.sum_pair hne12, hV1, hV2]
    have hI1 : ∫ x in Set.Icc (0 : ℝ) 1, dist x (1 / 2) ^ (2 : ℝ) ∂uniformIcoTwo = 1 / 24 := by
      have hres : uniformIcoTwo.restrict (Set.Icc (0 : ℝ) 1) =
          (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 1) := by
        rw [uniformIcoTwo_def, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.2
            (fun _ hx ↦ mem_Ico.2 ⟨(mem_Icc.1 hx).1, by linarith [(mem_Icc.1 hx).2]⟩)]
      rw [hres, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simp_rw [Real.dist_eq, Real.rpow_two, sq_abs]
      rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (1 / 2 : ℝ), integral_pow]
      norm_num
    have hI2 : ∫ x in Set.Ico (1 : ℝ) 2, dist x (3 / 2) ^ (2 : ℝ) ∂uniformIcoTwo = 1 / 24 := by
      have hres : uniformIcoTwo.restrict (Set.Ico (1 : ℝ) 2) =
          (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ico (1 : ℝ) 2) := by
        rw [uniformIcoTwo_def, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ico,
          Set.inter_eq_left.2
            (fun _ hx ↦ mem_Ico.2 ⟨by linarith [(mem_Ico.1 hx).1], (mem_Ico.1 hx).2⟩)]
      rw [hres, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      simp_rw [Real.dist_eq, Real.rpow_two, sq_abs]
      rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (3 / 2 : ℝ), integral_pow]
      norm_num
    rw [hI1, hI2]; norm_num
  exact ⟨hprob, hmom, hμΩ, hV1, hV2, hq, hW⟩

/-- **Negative (strict suboptimality) witness on `ℝ`**: on `uniformIcoTwo` with generators
`S = {1/2, 3/2}`, placing all weight at `1/2` (`Measure.dirac (1/2)`) strictly increases the
`W₂`-distance over the Voronoi optimal mass allocation `voronoiQuantizedMeasure`. -/
theorem exists_nonoptimal_weight_strict_ineq_witness :
    let Ω : Set ℝ := Set.Ico 0 2
    let S : Finset ℝ := {1 / 2, 3 / 2}
    TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
        (voronoiQuantizedMeasure Ω S uniformIcoTwo) <
      TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo (Measure.dirac (1 / 2 : ℝ)) := by
  intro Ω S
  obtain ⟨hprob, hmom, hμΩ, _, _, _, hW⟩ := exists_voronoiQuantizedMeasure_real_witness
  have hS : S.Nonempty := ⟨1 / 2, Finset.mem_insert_self _ _⟩
  have hdir_val : (TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
      (Measure.dirac (1 / 2 : ℝ))).toReal ^ (2 : ℝ) = 7 / 12 := by
    rw [show Measure.dirac (1 / 2 : ℝ) = voronoiQuantizedMeasure Ω {1 / 2} uniformIcoTwo by
      rw [voronoiQuantizedMeasure_def, Finset.sum_singleton]
      have hcell : disjointVoronoiCellIn Ω ({1 / 2} : Finset ℝ) (1 / 2) = Ω := by
        ext x; simp [disjointVoronoiCellIn_def, irrefl_of WellOrderingRel]
      rw [hcell, (prob_compl_eq_zero_iff measurableSet_Ico).1 hμΩ, one_smul]]
    rw [wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
      (by norm_num : (1 : ℝ) ≤ 2) measurableSet_Ico (Finset.singleton_nonempty _) hmom hμΩ]
    have hres : uniformIcoTwo.restrict Ω = (2 : ℝ≥0∞)⁻¹ • volume.restrict Ω := by
      rw [uniformIcoTwo_def, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ico,
        inter_self]
    rw [hres, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hfn : ∀ x : ℝ, (({1 / 2} : Finset ℝ).inf' (Finset.singleton_nonempty _)
        fun z ↦ dist x z) ^ (2 : ℝ) = (x - 1 / 2) ^ 2 := fun x ↦ by
      simp [Real.dist_eq, sq_abs]
    simp_rw [hfn]
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (1 / 2 : ℝ), integral_pow]
    norm_num
  have hlt_real : (TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
        (voronoiQuantizedMeasure Ω S uniformIcoTwo)).toReal <
      (TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
        (Measure.dirac (1 / 2 : ℝ))).toReal := by
    have hlt_sq : (TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
          (voronoiQuantizedMeasure Ω S uniformIcoTwo)).toReal ^ (2 : ℝ) <
        (TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
          (Measure.dirac (1 / 2 : ℝ))).toReal ^ (2 : ℝ) := by
      rw [hW, hdir_val]; norm_num
    by_contra hle; push Not at hle
    exact hlt_sq.not_ge (Real.rpow_le_rpow ENNReal.toReal_nonneg hle (by norm_num))
  have hne_top : TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
      (Measure.dirac (1 / 2 : ℝ)) ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_comm (measurable_edist (α := ℝ))]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top
      (measurable_edist (α := ℝ)) (1 / 2 : ℝ) uniformIcoTwo).1 hmom
  have hne_top₀ : TauCeti.wassersteinEDist (ENNReal.ofReal 2) uniformIcoTwo
      (voronoiQuantizedMeasure Ω S uniformIcoTwo) ≠ ∞ := by
    have hprob₀ := isProbabilityMeasure_voronoiQuantizedMeasure measurableSet_Ico hS hμΩ
    have hcompl : voronoiQuantizedMeasure Ω S uniformIcoTwo (S : Set ℝ)ᶜ = 0 :=
      voronoiQuantizedMeasure_compl_eq_zero Ω S uniformIcoTwo
    have hmom₀ : TauCeti.HasFiniteMoment (ENNReal.ofReal 2)
        (voronoiQuantizedMeasure Ω S uniformIcoTwo) :=
      TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) (0 : ℝ) (mem_ae_iff.2 hcompl)
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hmom).1 hmom₀
  exact (ENNReal.toReal_lt_toReal hne_top₀ hne_top).1 hlt_real

/-- **Euclidean bisector nullity witness on `EuclideanSpace ℝ (Fin 1)`**: the distinct points `0`
and `e₀ = EuclideanSpace.single 0 1` have a Lebesgue-null bisector, while a coincident pair
`z = w = 0` has bisector equal to the entire space (infinite volume, negative witness showing
`z ≠ w` is essential). -/
theorem exists_euclidean_bisector_null_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    (0 : EuclideanSpace ℝ (Fin 1)) ≠ e₀ ∧
      volume {x : EuclideanSpace ℝ (Fin 1) | dist x 0 = dist x e₀} = 0 ∧
      volume {x : EuclideanSpace ℝ (Fin 1) | dist x 0 = dist x 0} = ∞ := by
  intro e₀
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ e₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [e₀] at h0
  refine ⟨hne, volume_bisector_euclidean_eq_zero hne, ?_⟩
  simp only [ofPred_true]
  exact measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin 1)))

end Witnesses

end MeasureTheory
