module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Transport Rays in $L^1$ Optimal Transport

This module develops the core geometric and differential regularity of transport segments and
maximal transport rays for $1$-Lipschitz Kantorovich potentials in $L^1$ optimal transport,
proved under standard Lean axioms:

1. **Transport segments and maximal transport rays**:
   `MeasureTheory.IsTransportSegment` (saturated pairs `x ≠ y` with `u x - u y = dist x y`),
   `MeasureTheory.IsTransportRayOn` (inclusion-maximal saturated segments on a domain `Ω`),
   strict potential drop `IsTransportSegment.gt`, and endpoint uniqueness
   `IsTransportRayOn.endpoints_eq_of_subset`.
2. **Affinity along saturated segments**:
   `MeasureTheory.lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist`,
   `MeasureTheory.lineMap_eq_of_lipschitzWith_one_sub_eq_dist`, and
   `MeasureTheory.sub_eq_dist_on_segment` showing that every `1`-Lipschitz potential is affine with
   unit slope along any saturated segment, and every subsegment remains saturated.
3. **Gradient norm bounds and interior differentiability**:
   `MeasureTheory.norm_gradient_le_of_lipschitzWith`,
   `MeasureTheory.norm_gradient_apply_le_of_lipschitzWith`,
   `MeasureTheory.norm_le_of_hasGradientWithinAt_lipschitzOnWith`,
   `MeasureTheory.hasGradientAt_interior_openSegment_of_lipschitzOnWith_one`,
   `MeasureTheory.hasGradientAt_openSegment_of_lipschitzWith_one`, and
   `MeasureTheory.gradient_eq_unitVec_of_mem_openSegment`: a `1`-Lipschitz potential on a Hilbert
   space is differentiable at every interior point of a saturated segment with gradient equal to
   the unit direction `(‖x - y‖)⁻¹ • (x - y)`.
4. **Endpoint gradient extension and ray uniqueness**:
   `MeasureTheory.eq_unitVec_of_hasGradientWithinAt_of_norm_le_one`,
   `MeasureTheory.eq_unitVec_of_hasGradientAt_of_norm_le_one`,
   `MeasureTheory.eq_unitVec_of_hasGradientAt_of_sub_eq_dist`,
   `MeasureTheory.gradient_eq_of_mem_segment_of_differentiableAt`,
   `MeasureTheory.transportRay_unique_of_differentiableAt`,
   `MeasureTheory.IsTransportRayOn.eq_of_mem_inter_of_differentiableAt`, and
   `MeasureTheory.IsTransportRayOn.eq_of_mem_openSegment_inter`: wherever a `1`-Lipschitz
   potential is differentiable along a saturated segment (including endpoints), its gradient agrees
   with the unit segment direction, so transport rays cannot branch at differentiability points or
   at shared interior points.
5. **Caffarelli–Feldman–McCann level-set gradient Lipschitz bound**:
   `MeasureTheory.norm_sub_le_div_of_levelSet_sub_eq`,
   `MeasureTheory.norm_gradient_sub_gradient_le_of_sub_eq`, and
   `MeasureTheory.norm_gradient_sub_gradient_le_of_mem_segment`: quantitative Lipschitz regularity
   of the gradient along common level sets and interior regions of transport segments.
6. **Positive and negative witnesses**:
   explicit transport rays on `ℝ` and `EuclideanSpace ℝ (Fin 2)` together with the absolute-value
   endpoint branching/nondifferentiability witness and non-saturated slope witness on `ℝ`.

## Main declarations

- `MeasureTheory.IsTransportSegment`, `MeasureTheory.isTransportSegment_def`,
  `MeasureTheory.isTransportSegment_iff`, `MeasureTheory.IsTransportSegment.gt`,
  `MeasureTheory.IsTransportSegment.le`.
- `MeasureTheory.IsTransportRayOn`, `MeasureTheory.isTransportRayOn_def`,
  `MeasureTheory.isTransportRayOn_iff`, `MeasureTheory.IsTransportRayOn.isTransportSegment`,
  `MeasureTheory.IsTransportRayOn.endpoints_eq_of_subset`.
- `MeasureTheory.lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist`,
  `MeasureTheory.lineMap_eq_of_lipschitzWith_one_sub_eq_dist`,
  `MeasureTheory.sub_eq_dist_on_segment`,
  `MeasureTheory.sub_eq_dist_on_segment_of_lipschitzWith`.
- `MeasureTheory.norm_gradient_le_of_lipschitzWith`,
  `MeasureTheory.norm_gradient_apply_le_of_lipschitzWith`,
  `MeasureTheory.norm_le_of_hasGradientAt_lipschitzOnWith`,
  `MeasureTheory.norm_le_of_hasGradientWithinAt_lipschitzOnWith`,
  `MeasureTheory.hasGradientAt_interior_openSegment_of_lipschitzOnWith_one`,
  `MeasureTheory.hasGradientAt_openSegment_of_lipschitzWith_one`,
  `MeasureTheory.gradient_eq_unitVec_of_mem_openSegment`.
- `MeasureTheory.eq_unitVec_of_hasGradientWithinAt_of_norm_le_one`,
  `MeasureTheory.eq_unitVec_of_hasGradientAt_of_norm_le_one`,
  `MeasureTheory.eq_unitVec_of_hasGradientAt_of_sub_eq_dist`,
  `MeasureTheory.gradient_eq_of_mem_segment_of_differentiableAt`,
  `MeasureTheory.transportRay_unique_of_differentiableAt`,
  `MeasureTheory.IsTransportRayOn.eq_of_mem_inter_of_differentiableAt`,
  `MeasureTheory.IsTransportRayOn.eq_of_mem_openSegment_inter`.
- `MeasureTheory.norm_sub_le_div_of_levelSet_sub_eq_of_lipschitzOnWith`,
  `MeasureTheory.norm_sub_le_div_of_levelSet_sub_eq`,
  `MeasureTheory.norm_gradient_sub_gradient_le_of_sub_eq`,
  `MeasureTheory.norm_gradient_sub_gradient_le_of_mem_segment`.
- `MeasureTheory.isTransportRayOn_neg_id_unitInterval`,
  `MeasureTheory.isTransportRayOn_id_unitInterval`,
  `MeasureTheory.isTransportRayOn_euclideanTwo_firstCoord`,
  `MeasureTheory.abs_endpoint_nondifferentiable_branching_witness`,
  `MeasureTheory.half_mul_lipschitzWith_one_no_transportSegment`.

## References

* Tristan Milne, Étienne Bilocq, Adrian Nachman, *Trust the Critics: Generatorless and
  Multipurpose WGANs with Initial Convergence Guarantees*, arXiv:2111.15099 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Metric Set Filter InnerProductSpace
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology NNReal

namespace MeasureTheory

/-! ### 1. Transport segments and maximal transport rays -/

section Definitions

/-- An ordered pair of distinct points `(x, y)` in a pseudometric space is a *transport segment*
for a potential `u : E → ℝ` if `x ≠ y` and `u` attains the full distance drop
`u x - u y = dist x y`. -/
def IsTransportSegment {E : Type*} [PseudoMetricSpace E] (u : E → ℝ) (x y : E) : Prop :=
  x ≠ y ∧ u x - u y = dist x y

/-- Equational unfolding of `MeasureTheory.IsTransportSegment`. -/
theorem isTransportSegment_def {E : Type*} [PseudoMetricSpace E] (u : E → ℝ) (x y : E) :
    IsTransportSegment u x y = (x ≠ y ∧ u x - u y = dist x y) :=
  rfl

/-- Characterization of `MeasureTheory.IsTransportSegment`. -/
@[simp, grind =]
theorem isTransportSegment_iff {E : Type*} [PseudoMetricSpace E] {u : E → ℝ} {x y : E} :
    IsTransportSegment u x y ↔ x ≠ y ∧ u x - u y = dist x y :=
  Iff.rfl

/-- Along a transport segment `(x, y)` in a pseudometric space, `u y ≤ u x`. -/
theorem IsTransportSegment.le {E : Type*} [PseudoMetricSpace E] {u : E → ℝ} {x y : E}
    (h : IsTransportSegment u x y) : u y ≤ u x := by
  linarith [h.2, dist_nonneg (x := x) (y := y)]

/-- Along a transport segment `(x, y)` in a metric space, the potential drops strictly:
`u y < u x`. -/
theorem IsTransportSegment.gt {E : Type*} [MetricSpace E] {u : E → ℝ} {x y : E}
    (h : IsTransportSegment u x y) : u y < u x := by
  have hd : 0 < dist x y := dist_pos.2 h.1
  linarith [h.2]

/-- An ordered pair `(x, y)` in `Ω` defines a *transport ray* on `Ω` for `u : E → ℝ` if `x ∈ Ω`,
`y ∈ Ω`, `(x, y)` is a saturated transport segment, and `segment ℝ x y` is maximal by inclusion
among saturated segments with endpoints in `Ω`. -/
def IsTransportRayOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (Ω : Set E) (x y : E) : Prop :=
  x ∈ Ω ∧ y ∈ Ω ∧ x ≠ y ∧ u x - u y = dist x y ∧
    ∀ z ∈ Ω, ∀ w ∈ Ω, z ≠ w → u z - u w = dist z w →
      segment ℝ x y ⊆ segment ℝ z w → segment ℝ z w = segment ℝ x y

/-- Equational unfolding of `MeasureTheory.IsTransportRayOn`. -/
theorem isTransportRayOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (Ω : Set E) (x y : E) :
    IsTransportRayOn u Ω x y =
      (x ∈ Ω ∧ y ∈ Ω ∧ x ≠ y ∧ u x - u y = dist x y ∧
        ∀ z ∈ Ω, ∀ w ∈ Ω, z ≠ w → u z - u w = dist z w →
          segment ℝ x y ⊆ segment ℝ z w → segment ℝ z w = segment ℝ x y) :=
  rfl

/-- Characterization of `MeasureTheory.IsTransportRayOn`. -/
@[simp, grind =]
theorem isTransportRayOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {Ω : Set E} {x y : E} :
    IsTransportRayOn u Ω x y ↔
      x ∈ Ω ∧ y ∈ Ω ∧ x ≠ y ∧ u x - u y = dist x y ∧
        ∀ z ∈ Ω, ∀ w ∈ Ω, z ≠ w → u z - u w = dist z w →
          segment ℝ x y ⊆ segment ℝ z w → segment ℝ z w = segment ℝ x y :=
  Iff.rfl

/-- Every transport ray on `Ω` is in particular a transport segment. -/
theorem IsTransportRayOn.isTransportSegment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {Ω : Set E} {x y : E} (h : IsTransportRayOn u Ω x y) :
    IsTransportSegment u x y :=
  ⟨h.2.2.1, h.2.2.2.1⟩

private lemma abs_sub_eq_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : |b - a| = 1) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at hab
    left
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at hab
    right
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private lemma lineMap_sub_lineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E) (a b : ℝ) :
    ((1 - a) • x + a • y) - ((1 - b) • x + b • y) = (b - a) • (x - y) := by
  module

private lemma eq_or_eq_swap_of_segment_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z w : E} (h : segment ℝ x y = segment ℝ z w) :
    (z = x ∧ w = y) ∨ (z = y ∧ w = x) := by
  by_cases hxy : x = y
  · subst hxy
    have hz : z ∈ ({x} : Set E) := by
      rw [← segment_same ℝ x, h]
      exact left_mem_segment ℝ z w
    have hw : w ∈ ({x} : Set E) := by
      rw [← segment_same ℝ x, h]
      exact right_mem_segment ℝ z w
    exact Or.inl ⟨mem_singleton_iff.1 hz, mem_singleton_iff.1 hw⟩
  · have hz_mem : z ∈ segment ℝ x y := h ▸ left_mem_segment ℝ z w
    have hw_mem : w ∈ segment ℝ x y := h ▸ right_mem_segment ℝ z w
    have hx_mem : x ∈ segment ℝ z w := h.symm ▸ left_mem_segment ℝ x y
    have hy_mem : y ∈ segment ℝ z w := h.symm ▸ right_mem_segment ℝ x y
    rw [segment_eq_image] at hz_mem hw_mem hx_mem hy_mem
    rcases hz_mem with ⟨a, ha, hz_eq⟩
    rcases hw_mem with ⟨b, hb, hw_eq⟩
    rcases hx_mem with ⟨c, hc, hx_eq⟩
    rcases hy_mem with ⟨d, hd, hy_eq⟩
    have hnorm_zw : ‖z - w‖ = |b - a| * ‖x - y‖ := by
      rw [← hz_eq, ← hw_eq, lineMap_sub_lineMap, norm_smul, Real.norm_eq_abs]
    have hnorm_xy : ‖x - y‖ = |d - c| * ‖z - w‖ := by
      rw [← hx_eq, ← hy_eq, lineMap_sub_lineMap, norm_smul, Real.norm_eq_abs]
    have hdc_le : |d - c| ≤ 1 := abs_le.2 ⟨by linarith [hc.2, hd.1], by linarith [hc.1, hd.2]⟩
    have hba_le : |b - a| ≤ 1 := abs_le.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
    have hle1 : ‖x - y‖ ≤ ‖z - w‖ := by
      calc ‖x - y‖ = |d - c| * ‖z - w‖ := hnorm_xy
        _ ≤ 1 * ‖z - w‖ := mul_le_mul_of_nonneg_right hdc_le (norm_nonneg _)
        _ = ‖z - w‖ := one_mul _
    have hle2 : ‖z - w‖ ≤ ‖x - y‖ := by
      calc ‖z - w‖ = |b - a| * ‖x - y‖ := hnorm_zw
        _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hba_le (norm_nonneg _)
        _ = ‖x - y‖ := one_mul _
    have hba_eq : |b - a| = 1 := by
      have hmul : |b - a| * ‖x - y‖ = 1 * ‖x - y‖ := by
        rw [one_mul, ← hnorm_zw]
        exact le_antisymm hle2 hle1
      exact mul_right_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)) hmul
    rcases abs_sub_eq_one_of_mem_Icc ha hb hba_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      exact ⟨by simpa using hz_eq.symm, by simpa using hw_eq.symm⟩
    · right
      exact ⟨by simpa using hz_eq.symm, by simpa using hw_eq.symm⟩

/-- If a saturated segment `[z, w]` in `Ω` contains a transport ray `[x, y]` on `Ω`, then its
ordered endpoints coincide with `(x, y)`. -/
theorem IsTransportRayOn.endpoints_eq_of_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} {Ω : Set E} {x y z w : E}
    (hray : IsTransportRayOn u Ω x y) (hz : z ∈ Ω) (hw : w ∈ Ω) (hne : z ≠ w)
    (hzw : u z - u w = dist z w) (hsub : segment ℝ x y ⊆ segment ℝ z w) :
    z = x ∧ w = y := by
  have hseg : segment ℝ z w = segment ℝ x y := hray.2.2.2.2 z hz w hw hne hzw hsub
  rcases eq_or_eq_swap_of_segment_eq hseg.symm with h | ⟨hz_eq, hw_eq⟩
  · exact h
  · exfalso
    have hpos : 0 < dist x y := dist_pos.2 hray.2.2.1
    rw [hz_eq, hw_eq, dist_comm] at hzw
    linarith [hray.2.2.2.1]

end Definitions

/-! ### 2. Affinity along saturated segments -/

section Affinity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `1`-Lipschitz potential on a convex set `Ω` is affine along every saturated segment `[x, y]`
with `x, y ∈ Ω` and `u x - u y = dist x y`. -/
theorem lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist {u : E → ℝ} {Ω : Set E}
    (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxy : u x - u y = dist x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    u ((1 - t) • x + t • y) = (1 - t) * u x + t * u y := by
  let z : E := (1 - t) • x + t • y
  have hz : z ∈ Ω := hΩ hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hdist_xz : dist x z = t * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : x - z = t • (x - y) := by
      dsimp [z]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
  have hdist_zy : dist z y = (1 - t) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : z - y = (1 - t) • (x - y) := by
      dsimp [z]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
  have huxz : u x - u z ≤ dist x z := by
    have hd := hu.dist_le_mul x hx z hz
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    exact (le_abs_self _).trans hd
  have huzy : u z - u y ≤ dist z y := by
    have hd := hu.dist_le_mul z hz y hy
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    exact (le_abs_self _).trans hd
  have hsum : (u x - u z) + (u z - u y) = dist x z + dist z y := by
    rw [hdist_xz, hdist_zy]
    linarith [hxy]
  have huxz_eq : u x - u z = dist x z := by linarith
  change u z = (1 - t) * u x + t * u y
  rw [hdist_xz, ← hxy] at huxz_eq
  linarith

/-- Global `LipschitzWith 1` specialization of
`MeasureTheory.lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist`. -/
theorem lineMap_eq_of_lipschitzWith_one_sub_eq_dist {u : E → ℝ} (hu : LipschitzWith 1 u)
    {x y : E} (hxy : u x - u y = dist x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    u ((1 - t) • x + t • y) = (1 - t) * u x + t * u y :=
  lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist (lipschitzOnWith_univ.2 hu) convex_univ
    (mem_univ x) (mem_univ y) hxy ht

/-- Every ordered subsegment of a saturated segment for a `1`-Lipschitz potential on a convex set
`Ω` is again saturated. -/
theorem sub_eq_dist_on_segment {u : E → ℝ} {Ω : Set E} (hu : LipschitzOnWith 1 u Ω)
    (hΩ : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : u x - u y = dist x y)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    u ((1 - s) • x + s • y) - u ((1 - t) • x + t • y) =
      dist ((1 - s) • x + s • y) ((1 - t) • x + t • y) := by
  rw [lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy hs,
    lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy ht,
    dist_eq_norm, lineMap_sub_lineMap, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hst),
    ← dist_eq_norm, ← hxy]
  ring

/-- Global `LipschitzWith 1` specialization of `MeasureTheory.sub_eq_dist_on_segment`. -/
theorem sub_eq_dist_on_segment_of_lipschitzWith {u : E → ℝ} (hu : LipschitzWith 1 u)
    {x y : E} (hxy : u x - u y = dist x y) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    u ((1 - s) • x + s • y) - u ((1 - t) • x + t • y) =
      dist ((1 - s) • x + s • y) ((1 - t) • x + t • y) :=
  sub_eq_dist_on_segment (lipschitzOnWith_univ.2 hu) convex_univ (mem_univ x) (mem_univ y) hxy
    hs ht hst

end Affinity

/-! ### 3. Gradient norm bounds and interior differentiability -/

section InteriorDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `u` is `K`-Lipschitz on a neighborhood of `x` and has gradient `g` at `x`, then `‖g‖ ≤ K`.
-/
theorem norm_le_of_hasGradientAt_lipschitzOnWith {u : E → ℝ} {s : Set E} {K : ℝ≥0}
    {g x : E} (hs : s ∈ 𝓝 x) (hu : LipschitzOnWith K u s) (hg : HasGradientAt u g x) :
    ‖g‖ ≤ K := by
  rw [← (toDual ℝ E).norm_map g]
  exact hg.hasFDerivAt.le_of_lipschitzOn hs hu

/-- If `u` is globally `K`-Lipschitz and has gradient `g` at `x`, then `‖g‖ ≤ K`. -/
theorem norm_gradient_le_of_lipschitzWith {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    {g x : E} (hg : HasGradientAt u g x) : ‖g‖ ≤ K :=
  norm_le_of_hasGradientAt_lipschitzOnWith univ_mem (lipschitzOnWith_univ.2 hu) hg

/-- For every globally `K`-Lipschitz function `u : E → ℝ`, its Hilbert-space gradient satisfies
`‖∇ u x‖ ≤ K` everywhere. -/
theorem norm_gradient_apply_le_of_lipschitzWith {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (x : E) : ‖∇ u x‖ ≤ K := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ hu

/-- If `u` is `K`-Lipschitz on a convex set `Ω` with nonempty interior and has within-`Ω`
gradient `g` at `x ∈ Ω`, then `‖g‖ ≤ K`. -/
theorem norm_le_of_hasGradientWithinAt_lipschitzOnWith {u : E → ℝ} {Ω : Set E} {K : ℝ≥0}
    (hΩ : Convex ℝ Ω) (hint : (interior Ω).Nonempty) (hu : LipschitzOnWith K u Ω)
    {g x : E} (hx : x ∈ Ω) (hg : HasGradientWithinAt u g Ω x) :
    ‖g‖ ≤ K := by
  by_cases hg0 : g = 0
  · subst hg0
    simp [K.coe_nonneg]
  obtain ⟨y₀, hy₀⟩ := hint
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hy₀)
  let e : E := (‖g‖)⁻¹ • g
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hg0
  have hge_inner : ⟪g, e⟫_ℝ = ‖g‖ := by
    dsimp [e]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hg0), one_mul]
  let z : E := y₀ + (ρ / 2) • e
  have hz_ball : z ∈ ball y₀ ρ := by
    rw [mem_ball, dist_eq_norm, show z - y₀ = (ρ / 2) • e by dsimp [z]; module, norm_smul,
      he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hy₀_mem : y₀ ∈ Ω := interior_subset hy₀
  have hz_mem : z ∈ Ω := interior_subset (hρ_ball hz_ball)
  let R : ℝ := max ‖y₀ - x‖ ‖z - x‖ + 1
  have hR_pos : 0 < R := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη_pos : 0 < ε * (ρ / 2) / (2 * R) := by positivity
  have hlo := Asymptotics.isLittleO_iff.1 (hasGradientWithinAt_iff_isLittleO.1 hg) hη_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hlo
  let t : ℝ := min (1 / 2) (δ / (2 * R))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_δ : t ≤ δ / (2 * R) := min_le_right _ _
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, by linarith⟩
  let p₁ : E := (1 - t) • x + t • y₀
  let p₂ : E := (1 - t) • x + t • z
  have hp₁_mem : p₁ ∈ Ω := hΩ hx hy₀_mem (sub_nonneg.2 ht_Icc.2) ht_Icc.1 (sub_add_cancel 1 t)
  have hp₂_mem : p₂ ∈ Ω := hΩ hx hz_mem (sub_nonneg.2 ht_Icc.2) ht_Icc.1 (sub_add_cancel 1 t)
  have hp₁_sub : p₁ - x = t • (y₀ - x) := by dsimp [p₁]; module
  have hp₂_sub : p₂ - x = t • (z - x) := by dsimp [p₂]; module
  have hp₂_sub_p₁ : p₂ - p₁ = (t * (ρ / 2)) • e := by
    dsimp [p₁, p₂, z]
    module
  have hdist_p₁ : dist p₁ x < δ := by
    rw [dist_eq_norm, hp₁_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hyx_lt : ‖y₀ - x‖ < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    calc t * ‖y₀ - x‖ ≤ t * R := mul_le_mul_of_nonneg_left hyx_lt.le ht_pos.le
      _ ≤ (δ / (2 * R)) * R := mul_le_mul_of_nonneg_right ht_le_δ hR_pos.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ_pos
  have hdist_p₂ : dist p₂ x < δ := by
    rw [dist_eq_norm, hp₂_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hzx_lt : ‖z - x‖ < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    calc t * ‖z - x‖ ≤ t * R := mul_le_mul_of_nonneg_left hzx_lt.le ht_pos.le
      _ ≤ (δ / (2 * R)) * R := mul_le_mul_of_nonneg_right ht_le_δ hR_pos.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ_pos
  have herr₁ : |u p₁ - u x - ⟪g, p₁ - x⟫_ℝ| ≤ (ε * (ρ / 2) / (2 * R)) * (t * R) := by
    have h1 : ‖u p₁ - u x - ⟪g, p₁ - x⟫_ℝ‖ ≤ (ε * (ρ / 2) / (2 * R)) * ‖p₁ - x‖ :=
      hδ ⟨mem_ball.2 hdist_p₁, hp₁_mem⟩
    have hp₁_norm : ‖p₁ - x‖ = t * ‖y₀ - x‖ := by
      rw [hp₁_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [Real.norm_eq_abs, hp₁_norm] at h1
    have hyx_lt : ‖y₀ - x‖ ≤ R := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    refine h1.trans ?_
    gcongr
  have herr₂ : |u p₂ - u x - ⟪g, p₂ - x⟫_ℝ| ≤ (ε * (ρ / 2) / (2 * R)) * (t * R) := by
    have h2 : ‖u p₂ - u x - ⟪g, p₂ - x⟫_ℝ‖ ≤ (ε * (ρ / 2) / (2 * R)) * ‖p₂ - x‖ :=
      hδ ⟨mem_ball.2 hdist_p₂, hp₂_mem⟩
    have hp₂_norm : ‖p₂ - x‖ = t * ‖z - x‖ := by
      rw [hp₂_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [Real.norm_eq_abs, hp₂_norm] at h2
    have hzx_lt : ‖z - x‖ ≤ R := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    refine h2.trans ?_
    gcongr
  have hlip : u p₂ - u p₁ ≤ (K : ℝ) * (t * (ρ / 2)) := by
    have hd := hu.dist_le_mul p₂ hp₂_mem p₁ hp₁_mem
    rw [Real.dist_eq, dist_eq_norm, hp₂_sub_p₁, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (by positivity)] at hd
    exact (le_abs_self _).trans hd
  have hinner : ⟪g, p₂ - x⟫_ℝ - ⟪g, p₁ - x⟫_ℝ = t * (ρ / 2) * ‖g‖ := by
    rw [← inner_sub_right, show (p₂ - x) - (p₁ - x) = p₂ - p₁ by abel, hp₂_sub_p₁,
      inner_smul_right, hge_inner]
  have hη_mul : (ε * (ρ / 2) / (2 * R)) * (t * R) = t * (ρ / 2) * (ε / 2) := by
    field_simp
  rw [hη_mul] at herr₁ herr₂
  have hcomb : t * (ρ / 2) * ‖g‖ ≤ t * (ρ / 2) * ((K : ℝ) + ε) := by
    have h1 := (abs_le.1 herr₁).2
    have h2 := (abs_le.1 herr₂).1
    linarith
  have hscale : 0 < t * (ρ / 2) := by positivity
  exact le_of_mul_le_mul_left hcomb hscale

/-- At any point `z` lying both on a saturated open segment `openSegment ℝ x y` (`x, y ∈ Ω`) and
in `interior Ω`, a `1`-Lipschitz potential on a convex set `Ω` is Fréchet differentiable with
gradient `(‖x - y‖)⁻¹ • (x - y)`. -/
theorem hasGradientAt_interior_openSegment_of_lipschitzOnWith_one {u : E → ℝ} {Ω : Set E}
    (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω) {x y z : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hne : x ≠ y) (hxy : u x - u y = dist x y) (hz_seg : z ∈ openSegment ℝ x y)
    (hz_int : z ∈ interior Ω) :
    HasGradientAt u ((‖x - y‖)⁻¹ • (x - y)) z := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hz_int)
  rw [openSegment_eq_image] at hz_seg
  rcases hz_seg with ⟨t, ht, rfl⟩
  let d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_sub_pos_iff.2 hne
  let e : E := d⁻¹ • (x - y)
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hne)
  let m : ℝ := min t (1 - t)
  have hm_pos : 0 < m := lt_min ht.1 (sub_pos.2 ht.2)
  have htm_mem : t - m ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (min_le_left _ _), by linarith [ht.2, hm_pos]⟩
  have htp_mem : t + m ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1, hm_pos], by linarith [min_le_right t (1 - t)]⟩
  let r : ℝ := m * d
  have hr_pos : 0 < r := mul_pos hm_pos hd_pos
  let z₀ : E := (1 - t) • x + t • y
  have hz_plus_eq : z₀ + r • e = (1 - (t - m)) • x + (t - m) • y := by
    dsimp [z₀, r, e, d]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]
    module
  have hz_minus_eq : z₀ - r • e = (1 - (t + m)) • x + (t + m) • y := by
    dsimp [z₀, r, e, d]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]
    module
  have hz_plus_mem : z₀ + r • e ∈ Ω := by
    rw [hz_plus_eq]
    exact hΩ hx hy (sub_nonneg.2 htm_mem.2) htm_mem.1 (sub_add_cancel 1 (t - m))
  have hz_minus_mem : z₀ - r • e ∈ Ω := by
    rw [hz_minus_eq]
    exact hΩ hx hy (sub_nonneg.2 htp_mem.2) htp_mem.1 (sub_add_cancel 1 (t + m))
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hu_plus : u (z₀ + r • e) = u z₀ + r := by
    rw [hz_plus_eq, lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy htm_mem,
      lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy ht_Icc]
    dsimp [r, d]
    rw [← dist_eq_norm, ← hxy]
    ring
  have hu_minus : u (z₀ - r • e) = u z₀ - r := by
    rw [hz_minus_eq, lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy htp_mem,
      lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy ht_Icc]
    dsimp [r, d]
    rw [← dist_eq_norm, ← hxy]
    ring
  have hquad : ∀ h : E, ‖h‖ < min (r / 2) δ →
      |u (z₀ + h) - u z₀ - ⟪e, h⟫_ℝ| ≤ r⁻¹ * ‖h‖ ^ 2 := by
    intro h hh
    have hh_r : ‖h‖ ≤ r / 2 := (hh.trans_le (min_le_left _ _)).le
    have hh_δ : z₀ + h ∈ Ω := by
      apply interior_subset
      apply hδ_ball
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hh.trans_le (min_le_right _ _)
    let a : ℝ := ⟪e, h⟫_ℝ
    have ha_abs : |a| ≤ ‖h‖ := by
      simpa [a, he_norm, one_mul] using abs_real_inner_le_norm e h
    have ha_le : a ≤ r / 2 := (le_abs_self a).trans (ha_abs.trans hh_r)
    have hneg_a_le : -a ≤ r / 2 := (neg_le_abs a).trans (ha_abs.trans hh_r)
    have hnorm_sub : ‖r • e - h‖ ≤ r - a + ‖h‖ ^ 2 / r := by
      have hsq : ‖r • e - h‖ ^ 2 ≤ (r - a + ‖h‖ ^ 2 / r) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, he_norm, mul_one, Real.norm_of_nonneg hr_pos.le,
          real_inner_smul_left]
        have hid : (r - a + ‖h‖ ^ 2 / r) ^ 2 - (r ^ 2 - 2 * (r * a) + ‖h‖ ^ 2) =
            (1 - 2 * a / r) * ‖h‖ ^ 2 + a ^ 2 + (‖h‖ ^ 2 / r) ^ 2 := by
          field_simp
          ring
        have h1_nonneg : 0 ≤ 1 - 2 * a / r := by
          have : 2 * a / r ≤ 1 := (div_le_one hr_pos).2 (by linarith)
          linarith
        have hdiff_nonneg : 0 ≤ (1 - 2 * a / r) * ‖h‖ ^ 2 + a ^ 2 + (‖h‖ ^ 2 / r) ^ 2 :=
          by positivity
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by
        have : 0 ≤ r - a := by linarith
        positivity)).1 hsq
    have hnorm_add : ‖r • e + h‖ ≤ r + a + ‖h‖ ^ 2 / r := by
      have hsq : ‖r • e + h‖ ^ 2 ≤ (r + a + ‖h‖ ^ 2 / r) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, he_norm, mul_one, Real.norm_of_nonneg hr_pos.le,
          real_inner_smul_left]
        have hid : (r + a + ‖h‖ ^ 2 / r) ^ 2 - (r ^ 2 + 2 * (r * a) + ‖h‖ ^ 2) =
            (1 + 2 * a / r) * ‖h‖ ^ 2 + a ^ 2 + (‖h‖ ^ 2 / r) ^ 2 := by
          field_simp
          ring
        have h1_nonneg : 0 ≤ 1 + 2 * a / r := by
          have : -1 ≤ 2 * a / r := (le_div_iff₀ hr_pos).2 (by linarith)
          linarith
        have hdiff_nonneg : 0 ≤ (1 + 2 * a / r) * ‖h‖ ^ 2 + a ^ 2 + (‖h‖ ^ 2 / r) ^ 2 :=
          by positivity
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by
        have : 0 ≤ r + a := by linarith
        positivity)).1 hsq
    have hupper : u (z₀ + h) - u z₀ ≤ a + ‖h‖ ^ 2 / r := by
      have hd := hu.dist_le_mul (z₀ + h) hh_δ (z₀ - r • e) hz_minus_mem
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
        show (z₀ + h) - (z₀ - r • e) = r • e + h by module] at hd
      have hle := (le_abs_self _).trans (hd.trans hnorm_add)
      rw [hu_minus] at hle
      linarith
    have hlower : a - ‖h‖ ^ 2 / r ≤ u (z₀ + h) - u z₀ := by
      have hd := hu.dist_le_mul (z₀ + r • e) hz_plus_mem (z₀ + h) hh_δ
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
        show (z₀ + r • e) - (z₀ + h) = r • e - h by module] at hd
      have hle := (le_abs_self _).trans (hd.trans hnorm_sub)
      rw [hu_plus] at hle
      linarith
    rw [abs_le]
    have hdiv : ‖h‖ ^ 2 / r = r⁻¹ * ‖h‖ ^ 2 := div_eq_inv_mul _ _
    exact ⟨by linarith, by linarith⟩
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let ρ₀ : ℝ := min (min (r / 2) δ) (c * r)
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min (by positivity) hδ_pos) (mul_pos hc hr_pos)
  refine Metric.eventually_nhds_iff.2 ⟨ρ₀, hρ₀_pos, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh_min : ‖h‖ < min (r / 2) δ := hh.trans_le (min_le_left _ _)
  have hh_cr : ‖h‖ ≤ c * r := (hh.trans_le (min_le_right _ _)).le
  have h1 := hquad h hh_min
  rw [Real.norm_eq_abs]
  calc |u (z₀ + h) - u z₀ - ⟪e, h⟫_ℝ| ≤ r⁻¹ * ‖h‖ ^ 2 := h1
    _ = (r⁻¹ * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        gcongr
        rw [inv_mul_le_iff₀ hr_pos]
        linarith

/-- Global `LipschitzWith 1` interior differentiability along any saturated open segment: if
`u : E → ℝ` is `1`-Lipschitz, `x ≠ y`, `u x - u y = dist x y`, and `z ∈ openSegment ℝ x y`, then
`HasGradientAt u ((‖x - y‖)⁻¹ • (x - y)) z`. -/
theorem hasGradientAt_openSegment_of_lipschitzWith_one {u : E → ℝ} (hu : LipschitzWith 1 u)
    {x y z : E} (hne : x ≠ y) (hxy : u x - u y = dist x y) (hz : z ∈ openSegment ℝ x y) :
    HasGradientAt u ((‖x - y‖)⁻¹ • (x - y)) z :=
  hasGradientAt_interior_openSegment_of_lipschitzOnWith_one (lipschitzOnWith_univ.2 hu)
    convex_univ (mem_univ x) (mem_univ y) hne hxy hz (by simp)

/-- On any saturated open segment `openSegment ℝ x y` of a `1`-Lipschitz potential `u`, the
gradient equals `(‖x - y‖)⁻¹ • (x - y)`. -/
theorem gradient_eq_unitVec_of_mem_openSegment {u : E → ℝ} (hu : LipschitzWith 1 u)
    {x y z : E} (hne : x ≠ y) (hxy : u x - u y = dist x y) (hz : z ∈ openSegment ℝ x y) :
    ∇ u z = (‖x - y‖)⁻¹ • (x - y) :=
  (hasGradientAt_openSegment_of_lipschitzWith_one hu hne hxy hz).gradient

/-- Domain-interior version of `MeasureTheory.gradient_eq_unitVec_of_mem_openSegment` for a
`1`-Lipschitz potential on a convex set `Ω`. -/
theorem gradient_eq_unitVec_of_interior_mem_openSegment {u : E → ℝ} {Ω : Set E}
    (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω) {x y z : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hne : x ≠ y) (hxy : u x - u y = dist x y) (hz_seg : z ∈ openSegment ℝ x y)
    (hz_int : z ∈ interior Ω) :
    ∇ u z = (‖x - y‖)⁻¹ • (x - y) :=
  (hasGradientAt_interior_openSegment_of_lipschitzOnWith_one hu hΩ hx hy hne hxy hz_seg
    hz_int).gradient

end InteriorDifferentiability

/-! ### 4. Endpoint gradient extension and transport ray uniqueness -/

section EndpointGradientAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `u` is `1`-Lipschitz on a convex set `Ω`, `[x, y]` is a saturated segment in `Ω`, and
`u` has within-`Ω` gradient `g` with `‖g‖ ≤ 1` at `z = (1 - t) • x + t • y` (`t ∈ [0, 1]`),
then `g = (‖x - y‖)⁻¹ • (x - y)`. -/
theorem eq_unitVec_of_hasGradientWithinAt_of_norm_le_one {u : E → ℝ} {Ω : Set E}
    (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω) {x y g : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hne : x ≠ y) (hxy : u x - u y = dist x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hg_norm : ‖g‖ ≤ 1) (hg : HasGradientWithinAt u g Ω ((1 - t) • x + t • y)) :
    g = (‖x - y‖)⁻¹ • (x - y) := by
  let z : E := (1 - t) • x + t • y
  let d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_sub_pos_iff.2 hne
  let e : E := d⁻¹ • (x - y)
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hne)
  have hinner_d : ⟪g, x - y⟫_ℝ = d := by
    have hdiff_le : ∀ ε > 0, |⟪g, x - y⟫_ℝ - d| ≤ ε * d := by
      intro ε hε
      have hlo := Asymptotics.isLittleO_iff.1 (hasGradientWithinAt_iff_isLittleO.1 hg) hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hlo
      rcases lt_or_ge t 1 with ht1 | ht1
      · let s : ℝ := min ((1 - t) / 2) (δ / (2 * d))
        have hs_pos : 0 < s := lt_min (by linarith) (by positivity)
        have hts_mem : t + s ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [ht.1, hs_pos], by linarith [min_le_left ((1 - t) / 2) (δ / (2 * d))]⟩
        let p : E := (1 - (t + s)) • x + (t + s) • y
        have hp_mem : p ∈ Ω := hΩ hx hy (sub_nonneg.2 hts_mem.2) hts_mem.1 (sub_add_cancel 1 _)
        have hp_sub : p - z = (-s) • (x - y) := by
          dsimp [p, z]
          module
        have hp_dist : dist p z < δ := by
          rw [dist_eq_norm, hp_sub, norm_smul, Real.norm_of_nonpos (by linarith)]
          calc (-(-s)) * ‖x - y‖ = s * d := by dsimp [d]; ring
            _ ≤ (δ / (2 * d)) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
            _ = δ / 2 := by field_simp
            _ < δ := half_lt_self hδ_pos
        have hu_sub : u p - u z = -s * d := by
          rw [show u p = (1 - (t + s)) * u x + (t + s) * u y from
            lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy hts_mem,
            show u z = (1 - t) * u x + t * u y from
              lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy ht]
          dsimp [d]
          rw [← dist_eq_norm, ← hxy]
          ring
        have hbound : ‖u p - u z - ⟪g, p - z⟫_ℝ‖ ≤ ε * ‖p - z‖ :=
          hδ ⟨mem_ball.2 hp_dist, hp_mem⟩
        rw [Real.norm_eq_abs, hp_sub, hu_sub, inner_smul_right, norm_smul,
          Real.norm_of_nonpos (by linarith)] at hbound
        have hrewrite : |-s * d - (-s) * ⟪g, x - y⟫_ℝ| = s * |⟪g, x - y⟫_ℝ - d| := by
          rw [show -s * d - (-s) * ⟪g, x - y⟫_ℝ = s * (⟪g, x - y⟫_ℝ - d) by ring, abs_mul,
            abs_of_pos hs_pos]
        rw [hrewrite] at hbound
        have hrhs : ε * ((-(-s)) * ‖x - y‖) = s * (ε * d) := by
          dsimp [d]
          ring
        rw [hrhs] at hbound
        exact le_of_mul_le_mul_left hbound hs_pos
      · have ht_pos : 0 < t := by linarith
        let s : ℝ := min (t / 2) (δ / (2 * d))
        have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
        have hts_mem : t - s ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [min_le_left (t / 2) (δ / (2 * d))], by linarith [ht.2, hs_pos]⟩
        let p : E := (1 - (t - s)) • x + (t - s) • y
        have hp_mem : p ∈ Ω := hΩ hx hy (sub_nonneg.2 hts_mem.2) hts_mem.1 (sub_add_cancel 1 _)
        have hp_sub : p - z = s • (x - y) := by
          dsimp [p, z]
          module
        have hp_dist : dist p z < δ := by
          rw [dist_eq_norm, hp_sub, norm_smul, Real.norm_of_nonneg hs_pos.le]
          calc s * ‖x - y‖ = s * d := rfl
            _ ≤ (δ / (2 * d)) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
            _ = δ / 2 := by field_simp
            _ < δ := half_lt_self hδ_pos
        have hu_sub : u p - u z = s * d := by
          rw [show u p = (1 - (t - s)) * u x + (t - s) * u y from
            lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy hts_mem,
            show u z = (1 - t) * u x + t * u y from
              lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy ht]
          dsimp [d]
          rw [← dist_eq_norm, ← hxy]
          ring
        have hbound : ‖u p - u z - ⟪g, p - z⟫_ℝ‖ ≤ ε * ‖p - z‖ :=
          hδ ⟨mem_ball.2 hp_dist, hp_mem⟩
        rw [Real.norm_eq_abs, hp_sub, hu_sub, inner_smul_right, norm_smul,
          Real.norm_of_nonneg hs_pos.le] at hbound
        have hrewrite : |s * d - s * ⟪g, x - y⟫_ℝ| = s * |⟪g, x - y⟫_ℝ - d| := by
          rw [show s * d - s * ⟪g, x - y⟫_ℝ = s * -(⟪g, x - y⟫_ℝ - d) by ring, abs_mul,
            abs_neg, abs_of_pos hs_pos]
        rw [hrewrite] at hbound
        have hrhs : ε * (s * ‖x - y‖) = s * (ε * d) := by dsimp [d]; ring
        rw [hrhs] at hbound
        exact le_of_mul_le_mul_left hbound hs_pos
    have hzero : |⟪g, x - y⟫_ℝ - d| ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have h1 := hdiff_le (η / d) (div_pos hη hd_pos)
      rw [div_mul_cancel₀ _ hd_pos.ne'] at h1
      linarith
    linarith [abs_nonpos_iff.1 hzero]
  have hinner_e : ⟪g, e⟫_ℝ = 1 := by
    dsimp [e]
    rw [inner_smul_right, hinner_d, inv_mul_cancel₀ hd_pos.ne']
  have hsq : ‖g - e‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hinner_e, he_norm]
    have hg_sq : ‖g‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg g, hg_norm]
    linarith
  have hnorm_zero : ‖g - e‖ = 0 := by
    nlinarith [sq_nonneg ‖g - e‖, norm_nonneg (g - e)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm_zero)

/-- Unconstrained-gradient version of
`MeasureTheory.eq_unitVec_of_hasGradientWithinAt_of_norm_le_one` assuming `HasGradientAt u g z`
and `‖g‖ ≤ 1` on a convex set `Ω`. -/
theorem eq_unitVec_of_hasGradientAt_of_norm_le_one {u : E → ℝ} {Ω : Set E}
    (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω) {x y g : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hne : x ≠ y) (hxy : u x - u y = dist x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hg_norm : ‖g‖ ≤ 1) (hg : HasGradientAt u g ((1 - t) • x + t • y)) :
    g = (‖x - y‖)⁻¹ • (x - y) :=
  eq_unitVec_of_hasGradientWithinAt_of_norm_le_one hu hΩ hx hy hne hxy ht hg_norm
    (hg.hasFDerivAt.hasFDerivWithinAt)

/-- If `u` is `1`-Lipschitz on a convex set `Ω` with nonempty interior, `[x, y]` is saturated in
`Ω`, and `u` has within-`Ω` gradient `g` at `(1 - t) • x + t • y` (`t ∈ [0, 1]`), then
`g = (‖x - y‖)⁻¹ • (x - y)`. -/
theorem eq_unitVec_of_hasGradientWithinAt_lipschitzOnWith_one {u : E → ℝ} {Ω : Set E}
    (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    {x y g : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hne : x ≠ y) (hxy : u x - u y = dist x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hg : HasGradientWithinAt u g Ω ((1 - t) • x + t • y)) :
    g = (‖x - y‖)⁻¹ • (x - y) := by
  have hz : (1 - t) • x + t • y ∈ Ω := hΩ hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hgnorm : ‖g‖ ≤ 1 := by
    simpa using norm_le_of_hasGradientWithinAt_lipschitzOnWith hΩ hint hu hz hg
  exact eq_unitVec_of_hasGradientWithinAt_of_norm_le_one hu hΩ hx hy hne hxy ht hgnorm hg

/-- Gradient extension to closed saturated segments: if `u` is globally `1`-Lipschitz,
`x ≠ y`, `u x - u y = dist x y`, and `u` has gradient `g` at `(1 - t) • x + t • y` (`t ∈ [0, 1]`),
then `g = (‖x - y‖)⁻¹ • (x - y)`. -/
theorem eq_unitVec_of_hasGradientAt_of_sub_eq_dist {u : E → ℝ} (hu : LipschitzWith 1 u)
    {x y g : E} (hne : x ≠ y) (hxy : u x - u y = dist x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : HasGradientAt u g ((1 - t) • x + t • y)) :
    g = (‖x - y‖)⁻¹ • (x - y) :=
  eq_unitVec_of_hasGradientAt_of_norm_le_one (lipschitzOnWith_univ.2 hu) convex_univ
    (mem_univ x) (mem_univ y) hne hxy ht
    (by simpa using norm_gradient_le_of_lipschitzWith hu hg) hg

/-- At any differentiability point `z ∈ segment ℝ x y` of a globally `1`-Lipschitz potential `u`
along a saturated segment `[x, y]`, `∇ u z = (‖x - y‖)⁻¹ • (x - y)`. -/
theorem gradient_eq_of_mem_segment_of_differentiableAt {u : E → ℝ} (hu : LipschitzWith 1 u)
    {x y z : E} (hne : x ≠ y) (hxy : u x - u y = dist x y) (hz : z ∈ segment ℝ x y)
    (hdiff : DifferentiableAt ℝ u z) :
    ∇ u z = (‖x - y‖)⁻¹ • (x - y) := by
  rw [segment_eq_image] at hz
  rcases hz with ⟨t, ht, rfl⟩
  exact eq_unitVec_of_hasGradientAt_of_sub_eq_dist hu hne hxy ht hdiff.hasGradientAt

/-- If a differentiability point `z` of a globally `1`-Lipschitz potential `u` belongs to two
saturated segments `[x₁, y₁]` and `[x₂, y₂]`, their unit directions agree. -/
theorem transportRay_unique_of_differentiableAt {u : E → ℝ} (hu : LipschitzWith 1 u)
    {x₁ y₁ x₂ y₂ z : E} (h₁ : IsTransportSegment u x₁ y₁) (h₂ : IsTransportSegment u x₂ y₂)
    (hz₁ : z ∈ segment ℝ x₁ y₁) (hz₂ : z ∈ segment ℝ x₂ y₂) (hdiff : DifferentiableAt ℝ u z) :
    (‖x₁ - y₁‖)⁻¹ • (x₁ - y₁) = (‖x₂ - y₂‖)⁻¹ • (x₂ - y₂) := by
  rw [← gradient_eq_of_mem_segment_of_differentiableAt hu h₁.1 h₁.2 hz₁ hdiff,
    ← gradient_eq_of_mem_segment_of_differentiableAt hu h₂.1 h₂.2 hz₂ hdiff]

private lemma segment_endpoint_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : F → ℝ} {Ω : Set F} (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω)
    {x y z : F} {t : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (hne : x ≠ y) (hxy : u x - u y = dist x y)
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : (1 - t) • x + t • y = z) :
    x = z + (t * ‖x - y‖) • ((‖x - y‖)⁻¹ • (x - y)) ∧
      y = z - ((1 - t) * ‖x - y‖) • ((‖x - y‖)⁻¹ • (x - y)) ∧
      u x - u z = t * ‖x - y‖ ∧ u z - u y = (1 - t) * ‖x - y‖ := by
  have hd : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hne
  have huz : u z = (1 - t) * u x + t * u y :=
    hz ▸ lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hx hy hxy ht
  have hdrop : u x - u y = ‖x - y‖ := hxy.trans (dist_eq_norm x y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hz, smul_smul, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
    module
  · rw [← hz, smul_smul, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
    module
  · rw [huz, ← hdrop]
    ring
  · rw [huz, ← hdrop]
    ring

private lemma sub_segment_of_ray {F : Type*} [AddCommGroup F] [Module ℝ F] (z e : F)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    segment ℝ (z + a₁ • e) (z - b₁ • e) ⊆ segment ℝ (z + a₂ • e) (z - b₂ • e) := by
  by_cases hsum : a₂ + b₂ = 0
  · have ha₂0 : a₂ = 0 := by linarith
    have hb₂0 : b₂ = 0 := by linarith
    have ha₁0 : a₁ = 0 := by linarith
    have hb₁0 : b₁ = 0 := by linarith
    simp [ha₁0, hb₁0, ha₂0, hb₂0]
  · have hpos : 0 < a₂ + b₂ := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    have hcomb_vec : ∀ c₁ c₂ : ℝ,
        c₁ • (z + a₂ • e) + c₂ • (z - b₂ • e) = (c₁ + c₂) • z + (c₁ * a₂ - c₂ * b₂) • e := by
      intro c₁ c₂
      module
    have ha_mem : z + a₁ • e ∈ segment ℝ (z + a₂ • e) (z - b₂ • e) := by
      refine ⟨(a₁ + b₂) / (a₂ + b₂), (a₂ - a₁) / (a₂ + b₂), div_nonneg (by linarith) hpos.le,
        div_nonneg (by linarith) hpos.le, by field_simp; ring, ?_⟩
      rw [hcomb_vec, show (a₁ + b₂) / (a₂ + b₂) + (a₂ - a₁) / (a₂ + b₂) = 1 by
            field_simp; ring, one_smul,
        show (a₁ + b₂) / (a₂ + b₂) * a₂ - (a₂ - a₁) / (a₂ + b₂) * b₂ = a₁ by field_simp; ring]
    have hb_mem : z - b₁ • e ∈ segment ℝ (z + a₂ • e) (z - b₂ • e) := by
      refine ⟨(b₂ - b₁) / (a₂ + b₂), (a₂ + b₁) / (a₂ + b₂), div_nonneg (by linarith) hpos.le,
        div_nonneg (by linarith) hpos.le, by field_simp; ring, ?_⟩
      rw [hcomb_vec, show (b₂ - b₁) / (a₂ + b₂) + (a₂ + b₁) / (a₂ + b₂) = 1 by
            field_simp; ring, one_smul,
        show (b₂ - b₁) / (a₂ + b₂) * a₂ - (a₂ + b₁) / (a₂ + b₂) * b₂ = -b₁ by
            field_simp; ring, sub_eq_add_neg, neg_smul]
    exact (convex_segment _ _).segment_subset ha_mem hb_mem

private lemma unitVec_eq_implies_ray_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : F → ℝ} {Ω : Set F} (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω)
    {x₁ y₁ x₂ y₂ z : F} (h₁ : IsTransportRayOn u Ω x₁ y₁) (h₂ : IsTransportRayOn u Ω x₂ y₂)
    (hz₁ : z ∈ segment ℝ x₁ y₁) (hz₂ : z ∈ segment ℝ x₂ y₂)
    (he : (‖x₁ - y₁‖)⁻¹ • (x₁ - y₁) = (‖x₂ - y₂‖)⁻¹ • (x₂ - y₂)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rw [segment_eq_image] at hz₁ hz₂
  rcases hz₁ with ⟨t₁, ht₁, hz₁_eq⟩
  rcases hz₂ with ⟨t₂, ht₂, hz₂_eq⟩
  let d₁ : ℝ := ‖x₁ - y₁‖
  let d₂ : ℝ := ‖x₂ - y₂‖
  let e : F := d₁⁻¹ • (x₁ - y₁)
  have hd₁ : 0 < d₁ := norm_sub_pos_iff.2 h₁.2.2.1
  have hd₂ : 0 < d₂ := norm_sub_pos_iff.2 h₂.2.2.1
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 h₁.2.2.1)
  obtain ⟨hx₁_eq, hy₁_eq, hx₁z, hzy₁⟩ :=
    segment_endpoint_split hu hΩ h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 ht₁ hz₁_eq
  obtain ⟨hx₂_eq, hy₂_eq, hx₂z, hzy₂⟩ :=
    segment_endpoint_split hu hΩ h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1 ht₂ hz₂_eq
  have hx₂_eq' : x₂ = z + (t₂ * d₂) • e := by simpa [e, d₁, d₂, he] using hx₂_eq
  have hy₂_eq' : y₂ = z - ((1 - t₂) * d₂) • e := by simpa [e, d₁, d₂, he] using hy₂_eq
  have hcombine : ∀ {x' y' : F} {a' b' : ℝ}, x' ∈ Ω → y' ∈ Ω → 0 ≤ a' → 0 ≤ b' → 0 < a' + b' →
      x' = z + a' • e → y' = z - b' • e → u x' - u y' = a' + b' →
      t₁ * d₁ ≤ a' → (1 - t₁) * d₁ ≤ b' → t₂ * d₂ ≤ a' → (1 - t₂) * d₂ ≤ b' →
      x₁ = x₂ ∧ y₁ = y₂ := by
    intro x' y' a' b' hx' hy' ha' hb' hsum_pos hx'_eq hy'_eq hu' ha1 hb1 ha2 hb2
    have hne' : x' ≠ y' := by
      intro heq
      have hnorm0 : ‖x' - y'‖ = 0 := by rw [heq, sub_self, norm_zero]
      rw [hx'_eq, hy'_eq, show (z + a' • e) - (z - b' • e) = (a' + b') • e by module, norm_smul,
        he_norm, mul_one, Real.norm_of_nonneg hsum_pos.le] at hnorm0
      linarith
    have hdist' : u x' - u y' = dist x' y' := by
      rw [hu', dist_eq_norm, hx'_eq, hy'_eq,
        show (z + a' • e) - (z - b' • e) = (a' + b') • e by module, norm_smul, he_norm,
        mul_one, Real.norm_of_nonneg hsum_pos.le]
    have hsub1 : segment ℝ x₁ y₁ ⊆ segment ℝ x' y' := by
      rw [show segment ℝ x₁ y₁ = segment ℝ (z + (t₁ * d₁) • e) (z - ((1 - t₁) * d₁) • e) from
          congrArg₂ (segment ℝ) hx₁_eq hy₁_eq,
        show segment ℝ x' y' = segment ℝ (z + a' • e) (z - b' • e) from
          congrArg₂ (segment ℝ) hx'_eq hy'_eq]
      exact sub_segment_of_ray z e (mul_nonneg ht₁.1 hd₁.le)
        (mul_nonneg (sub_nonneg.2 ht₁.2) hd₁.le) ha1 hb1
    have hsub2 : segment ℝ x₂ y₂ ⊆ segment ℝ x' y' := by
      rw [show segment ℝ x₂ y₂ = segment ℝ (z + (t₂ * d₂) • e) (z - ((1 - t₂) * d₂) • e) from
          congrArg₂ (segment ℝ) hx₂_eq' hy₂_eq',
        show segment ℝ x' y' = segment ℝ (z + a' • e) (z - b' • e) from
          congrArg₂ (segment ℝ) hx'_eq hy'_eq]
      exact sub_segment_of_ray z e (mul_nonneg ht₂.1 hd₂.le)
        (mul_nonneg (sub_nonneg.2 ht₂.2) hd₂.le) ha2 hb2
    obtain ⟨rfl, rfl⟩ := h₁.endpoints_eq_of_subset hx' hy' hne' hdist' hsub1
    obtain ⟨rfl, rfl⟩ := h₂.endpoints_eq_of_subset hx' hy' hne' hdist' hsub2
    exact ⟨rfl, rfl⟩
  rcases le_total (t₁ * d₁) (t₂ * d₂) with ha | ha <;>
    rcases le_total ((1 - t₁) * d₁) ((1 - t₂) * d₂) with hb | hb
  · exact hcombine h₂.1 h₂.2.1 (mul_nonneg ht₂.1 hd₂.le) (mul_nonneg (sub_nonneg.2 ht₂.2) hd₂.le)
      (by linarith) hx₂_eq' hy₂_eq' (by linarith [hx₂z, hzy₂]) ha hb le_rfl le_rfl
  · exact hcombine h₂.1 h₁.2.1 (mul_nonneg ht₂.1 hd₂.le) (mul_nonneg (sub_nonneg.2 ht₁.2) hd₁.le)
      (by linarith) hx₂_eq' hy₁_eq (by linarith [hx₂z, hzy₁]) ha le_rfl le_rfl hb
  · exact hcombine h₁.1 h₂.2.1 (mul_nonneg ht₁.1 hd₁.le) (mul_nonneg (sub_nonneg.2 ht₂.2) hd₂.le)
      (by linarith) hx₁_eq hy₂_eq' (by linarith [hx₁z, hzy₂]) le_rfl hb ha le_rfl
  · exact hcombine h₁.1 h₁.2.1 (mul_nonneg ht₁.1 hd₁.le) (mul_nonneg (sub_nonneg.2 ht₁.2) hd₁.le)
      (by linarith) hx₁_eq hy₁_eq (by linarith [hx₁z, hzy₁]) le_rfl le_rfl ha hb

/-- Two transport rays on a convex domain `Ω` for a globally `1`-Lipschitz potential `u` that
share a point `z` where `u` is differentiable must coincide. -/
theorem IsTransportRayOn.eq_of_mem_inter_of_differentiableAt {u : E → ℝ} {Ω : Set E}
    (hu : LipschitzWith 1 u) (hΩ : Convex ℝ Ω) {x₁ y₁ x₂ y₂ z : E}
    (h₁ : IsTransportRayOn u Ω x₁ y₁) (h₂ : IsTransportRayOn u Ω x₂ y₂)
    (hz₁ : z ∈ segment ℝ x₁ y₁) (hz₂ : z ∈ segment ℝ x₂ y₂) (hdiff : DifferentiableAt ℝ u z) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  unitVec_eq_implies_ray_eq
    (lipschitzOnWith_iff_dist_le_mul.2 fun x _ y _ => hu.dist_le_mul x y) hΩ h₁ h₂ hz₁ hz₂
    (transportRay_unique_of_differentiableAt hu h₁.isTransportSegment h₂.isTransportSegment
      hz₁ hz₂ hdiff)

/-- Two transport rays on a convex domain `Ω` for a `1`-Lipschitz potential on `Ω` that share an
interior point `z ∈ openSegment ℝ x₁ y₁ ∩ openSegment ℝ x₂ y₂` must coincide (no ambient
differentiability or completeness assumption is required). -/
theorem IsTransportRayOn.eq_of_mem_openSegment_inter {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u : F → ℝ} {Ω : Set F} (hu : LipschitzOnWith 1 u Ω)
    (hΩ : Convex ℝ Ω) {x₁ y₁ x₂ y₂ z : F} (h₁ : IsTransportRayOn u Ω x₁ y₁)
    (h₂ : IsTransportRayOn u Ω x₂ y₂) (hz₁ : z ∈ openSegment ℝ x₁ y₁)
    (hz₂ : z ∈ openSegment ℝ x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hz₁' := hz₁
  have hz₂' := hz₂
  rw [openSegment_eq_image] at hz₁ hz₂
  rcases hz₁ with ⟨t₁, ht₁, hz₁_eq⟩
  rcases hz₂ with ⟨t₂, ht₂, hz₂_eq⟩
  let d₁ : ℝ := ‖x₁ - y₁‖
  let d₂ : ℝ := ‖x₂ - y₂‖
  have hd₁ : 0 < d₁ := norm_sub_pos_iff.2 h₁.2.2.1
  have hd₂ : 0 < d₂ := norm_sub_pos_iff.2 h₂.2.2.1
  let e₁ : F := d₁⁻¹ • (x₁ - y₁)
  let e₂ : F := d₂⁻¹ • (x₂ - y₂)
  have he₁ : ‖e₁‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 h₁.2.2.1)
  have he₂ : ‖e₂‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 h₂.2.2.1)
  let r₁ : ℝ := min t₁ (1 - t₁) * d₁
  let r₂ : ℝ := min t₂ (1 - t₂) * d₂
  let r : ℝ := min r₁ r₂
  have hr₁_pos : 0 < r₁ := mul_pos (lt_min ht₁.1 (sub_pos.2 ht₁.2)) hd₁
  have hr₂_pos : 0 < r₂ := mul_pos (lt_min ht₂.1 (sub_pos.2 ht₂.2)) hd₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hr_le₁ : r / d₁ ≤ min t₁ (1 - t₁) := by
    rw [div_le_iff₀ hd₁]
    exact min_le_left _ _
  have hr_le₂ : r / d₂ ≤ min t₂ (1 - t₂) := by
    rw [div_le_iff₀ hd₂]
    exact min_le_right _ _
  have h1p_mem : t₁ - r / d₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (hr_le₁.trans (min_le_left _ _)), by linarith [ht₁.2, div_pos hr_pos hd₁]⟩
  have h2m_mem : t₂ + r / d₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht₂.1, div_pos hr_pos hd₂],
      by linarith [hr_le₂.trans (min_le_right t₂ (1 - t₂))]⟩
  let p₁ : F := z + r • e₁
  let p₂ : F := z - r • e₂
  have hp₁_eq : p₁ = (1 - (t₁ - r / d₁)) • x₁ + (t₁ - r / d₁) • y₁ := by
    have hre : r • e₁ = (r / d₁) • (x₁ - y₁) := by
      dsimp [e₁, d₁]
      rw [smul_smul, div_eq_mul_inv, mul_comm]
    dsimp [p₁]
    rw [← hz₁_eq, hre]
    module
  have hp₂_eq : p₂ = (1 - (t₂ + r / d₂)) • x₂ + (t₂ + r / d₂) • y₂ := by
    have hre : r • e₂ = (r / d₂) • (x₂ - y₂) := by
      dsimp [e₂, d₂]
      rw [smul_smul, div_eq_mul_inv, mul_comm]
    dsimp [p₂]
    rw [← hz₂_eq, hre]
    module
  have hp₁_Ω : p₁ ∈ Ω := by
    rw [hp₁_eq]
    exact hΩ h₁.1 h₁.2.1 (sub_nonneg.2 h1p_mem.2) h1p_mem.1 (sub_add_cancel 1 _)
  have hp₂_Ω : p₂ ∈ Ω := by
    rw [hp₂_eq]
    exact hΩ h₂.1 h₂.2.1 (sub_nonneg.2 h2m_mem.2) h2m_mem.1 (sub_add_cancel 1 _)
  have hu₁ : u p₁ = u z + r := by
    rw [hp₁_eq, lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ h₁.1 h₁.2.1 h₁.2.2.2.1
      h1p_mem, ← hz₁_eq, lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ h₁.1 h₁.2.1
      h₁.2.2.2.1 (Ioo_subset_Icc_self ht₁)]
    have hlin : (1 - (t₁ - r / d₁)) * u x₁ + (t₁ - r / d₁) * u y₁ =
        ((1 - t₁) * u x₁ + t₁ * u y₁) + (r / d₁) * (u x₁ - u y₁) := by ring
    have hd_drop : u x₁ - u y₁ = d₁ := h₁.2.2.2.1.trans (dist_eq_norm x₁ y₁)
    rw [hlin, hd_drop, div_mul_cancel₀ _ hd₁.ne']
  have hu₂ : u p₂ = u z - r := by
    rw [hp₂_eq, lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ h₂.1 h₂.2.1 h₂.2.2.2.1
      h2m_mem, ← hz₂_eq, lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ h₂.1 h₂.2.1
      h₂.2.2.2.1 (Ioo_subset_Icc_self ht₂)]
    have hlin : (1 - (t₂ + r / d₂)) * u x₂ + (t₂ + r / d₂) * u y₂ =
        ((1 - t₂) * u x₂ + t₂ * u y₂) - (r / d₂) * (u x₂ - u y₂) := by ring
    have hd_drop : u x₂ - u y₂ = d₂ := h₂.2.2.2.1.trans (dist_eq_norm x₂ y₂)
    rw [hlin, hd_drop, div_mul_cancel₀ _ hd₂.ne']
  have hlip : u p₁ - u p₂ ≤ dist p₁ p₂ := by
    have hd := hu.dist_le_mul p₁ hp₁_Ω p₂ hp₂_Ω
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    exact (le_abs_self _).trans hd
  have hdist_p : dist p₁ p₂ = r * ‖e₁ + e₂‖ := by
    rw [dist_eq_norm, show p₁ - p₂ = r • (e₁ + e₂) by dsimp [p₁, p₂]; module, norm_smul,
      Real.norm_of_nonneg hr_pos.le]
  have hsum_ge : 2 ≤ ‖e₁ + e₂‖ := by
    rw [hu₁, hu₂, hdist_p] at hlip
    nlinarith
  have hpar : ‖e₁ + e₂‖ ^ 2 + ‖e₁ - e₂‖ ^ 2 = 2 * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2) :=
    parallelogram_law_with_norm ℝ e₁ e₂
  rw [he₁, he₂] at hpar
  have he_eq : e₁ = e₂ := by
    have hnorm0 : ‖e₁ - e₂‖ = 0 := by
      nlinarith [sq_nonneg ‖e₁ - e₂‖, norm_nonneg (e₁ - e₂)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  exact unitVec_eq_implies_ray_eq hu hΩ h₁ h₂ (openSegment_subset_segment ℝ x₁ y₁ hz₁')
    (openSegment_subset_segment ℝ x₂ y₂ hz₂') he_eq

end EndpointGradientAndUniqueness

/-! ### 5. Caffarelli–Feldman–McCann level-set gradient Lipschitz bound -/

section LevelSetLipschitzGradient

/-- Domain-restricted Caffarelli–Feldman–McCann level-set gradient bound: if `u` is `1`-Lipschitz
on a set `Ω` containing `z ± σ • a` and `w' ± σ • b`, `u z = u w'`, `‖a‖ = ‖b‖ = 1`, `0 < σ`, and
`u` increases by `σ` along `±σ • a` from `z` and along `±σ • b` from `w'`, then
`‖a - b‖ ≤ ‖w' - z‖ / σ`. -/
theorem norm_sub_le_div_of_levelSet_sub_eq_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E → ℝ} {Ω : Set E} (hu : LipschitzOnWith 1 u Ω)
    {z w' a b : E} {σ : ℝ} (hσ : 0 < σ)
    (hzp_mem : z + σ • a ∈ Ω) (hzm_mem : z - σ • a ∈ Ω)
    (hwp_mem : w' + σ • b ∈ Ω) (hwm_mem : w' - σ • b ∈ Ω)
    (hlevel : u z = u w') (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hzp : u (z + σ • a) - u z = σ) (hzm : u (z - σ • a) - u z = -σ)
    (hwp : u (w' + σ • b) - u w' = σ) (hwm : u (w' - σ • b) - u w' = -σ) :
    ‖a - b‖ ≤ ‖w' - z‖ / σ := by
  have h1 : 2 * σ ≤ ‖(z - w') + σ • (a + b)‖ := by
    have hd := hu.dist_le_mul (z + σ • a) hzp_mem (w' - σ • b) hwm_mem
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
      show (z + σ • a) - (w' - σ • b) = (z - w') + σ • (a + b) by module] at hd
    have hval : u (z + σ • a) - u (w' - σ • b) = 2 * σ := by linarith
    rw [hval] at hd
    exact (le_abs_self _).trans hd
  have h2 : 2 * σ ≤ ‖(z - w') - σ • (a + b)‖ := by
    have hd := hu.dist_le_mul (w' + σ • b) hwp_mem (z - σ • a) hzm_mem
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
      show (w' + σ • b) - (z - σ • a) = -((z - w') - σ • (a + b)) by module, norm_neg] at hd
    have hval : u (w' + σ • b) - u (z - σ • a) = 2 * σ := by linarith
    rw [hval] at hd
    exact (le_abs_self _).trans hd
  have hsq1 : (2 * σ) ^ 2 ≤
      ‖z - w'‖ ^ 2 + 2 * σ * ⟪z - w', a + b⟫_ℝ + σ ^ 2 * ‖a + b‖ ^ 2 := by
    have hs := pow_le_pow_left₀ (by positivity) h1 2
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hσ.le] at hs
    nlinarith
  have hsq2 : (2 * σ) ^ 2 ≤
      ‖z - w'‖ ^ 2 - 2 * σ * ⟪z - w', a + b⟫_ℝ + σ ^ 2 * ‖a + b‖ ^ 2 := by
    have hs := pow_le_pow_left₀ (by positivity) h2 2
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hσ.le] at hs
    nlinarith
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
    parallelogram_law_with_norm ℝ a b
  rw [ha, hb] at hpar
  have hsq : (σ * ‖a - b‖) ^ 2 ≤ ‖w' - z‖ ^ 2 := by
    rw [norm_sub_rev w' z]
    nlinarith
  have hmul : σ * ‖a - b‖ ≤ ‖w' - z‖ :=
    (sq_le_sq₀ (mul_nonneg hσ.le (norm_nonneg _)) (norm_nonneg _)).1 hsq
  exact (le_div_iff₀' hσ).2 hmul

/-- Global Caffarelli–Feldman–McCann level-set gradient estimate for a `1`-Lipschitz potential
`u : E → ℝ`. -/
theorem norm_sub_le_div_of_levelSet_sub_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E → ℝ} (hu : LipschitzWith 1 u)
    {z w' a b : E} {σ : ℝ} (hσ : 0 < σ) (hlevel : u z = u w') (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hzp : u (z + σ • a) - u z = σ) (hzm : u (z - σ • a) - u z = -σ)
    (hwp : u (w' + σ • b) - u w' = σ) (hwm : u (w' - σ • b) - u w' = -σ) :
    ‖a - b‖ ≤ ‖w' - z‖ / σ :=
  norm_sub_le_div_of_levelSet_sub_eq_of_lipschitzOnWith (lipschitzOnWith_univ.2 hu) hσ
    (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) hlevel ha hb hzp hzm hwp hwm

private lemma unit_gradient_and_affine_extension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : LipschitzWith 1 u)
    {z : E} {r : ℝ} (hr : 0 < r)
    (hzp : u (z + r • ∇ u z) - u z = r) (hzm : u (z - r • ∇ u z) - u z = -r) :
    ‖∇ u z‖ = 1 ∧ ∀ τ ∈ Icc (-r) r, u (z + τ • ∇ u z) = u z + τ := by
  have hle : ‖∇ u z‖ ≤ 1 := by
    simpa using norm_gradient_apply_le_of_lipschitzWith hu z
  have hge : 1 ≤ ‖∇ u z‖ := by
    have hd := hu.dist_le_mul (z + r • ∇ u z) z
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le] at hd
    have hr_le := (le_abs_self _).trans hd
    rw [hzp] at hr_le
    exact le_of_mul_le_mul_left (by simpa using hr_le) hr
  have hnorm : ‖∇ u z‖ = 1 := le_antisymm hle hge
  refine ⟨hnorm, fun τ hτ => ?_⟩
  let x₀ : E := z + r • ∇ u z
  let y₀ : E := z - r • ∇ u z
  have hxy : u x₀ - u y₀ = dist x₀ y₀ := by
    rw [dist_eq_norm, show x₀ - y₀ = (2 * r) • ∇ u z by dsimp [x₀, y₀]; module, norm_smul,
      hnorm, mul_one, Real.norm_of_nonneg (by positivity)]
    dsimp [x₀, y₀]
    linarith
  let θ : ℝ := (r - τ) / (2 * r)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hτ.2]) (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    linarith [hτ.1]
  have hpt : z + τ • ∇ u z = (1 - θ) • x₀ + θ • y₀ := by
    have hcomb : (1 - θ) • (z + r • ∇ u z) + θ • (z - r • ∇ u z) =
        ((1 - θ) + θ) • z + ((1 - θ) * r - θ * r) • ∇ u z := by module
    have hcoeff : (1 - θ) * r - θ * r = τ := by
      dsimp [θ]
      field_simp
      ring
    dsimp [x₀, y₀]
    rw [hcomb, sub_add_cancel, one_smul, hcoeff]
  rw [hpt, lineMap_eq_of_lipschitzWith_one_sub_eq_dist hu hxy hθ]
  have hu_calc : (1 - θ) * u x₀ + θ * u y₀ = u z + τ := by
    dsimp [θ, x₀, y₀]
    have hxp : u (z + r • ∇ u z) = u z + r := by linarith
    have hxm : u (z - r • ∇ u z) = u z - r := by linarith
    rw [hxp, hxm]
    field_simp
    ring
  exact hu_calc

/-- Gradient Lipschitz estimate on a Hilbert space (in particular `EuclideanSpace ℝ (Fin d)`): if a
`1`-Lipschitz potential `u` extends linearly by `±r` along `∇ u z` and `∇ u w'`, then
`‖∇ u z - ∇ u w'‖ ≤ (4 / r) * ‖z - w'‖`. -/
theorem norm_gradient_sub_gradient_le_of_sub_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : LipschitzWith 1 u)
    {z w' : E} {r : ℝ} (hr : 0 < r)
    (hzp : u (z + r • ∇ u z) - u z = r) (hzm : u (z - r • ∇ u z) - u z = -r)
    (hwp : u (w' + r • ∇ u w') - u w' = r) (hwm : u (w' - r • ∇ u w') - u w' = -r) :
    ‖∇ u z - ∇ u w'‖ ≤ (4 / r) * ‖z - w'‖ := by
  obtain ⟨ha_norm, hza⟩ := unit_gradient_and_affine_extension hu hr hzp hzm
  obtain ⟨hb_norm, hwb⟩ := unit_gradient_and_affine_extension hu hr hwp hwm
  rcases le_or_gt (r / 2) ‖z - w'‖ with hfar | hnear
  · calc ‖∇ u z - ∇ u w'‖ ≤ ‖∇ u z‖ + ‖∇ u w'‖ := norm_sub_le _ _
      _ = 2 := by rw [ha_norm, hb_norm]; norm_num
      _ = (4 / r) * (r / 2) := by field_simp; norm_num
      _ ≤ (4 / r) * ‖z - w'‖ := mul_le_mul_of_nonneg_left hfar (by positivity)
  · let t₀ : ℝ := u z - u w'
    have ht₀_abs : |t₀| ≤ ‖z - w'‖ := by
      simpa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using hu.dist_le_mul z w'
    let σ : ℝ := r - ‖z - w'‖
    have hσ_gt : r / 2 < σ := by dsimp [σ]; linarith
    have hσ_pos : 0 < σ := lt_trans (half_pos hr) hσ_gt
    have ht₀_mem : t₀ ∈ Icc (-r) r :=
      ⟨by linarith [(neg_le_abs t₀).trans ht₀_abs, hnear],
        by linarith [(le_abs_self t₀).trans ht₀_abs, hnear]⟩
    have ht₀p_mem : t₀ + σ ∈ Icc (-r) r := by
      have h1 : -r ≤ t₀ + σ := by
        linarith [(neg_le_abs t₀).trans ht₀_abs, hσ_pos]
      have h2 : t₀ + σ ≤ r := by
        dsimp [σ]
        linarith [(le_abs_self t₀).trans ht₀_abs]
      exact ⟨h1, h2⟩
    have ht₀m_mem : t₀ - σ ∈ Icc (-r) r := by
      have h1 : -r ≤ t₀ - σ := by
        dsimp [σ]
        linarith [(neg_le_abs t₀).trans ht₀_abs]
      have h2 : t₀ - σ ≤ r := by
        linarith [(le_abs_self t₀).trans ht₀_abs, hσ_pos, hnear]
      exact ⟨h1, h2⟩
    have hσ_mem : σ ∈ Icc (-r) r := ⟨by linarith, by dsimp [σ]; linarith [norm_nonneg (z - w')]⟩
    have hnegσ_mem : -σ ∈ Icc (-r) r := ⟨by dsimp [σ]; linarith [norm_nonneg (z - w')], by linarith⟩
    let w'' : E := w' + t₀ • ∇ u w'
    have hlevel : u z = u w'' := by
      dsimp [w'']
      rw [hwb t₀ ht₀_mem]
      dsimp [t₀]
      ring
    have hz_plus_σ : u (z + σ • ∇ u z) - u z = σ := by
      rw [hza σ hσ_mem]
      ring
    have hz_minus_σ : u (z - σ • ∇ u z) - u z = -σ := by
      rw [show z - σ • ∇ u z = z + (-σ) • ∇ u z by module, hza (-σ) hnegσ_mem]
      ring
    have hw_plus_σ : u (w'' + σ • ∇ u w') - u w'' = σ := by
      have hpt : w'' + σ • ∇ u w' = w' + (t₀ + σ) • ∇ u w' := by dsimp [w'']; module
      rw [hpt, hwb (t₀ + σ) ht₀p_mem, ← hlevel]
      dsimp [t₀]
      ring
    have hw_minus_σ : u (w'' - σ • ∇ u w') - u w'' = -σ := by
      have hpt : w'' - σ • ∇ u w' = w' + (t₀ - σ) • ∇ u w' := by dsimp [w'']; module
      rw [hpt, hwb (t₀ - σ) ht₀m_mem, ← hlevel]
      dsimp [t₀]
      ring
    have hlem := norm_sub_le_div_of_levelSet_sub_eq hu hσ_pos hlevel ha_norm hb_norm
      hz_plus_σ hz_minus_σ hw_plus_σ hw_minus_σ
    have hw''_dist : ‖w'' - z‖ ≤ 2 * ‖z - w'‖ := by
      have hw''_sub : w'' - z = (w' - z) + t₀ • ∇ u w' := by dsimp [w'']; module
      calc ‖w'' - z‖ = ‖(w' - z) + t₀ • ∇ u w'‖ := by rw [hw''_sub]
        _ ≤ ‖w' - z‖ + ‖t₀ • ∇ u w'‖ := norm_add_le _ _
        _ = ‖z - w'‖ + |t₀| := by
            rw [norm_sub_rev w' z, norm_smul, Real.norm_eq_abs, hb_norm, mul_one]
        _ ≤ 2 * ‖z - w'‖ := by linarith
    calc ‖∇ u z - ∇ u w'‖ ≤ ‖w'' - z‖ / σ := hlem
      _ ≤ (2 * ‖z - w'‖) / σ := div_le_div_of_nonneg_right hw''_dist hσ_pos.le
      _ ≤ (2 * ‖z - w'‖) / (r / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos hr) hσ_gt.le
      _ = (4 / r) * ‖z - w'‖ := by field_simp; ring

private lemma seg_extension_from_margin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : E → ℝ} (hu : LipschitzWith 1 u) {x y z : E} {t r : ℝ}
    (hr : 0 < r) (hseg : IsTransportSegment u x y) (hz : z = (1 - t) • x + t • y)
    (ht0 : r ≤ t * ‖x - y‖) (ht1 : r ≤ (1 - t) * ‖x - y‖) :
    u (z + r • ∇ u z) - u z = r ∧ u (z - r • ∇ u z) - u z = -r := by
  let d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_sub_pos_iff.2 hseg.1
  have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact (mul_pos_iff_of_pos_right hd_pos).1 (hr.trans_le ht0)
    · have : 0 < 1 - t := (mul_pos_iff_of_pos_right hd_pos).1 (hr.trans_le ht1)
      linarith
  have hz_mem : z ∈ openSegment ℝ x y := by
    rw [openSegment_eq_image]
    exact ⟨t, ht_Ioo, hz.symm⟩
  have hgrad : ∇ u z = d⁻¹ • (x - y) :=
    gradient_eq_unitVec_of_mem_openSegment hu hseg.1 hseg.2 hz_mem
  have htp : t - r / d ∈ Icc (0 : ℝ) 1 := by
    have hr_le : r / d ≤ t := (div_le_iff₀ hd_pos).2 ht0
    exact ⟨sub_nonneg.2 hr_le, by linarith [ht_Ioo.2, div_pos hr hd_pos]⟩
  have htm : t + r / d ∈ Icc (0 : ℝ) 1 := by
    have hr_le : r / d ≤ 1 - t := (div_le_iff₀ hd_pos).2 ht1
    exact ⟨by linarith [ht_Ioo.1, div_pos hr hd_pos], by linarith⟩
  have hp_eq : z + r • ∇ u z = (1 - (t - r / d)) • x + (t - r / d) • y := by
    rw [hgrad, hz]
    dsimp [d]
    rw [smul_smul, div_eq_mul_inv, mul_comm r]
    module
  have hm_eq : z - r • ∇ u z = (1 - (t + r / d)) • x + (t + r / d) • y := by
    rw [hgrad, hz]
    dsimp [d]
    rw [smul_smul, div_eq_mul_inv, mul_comm r]
    module
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_Ioo
  have hd_drop : u x - u y = d := hseg.2.trans (dist_eq_norm x y)
  refine ⟨?_, ?_⟩
  · rw [hp_eq, lineMap_eq_of_lipschitzWith_one_sub_eq_dist hu hseg.2 htp, hz,
      lineMap_eq_of_lipschitzWith_one_sub_eq_dist hu hseg.2 ht_Icc]
    have hlin : (1 - (t - r / d)) * u x + (t - r / d) * u y - ((1 - t) * u x + t * u y) =
        (r / d) * (u x - u y) := by ring
    rw [hlin, hd_drop, div_mul_cancel₀ _ hd_pos.ne']
  · rw [hm_eq, lineMap_eq_of_lipschitzWith_one_sub_eq_dist hu hseg.2 htm, hz,
      lineMap_eq_of_lipschitzWith_one_sub_eq_dist hu hseg.2 ht_Icc]
    have hlin : (1 - (t + r / d)) * u x + (t + r / d) * u y - ((1 - t) * u x + t * u y) =
        -(r / d) * (u x - u y) := by ring
    rw [hlin, hd_drop, neg_mul, div_mul_cancel₀ _ hd_pos.ne']

/-- Gradient Lipschitz estimate along transport segments: if `z` and `w'` lie inside saturated
segments `[x₁, y₁]` and `[x₂, y₂]` at distance at least `r > 0` from every endpoint, then
`‖∇ u z - ∇ u w'‖ ≤ (4 / r) * ‖z - w'‖`. -/
theorem norm_gradient_sub_gradient_le_of_mem_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : LipschitzWith 1 u)
    {x₁ y₁ x₂ y₂ z w' : E} {t₁ t₂ r : ℝ} (hr : 0 < r)
    (h₁ : IsTransportSegment u x₁ y₁) (h₂ : IsTransportSegment u x₂ y₂)
    (hz : z = (1 - t₁) • x₁ + t₁ • y₁) (hw : w' = (1 - t₂) • x₂ + t₂ • y₂)
    (ht₁0 : r ≤ t₁ * ‖x₁ - y₁‖) (ht₁1 : r ≤ (1 - t₁) * ‖x₁ - y₁‖)
    (ht₂0 : r ≤ t₂ * ‖x₂ - y₂‖) (ht₂1 : r ≤ (1 - t₂) * ‖x₂ - y₂‖) :
    ‖∇ u z - ∇ u w'‖ ≤ (4 / r) * ‖z - w'‖ := by
  obtain ⟨hzp, hzm⟩ := seg_extension_from_margin hu hr h₁ hz ht₁0 ht₁1
  obtain ⟨hwp, hwm⟩ := seg_extension_from_margin hu hr h₂ hw ht₂0 ht₂1
  exact norm_gradient_sub_gradient_le_of_sub_eq hu hr hzp hzm hwp hwm

end LevelSetLipschitzGradient

/-! ### 6. Positive and negative witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: for `u x = -x` on `[0, 1]`, the ordered pair `(0, 1)` is a maximal
transport ray. -/
theorem isTransportRayOn_neg_id_unitInterval :
    IsTransportRayOn (fun x : ℝ ↦ -x) (Icc (0 : ℝ) 1) 0 1 := by
  refine ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, zero_ne_one, ?_, ?_⟩
  · simp [Real.dist_eq]
  · intro z hz w hw _ _ hsub
    refine subset_antisymm ?_ hsub
    rw [segment_eq_Icc zero_le_one]
    exact (convex_Icc (0 : ℝ) 1).segment_subset hz hw

/-- Positive witness on `ℝ`: for `u = id` on `[0, 1]`, the ordered pair `(1, 0)` is a maximal
transport ray. -/
theorem isTransportRayOn_id_unitInterval :
    IsTransportRayOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) 1 0 := by
  refine ⟨right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one, one_ne_zero, ?_, ?_⟩
  · simp
  · intro z hz w hw _ _ hsub
    refine subset_antisymm ?_ hsub
    rw [segment_symm ℝ 1 0, segment_eq_Icc zero_le_one]
    exact (convex_Icc (0 : ℝ) 1).segment_subset hz hw

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the first-coordinate potential `p ↦ p 0` is
`1`-Lipschitz and admits `(WithLp.toLp 2 ![1, 0], 0)` as a maximal transport ray on the strip
`{p | p 0 ∈ Icc 0 1}`. -/
theorem isTransportRayOn_euclideanTwo_firstCoord :
    LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ∧
      IsTransportRayOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 1}
        (WithLp.toLp 2 ![1, 0]) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hlip : LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := by
    refine LipschitzWith.mk_one fun p q => ?_
    simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (p - q) (0 : Fin 2)
  refine ⟨hlip, ?_⟩
  have he₀_0 : e₀ 0 = 1 := rfl
  have he₀_1 : e₀ 1 = 0 := rfl
  have hne : e₀ ≠ 0 := by
    intro h
    have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [he₀_0] at h0
  have hdist_e₀ : dist e₀ 0 = 1 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, he₀_0, he₀_1]
  refine ⟨by simp, by simp, hne, ?_, ?_⟩
  · change e₀ 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0 = dist e₀ 0
    rw [he₀_0, PiLp.zero_apply, sub_zero, hdist_e₀]
  intro z hz w hw hzw_ne hzw_eq hsub
  have he₀_mem : e₀ ∈ segment ℝ z w := hsub (left_mem_segment ℝ e₀ 0)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ segment ℝ z w := hsub (right_mem_segment ℝ e₀ 0)
  rw [segment_eq_image] at he₀_mem h0_mem
  rcases he₀_mem with ⟨a, ha, ha_eq⟩
  rcases h0_mem with ⟨b, hb, hb_eq⟩
  have h0_coord : (0 : ℝ) ∈ segment ℝ (z 0) (w 0) := by
    refine ⟨1 - b, b, sub_nonneg.2 hb.2, hb.1, sub_add_cancel 1 b, ?_⟩
    simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hb_eq
  have h1_coord : (1 : ℝ) ∈ segment ℝ (z 0) (w 0) := by
    refine ⟨1 - a, a, sub_nonneg.2 ha.2, ha.1, sub_add_cancel 1 a, ?_⟩
    simpa [he₀_0] using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) ha_eq
  have hseg0 : segment ℝ (z 0) (w 0) = segment ℝ (0 : ℝ) 1 := by
    refine subset_antisymm ?_ ((convex_segment _ _).segment_subset h0_coord h1_coord)
    rw [segment_eq_Icc zero_le_one]
    exact (convex_Icc (0 : ℝ) 1).segment_subset hz hw
  have hzw0 : z 0 = 1 ∧ w 0 = 0 := by
    rcases eq_or_eq_swap_of_segment_eq hseg0.symm with ⟨hz0, hw0⟩ | ⟨hz0, hw0⟩
    · exfalso
      have hpos : 0 < dist z w := dist_pos.2 hzw_ne
      linarith [hzw_eq]
    · exact ⟨hz0, hw0⟩
  have hsq1 : (z 1 - w 1) ^ 2 = 0 := by
    have hdist_sq : dist z w ^ 2 = 1 := by
      dsimp at hzw_eq
      rw [← hzw_eq, hzw0.1, hzw0.2]
      norm_num
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hdist_sq
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hzw0.1, hzw0.2, sub_zero, one_pow]
      at hdist_sq
    linarith
  have hz1_eq_w1 : z 1 = w 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq1)
  have hb_eq_one : b = 1 := by
    have h0' := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hb_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hzw0.1, hzw0.2, mul_one, mul_zero,
      add_zero, PiLp.zero_apply] at h0'
    linarith
  have hw_eq_0 : w = 0 := by
    subst hb_eq_one
    simpa using hb_eq
  have hz_eq_e₀ : z = e₀ := by
    ext i
    fin_cases i
    · exact hzw0.1.trans he₀_0.symm
    · have hw1 : w 1 = 0 := by simp [hw_eq_0]
      exact (hz1_eq_w1.trans hw1).trans he₀_1.symm
  rw [hz_eq_e₀, hw_eq_0]

/-- Negative sharpness witness on `ℝ`: `abs : ℝ → ℝ` is `1`-Lipschitz and admits two saturated
transport segments `[1, 0]` and `[-1, 0]` meeting at the common endpoint `0`, where `abs` is not
differentiable and the segment unit directions are opposite (`1 ≠ -1`). -/
theorem abs_endpoint_nondifferentiable_branching_witness :
    LipschitzWith 1 (abs : ℝ → ℝ) ∧
      IsTransportSegment (abs : ℝ → ℝ) 1 0 ∧
      IsTransportSegment (abs : ℝ → ℝ) (-1) 0 ∧
      (0 : ℝ) ∈ segment ℝ 1 0 ∧
      (0 : ℝ) ∈ segment ℝ (-1) 0 ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧
      (‖(1 : ℝ) - 0‖⁻¹ • ((1 : ℝ) - 0) ≠ ‖(-1 : ℝ) - 0‖⁻¹ • ((-1 : ℝ) - 0)) := by
  refine ⟨LipschitzWith.mk_one fun x y => by simpa [Real.dist_eq] using abs_abs_sub_abs_le x y,
    ⟨one_ne_zero, by simp⟩,
    ⟨by norm_num, by simp⟩,
    right_mem_segment ℝ 1 0, right_mem_segment ℝ (-1) 0, not_differentiableAt_abs_zero, ?_⟩
  norm_num

/-- Negative non-saturation witness on `ℝ`: `x ↦ (1 / 2) * x` is globally `1`-Lipschitz and
everywhere differentiable with gradient norm `< 1`, and therefore admits no transport segments. -/
theorem half_mul_lipschitzWith_one_no_transportSegment :
    LipschitzWith 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ∧
      (∀ x : ℝ, HasGradientAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) (1 / 2 : ℝ) x) ∧
      (∀ x : ℝ, ‖∇ (fun y : ℝ ↦ (1 / 2 : ℝ) * y) x‖ < 1) ∧
      (∀ x y : ℝ, ¬ IsTransportSegment (fun z : ℝ ↦ (1 / 2 : ℝ) * z) x y) := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * x) := by
    refine LipschitzWith.mk_one fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_nonneg (x - y)]
  have hgrad : ∀ x : ℝ, HasGradientAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) (1 / 2 : ℝ) x := by
    intro x
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : ℝ => (1 / 2 : ℝ) * (x + h) - (1 / 2 : ℝ) * x - ⟪(1 / 2 : ℝ), h⟫_ℝ) =
        0 := by
      ext h
      simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial]
      ring
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  refine ⟨hlip, hgrad, fun x => ?_, fun x y hseg => ?_⟩
  · rw [(hgrad x).gradient, Real.norm_of_nonneg (by norm_num)]
    norm_num
  · have hpos : 0 < dist x y := dist_pos.2 hseg.1
    have hdrop := hseg.2
    rw [Real.dist_eq] at hpos hdrop
    have hle : (1 / 2 : ℝ) * x - (1 / 2 : ℝ) * y ≤ (1 / 2 : ℝ) * |x - y| := by
      linarith [le_abs_self (x - y)]
    linarith

end Witnesses

end MeasureTheory
