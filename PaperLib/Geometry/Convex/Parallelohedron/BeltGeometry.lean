/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Parallelohedron.Belts
public import PaperLib.Geometry.Convex.Parallelohedron.FacetSymmetry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Circle Angle Measure and Belt Subfacet Geometry

Supporting geometric and measure-theoretic infrastructure for McMullen's belt cardinality bound
(`BeltBound.lean`):

1. **Two-dimensional circle angle measure (`circleAngleMeasure`)**: pushforward of Lebesgue measure
   on `[0, 2π)` to the unit circle in a two-dimensional real inner product space `W`, with rotation
   invariance, measure `0` on lines, measure `π` on half-planes, and the polar-wedge identity
   relating a 2D normal cone `cone{u₁, u₂}` to its dual inward sector
   `{ω | ⟪ω, u₁⟫ < 0 ∧ ⟪ω, u₂⟫ < 0}`.
2. **Subfacet inward-step lemma (`exists_pos_inward_mem_interior_subfacet`)**: at any point in the
   relative interior of a subfacet `G = F₁ ∩ F₂`, sufficiently short inward steps land in
   `interior P`.
3. **Belt subfacet structure (`subfacet_proj_data`, `beltSubfacet_vertex_structure`,
   `slice_intrinsicInterior_properties`)**: bijection between `ℬ = {G' | BeltSubfacet P G G'}` and
   the `2m` vertices of `Q = subfacetProj G '' P`, normal-cone representation at each vertex, and
   uniform positive `(d - 2)`-dimensional Haar volume of belt subfacet slices in `vectorSpan ℝ G`.

## Main declarations

- `PaperLib.Geometry.Convex.Parallelohedron.circleAngleMeasure`
- `PaperLib.Geometry.Convex.Parallelohedron.circleAngleMeasure_dual_cone`
- `PaperLib.Geometry.Convex.Parallelohedron.exists_pos_inward_mem_interior_subfacet`
- `PaperLib.Geometry.Convex.Parallelohedron.subfacet_proj_data`
- `PaperLib.Geometry.Convex.Parallelohedron.beltSubfacet_vertex_structure`
- `PaperLib.Geometry.Convex.Parallelohedron.slice_intrinsicInterior_properties`

## References

- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121, Theorem 3.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

/-! ### 1. Circle Angle Measure in Two Dimensions -/

section CircleAngleMeasure

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Unit-circle parametrization of a two-dimensional real inner product space `W` using its
canonical orthonormal basis. -/
@[expose] noncomputable def circleParam (hW : Module.finrank ℝ W = 2) (α : ℝ) : W :=
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  Real.cos α • b 0 + Real.sin α • b 1

theorem circleParam_def (hW : Module.finrank ℝ W = 2) (α : ℝ) :
    circleParam hW α =
      let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
      Real.cos α • b 0 + Real.sin α • b 1 := rfl

private lemma continuous_circleParam (hW : Module.finrank ℝ W = 2) :
    Continuous (circleParam hW) := by
  unfold circleParam
  fun_prop

private lemma inner_circleParam (hW : Module.finrank ℝ W = 2) (α β : ℝ) :
    ⟪circleParam hW α, circleParam hW β⟫ = Real.cos (α - β) := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  have hb00 : ⟪b 0, b 0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  have hb11 : ⟪b 1, b 1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
  have hb01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
  have hb10 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.2 (by decide)
  change ⟪Real.cos α • b 0 + Real.sin α • b 1, Real.cos β • b 0 + Real.sin β • b 1⟫ =
    Real.cos (α - β)
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, hb00, hb11, hb01, hb10, Real.cos_sub]
  ring

private lemma norm_circleParam (hW : Module.finrank ℝ W = 2) (α : ℝ) :
    ‖circleParam hW α‖ = 1 := by
  have hsq : ‖circleParam hW α‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_circleParam, sub_self, Real.cos_zero]
  nlinarith [norm_nonneg (circleParam hW α)]

private lemma circleParam_add_two_pi (hW : Module.finrank ℝ W = 2) (α : ℝ) :
    circleParam hW (α + 2 * Real.pi) = circleParam hW α := by
  simp only [circleParam, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma circleParam_eq_of_unit (hW : Module.finrank ℝ W = 2) {u : W} (hu : ‖u‖ = 1) :
    ∃ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi), circleParam hW α = u := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  have hrepr : u = ⟪u, b 0⟫ • b 0 + ⟪u, b 1⟫ • b 1 := by
    simpa [Fin.sum_univ_two, real_inner_comm] using (b.sum_repr' u).symm
  let x : ℝ := ⟪u, b 0⟫
  let y : ℝ := ⟪u, b 1⟫
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = x ^ 2 + y ^ 2 := by
      have hb00 : ⟪b 0, b 0⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
      have hb11 : ⟪b 1, b 1⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
      have hb01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
      have hb10 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.2 (by decide)
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hrepr]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hb00, hb11, hb01, hb10]
      change x * (x * 1) + x * (y * 0) + (y * (x * 0) + y * (y * 1)) = x ^ 2 + y ^ 2
      ring
    rw [hu, one_pow] at hsq
    exact hsq.symm
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  let β : ℝ := Real.arccos x
  have hβ0 : 0 ≤ β := Real.arccos_nonneg x
  have hβπ : β ≤ Real.pi := Real.arccos_le_pi x
  have hcosβ : Real.cos β = x := Real.cos_arccos hx1 hx2
  have hsinβ : Real.sin β = |y| := by
    rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · refine ⟨β, ⟨hβ0, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [hrepr]
    change Real.cos β • b 0 + Real.sin β • b 1 = x • b 0 + y • b 1
    rw [hcosβ, hsinβ, abs_of_nonneg hy]
  · push Not at hy
    have hβ_pos : 0 < β := by
      refine lt_of_le_of_ne hβ0 fun h0 ↦ ?_
      have hx_eq : x = 1 := by rw [← hcosβ, ← h0, Real.cos_zero]
      nlinarith
    refine ⟨2 * Real.pi - β, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hrepr]
    change Real.cos (2 * Real.pi - β) • b 0 + Real.sin (2 * Real.pi - β) • b 1 = x • b 0 + y • b 1
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, hcosβ, hsinβ, abs_of_neg hy, neg_neg]

private lemma circleParam_shift_basis (hW : Module.finrank ℝ W = 2) (α₀ : ℝ) :
    let e₀ := circleParam hW α₀
    let e₁ := circleParam hW (α₀ + Real.pi / 2)
    (∀ w : W, w = ⟪w, e₀⟫ • e₀ + ⟪w, e₁⟫ • e₁) ∧
      (∀ t : ℝ, ⟪circleParam hW (α₀ + t), e₀⟫ = Real.cos t ∧
        ⟪circleParam hW (α₀ + t), e₁⟫ = Real.sin t) := by
  intro e₀ e₁
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  have he₀_def : e₀ = Real.cos α₀ • b 0 + Real.sin α₀ • b 1 := rfl
  have he₁_def : e₁ = (-Real.sin α₀) • b 0 + Real.cos α₀ • b 1 := by
    change Real.cos (α₀ + Real.pi / 2) • b 0 + Real.sin (α₀ + Real.pi / 2) • b 1 = _
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  refine ⟨fun w ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · have hrepr : w = ⟪w, b 0⟫ • b 0 + ⟪w, b 1⟫ • b 1 := by
      simpa [Fin.sum_univ_two, real_inner_comm] using (b.sum_repr' w).symm
    have h0 : ⟪w, e₀⟫ = Real.cos α₀ * ⟪w, b 0⟫ + Real.sin α₀ * ⟪w, b 1⟫ := by
      rw [he₀_def, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : ⟪w, e₁⟫ = (-Real.sin α₀) * ⟪w, b 0⟫ + Real.cos α₀ * ⟪w, b 1⟫ := by
      rw [he₁_def, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have htrig : Real.cos α₀ ^ 2 + Real.sin α₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq α₀
    have hc0 : ⟪w, e₀⟫ * Real.cos α₀ + ⟪w, e₁⟫ * (-Real.sin α₀) = ⟪w, b 0⟫ := by
      calc ⟪w, e₀⟫ * Real.cos α₀ + ⟪w, e₁⟫ * (-Real.sin α₀)
          = (Real.cos α₀ ^ 2 + Real.sin α₀ ^ 2) * ⟪w, b 0⟫ := by rw [h0, h1]; ring
        _ = ⟪w, b 0⟫ := by rw [htrig, one_mul]
    have hc1 : ⟪w, e₀⟫ * Real.sin α₀ + ⟪w, e₁⟫ * Real.cos α₀ = ⟪w, b 1⟫ := by
      calc ⟪w, e₀⟫ * Real.sin α₀ + ⟪w, e₁⟫ * Real.cos α₀
          = (Real.cos α₀ ^ 2 + Real.sin α₀ ^ 2) * ⟪w, b 1⟫ := by rw [h0, h1]; ring
        _ = ⟪w, b 1⟫ := by rw [htrig, one_mul]
    calc w = ⟪w, b 0⟫ • b 0 + ⟪w, b 1⟫ • b 1 := hrepr
      _ = (⟪w, e₀⟫ * Real.cos α₀ + ⟪w, e₁⟫ * (-Real.sin α₀)) • b 0 +
            (⟪w, e₀⟫ * Real.sin α₀ + ⟪w, e₁⟫ * Real.cos α₀) • b 1 := by rw [hc0, hc1]
      _ = ⟪w, e₀⟫ • e₀ + ⟪w, e₁⟫ • e₁ := by
            rw [he₀_def, he₁_def, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
              add_smul, add_smul]
            abel
  · dsimp [e₀]; rw [inner_circleParam, show α₀ + t - α₀ = t by ring]
  · dsimp [e₁]
    rw [inner_circleParam, show α₀ + t - (α₀ + Real.pi / 2) = t - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]

/-- Pushforward of Lebesgue measure on `[0, 2π)` to the unit circle in a 2D inner product space. -/
@[expose] noncomputable def circleAngleMeasure [MeasurableSpace W]
    (hW : Module.finrank ℝ W = 2) : Measure W :=
  (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))).map (circleParam hW)

theorem circleAngleMeasure_def [MeasurableSpace W] (hW : Module.finrank ℝ W = 2) :
    circleAngleMeasure hW =
      (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))).map (circleParam hW) := rfl

theorem circleAngleMeasure_univ [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) :
    circleAngleMeasure hW Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [circleAngleMeasure, Measure.map_apply (continuous_circleParam hW).measurable .univ,
    Set.preimage_univ, Measure.restrict_apply .univ, Set.univ_inter, Real.volume_Ico, sub_zero]

theorem isFiniteMeasure_circleAngleMeasure [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) : IsFiniteMeasure (circleAngleMeasure hW) :=
  ⟨by rw [circleAngleMeasure_univ hW]; exact ENNReal.ofReal_lt_top⟩

private lemma circleAngleMeasure_apply_shift [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {A : Set W} (hA : MeasurableSet A)
    {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    circleAngleMeasure hW A =
      volume {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ circleParam hW (α₀ + s) ∈ A} := by
  let S : Set ℝ := (circleParam hW) ⁻¹' A
  have hS_meas : MeasurableSet S := hA.preimage (continuous_circleParam hW).measurable
  have hS_per : ∀ t : ℝ, t + 2 * Real.pi ∈ S ↔ t ∈ S := fun t ↦ by
    simp [S, circleParam_add_two_pi]
  have h1 : circleAngleMeasure hW A = volume (S ∩ Set.Ico 0 (2 * Real.pi)) := by
    rw [circleAngleMeasure, Measure.map_apply (continuous_circleParam hW).measurable hA,
      Measure.restrict_apply hS_meas]
  have hsplit1 : Set.Ico (0 : ℝ) (2 * Real.pi) = Set.Ico 0 α₀ ∪ Set.Ico α₀ (2 * Real.pi) :=
    (Set.Ico_union_Ico_eq_Ico hα₀.1 hα₀.2).symm
  have hsplit2 : Set.Ico α₀ (α₀ + 2 * Real.pi) =
      Set.Ico α₀ (2 * Real.pi) ∪ Set.Ico (2 * Real.pi) (α₀ + 2 * Real.pi) :=
    (Set.Ico_union_Ico_eq_Ico hα₀.2 (by linarith [hα₀.1])).symm
  have hdisj1 : Disjoint (S ∩ Set.Ico 0 α₀) (S ∩ Set.Ico α₀ (2 * Real.pi)) := by
    rw [Set.disjoint_left]
    rintro t ⟨_, _, ht1⟩ ⟨_, ht2, _⟩
    exact not_lt.mpr ht2 ht1
  have hdisj2 : Disjoint (S ∩ Set.Ico α₀ (2 * Real.pi))
      (S ∩ Set.Ico (2 * Real.pi) (α₀ + 2 * Real.pi)) := by
    rw [Set.disjoint_left]
    rintro t ⟨_, _, ht1⟩ ⟨_, ht2, _⟩
    exact not_lt.mpr ht2 ht1
  have hv1 : volume (S ∩ Set.Ico 0 (2 * Real.pi)) =
      volume (S ∩ Set.Ico 0 α₀) + volume (S ∩ Set.Ico α₀ (2 * Real.pi)) := by
    rw [hsplit1, Set.inter_union_distrib_left,
      measure_union hdisj1 (hS_meas.inter measurableSet_Ico)]
  have hv2 : volume (S ∩ Set.Ico α₀ (α₀ + 2 * Real.pi)) =
      volume (S ∩ Set.Ico α₀ (2 * Real.pi)) +
        volume (S ∩ Set.Ico (2 * Real.pi) (α₀ + 2 * Real.pi)) := by
    rw [hsplit2, Set.inter_union_distrib_left,
      measure_union hdisj2 (hS_meas.inter measurableSet_Ico)]
  have hshift_tail : S ∩ Set.Ico (2 * Real.pi) (α₀ + 2 * Real.pi) =
      (2 * Real.pi) +ᵥ (S ∩ Set.Ico 0 α₀) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    have hper' : -(2 * Real.pi) + t ∈ S ↔ t ∈ S := by
      simpa using (hS_per (-(2 * Real.pi) + t)).symm
    rw [hper']
    exact ⟨fun ⟨hS, h1, h2⟩ ↦ ⟨hS, by linarith, by linarith⟩,
      fun ⟨hS, h1, h2⟩ ↦ ⟨hS, by linarith, by linarith⟩⟩
  have htail_eq : volume (S ∩ Set.Ico (2 * Real.pi) (α₀ + 2 * Real.pi)) =
      volume (S ∩ Set.Ico 0 α₀) := by
    rw [hshift_tail, measure_vadd]
  have hshift_all : S ∩ Set.Ico α₀ (α₀ + 2 * Real.pi) =
      α₀ +ᵥ {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ circleParam hW (α₀ + s) ∈ A} := by
    ext t
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_ofPred_eq]
    have hadd : α₀ + (-α₀ + t) = t := by ring
    rw [hadd]
    exact ⟨fun ⟨hA, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, hA⟩,
      fun ⟨⟨h1, h2⟩, hA⟩ ↦ ⟨hA, by linarith, by linarith⟩⟩
  rw [h1, hv1, add_comm, ← htail_eq, ← hv2, hshift_all, measure_vadd]

private lemma cos_neg_iff_on_Ico {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Real.cos s < 0 ↔ s ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
  constructor
  · intro hneg
    have h1 : Real.pi / 2 < s := by
      by_contra hle; push Not at hle
      have hnn : 0 ≤ Real.cos s :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hle⟩
      linarith
    have h2 : s < 3 * Real.pi / 2 := by
      by_contra hge; push Not at hge
      have hnn : 0 ≤ Real.cos (2 * Real.pi - s) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.2, Real.pi_pos], by linarith⟩
      rw [Real.cos_two_pi_sub] at hnn
      linarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hsin : 0 < Real.sin (s - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos : Real.cos s = -Real.sin (s - Real.pi / 2) := by
      have h := Real.cos_add (s - Real.pi / 2) (Real.pi / 2)
      rw [show s - Real.pi / 2 + Real.pi / 2 = s by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two] at h
      linarith
    linarith

private lemma cos_nonpos_iff_on_Ico {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Real.cos s ≤ 0 ↔ s ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
  constructor
  · intro hnp
    have h1 : Real.pi / 2 ≤ s := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < Real.cos s :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hlt⟩
      linarith
    have h2 : s ≤ 3 * Real.pi / 2 := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < Real.cos (2 * Real.pi - s) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.2, Real.pi_pos], by linarith⟩
      rw [Real.cos_two_pi_sub] at hpos
      linarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hsin : 0 ≤ Real.sin (s - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hcos : Real.cos s = -Real.sin (s - Real.pi / 2) := by
      have h := Real.cos_add (s - Real.pi / 2) (Real.pi / 2)
      rw [show s - Real.pi / 2 + Real.pi / 2 = s by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two] at h
      linarith
    linarith

private lemma cos_eq_zero_iff_on_Ico {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Real.cos s = 0 ↔ s = Real.pi / 2 ∨ s = 3 * Real.pi / 2 := by
  constructor
  · intro h0
    have hcc := (cos_nonpos_iff_on_Ico hs).mp h0.le
    by_contra hne; push Not at hne
    have hoo : s ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
      ⟨lt_of_le_of_ne hcc.1 (Ne.symm hne.1), lt_of_le_of_ne hcc.2 hne.2⟩
    linarith [(cos_neg_iff_on_Ico hs).mpr hoo]
  · rintro (rfl | rfl)
    · exact Real.cos_pi_div_two
    · rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]

theorem circleAngleMeasure_orth_eq_zero [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {v : W} (hv : v ≠ 0) :
    circleAngleMeasure hW {w : W | ⟪w, v⟫ = 0} = 0 := by
  have hmeas : MeasurableSet {w : W | ⟪w, v⟫ = 0} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : W := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨α₀, hα₀, hγ⟩ := circleParam_eq_of_unit hW hu
  rw [circleAngleMeasure_apply_shift hW hmeas ⟨hα₀.1, hα₀.2.le⟩]
  have hsub : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      circleParam hW (α₀ + s) ∈ {w : W | ⟪w, v⟫ = 0}} ⊆
      {Real.pi / 2, 3 * Real.pi / 2} := by
    rintro s ⟨hs, h0⟩
    have h0' : ⟪circleParam hW (α₀ + s), v⟫ = 0 := h0
    have hu0 : ⟪circleParam hW (α₀ + s), u⟫ = 0 := by
      dsimp [u]; rw [real_inner_smul_right, h0', mul_zero]
    rw [← hγ, inner_circleParam, show α₀ + s - α₀ = s by ring] at hu0
    exact (cos_eq_zero_iff_on_Ico hs).mp hu0
  exact measure_mono_null hsub ((Set.toFinite ({Real.pi / 2, 3 * Real.pi / 2} : Set ℝ)).measure_zero
    volume)

theorem circleAngleMeasure_halfspace_lt [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {u : W} (hu : ‖u‖ = 1) :
    circleAngleMeasure hW {w : W | ⟪w, u⟫ < 0} = ENNReal.ofReal Real.pi := by
  have hmeas : MeasurableSet {w : W | ⟪w, u⟫ < 0} :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  obtain ⟨α₀, hα₀, hγ⟩ := circleParam_eq_of_unit hW hu
  rw [circleAngleMeasure_apply_shift hW hmeas ⟨hα₀.1, hα₀.2.le⟩]
  have heq : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      circleParam hW (α₀ + s) ∈ {w : W | ⟪w, u⟫ < 0}} =
      Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
    ext s
    simp only [Set.mem_ofPred_eq, ← hγ, inner_circleParam, show α₀ + s - α₀ = s by ring]
    exact ⟨fun ⟨hs, hlt⟩ ↦ (cos_neg_iff_on_Ico hs).mp hlt, fun hoo ↦ by
      have hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [hoo.1, Real.pi_pos], by linarith [hoo.2, Real.pi_pos]⟩
      exact ⟨hs, (cos_neg_iff_on_Ico hs).mpr hoo⟩⟩
  rw [heq, Real.volume_Ioo, show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring]

theorem circleAngleMeasure_halfspace_le [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {u : W} (hu : ‖u‖ = 1) :
    circleAngleMeasure hW {w : W | ⟪w, u⟫ ≤ 0} = ENNReal.ofReal Real.pi := by
  have hmeas : MeasurableSet {w : W | ⟪w, u⟫ ≤ 0} :=
    (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
  obtain ⟨α₀, hα₀, hγ⟩ := circleParam_eq_of_unit hW hu
  rw [circleAngleMeasure_apply_shift hW hmeas ⟨hα₀.1, hα₀.2.le⟩]
  have heq : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      circleParam hW (α₀ + s) ∈ {w : W | ⟪w, u⟫ ≤ 0}} =
      Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
    ext s
    simp only [Set.mem_ofPred_eq, ← hγ, inner_circleParam, show α₀ + s - α₀ = s by ring]
    exact ⟨fun ⟨hs, hle⟩ ↦ (cos_nonpos_iff_on_Ico hs).mp hle, fun hcc ↦ by
      have hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [hcc.1, Real.pi_pos], by linarith [hcc.2, Real.pi_pos]⟩
      exact ⟨hs, (cos_nonpos_iff_on_Ico hs).mpr hcc⟩⟩
  rw [heq, Real.volume_Icc, show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring]

/-- **Polar-wedge identity in two dimensions**: for two linearly independent unit vectors
`u₁, u₂` in a 2D inner product space `W`, the positive cone `cone{u₁, u₂}` has angle measure
`δ ∈ (0, π)`, while both the open and closed dual inward sectors have angle measure `π - δ`. -/
theorem circleAngleMeasure_dual_cone [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {u₁ u₂ : W} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hli : LinearIndependent ℝ ![u₁, u₂]) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) Real.pi,
      circleAngleMeasure hW {w : W | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • u₁ + b • u₂} =
        ENNReal.ofReal δ ∧
      circleAngleMeasure hW {w : W | ⟪w, u₁⟫ < 0 ∧ ⟪w, u₂⟫ < 0} =
        ENNReal.ofReal (Real.pi - δ) ∧
      circleAngleMeasure hW {w : W | ⟪w, u₁⟫ ≤ 0 ∧ ⟪w, u₂⟫ ≤ 0} =
        ENNReal.ofReal (Real.pi - δ) := by
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have := hli.injective (show (![u₁, u₂] : Fin 2 → W) 0 = ![u₁, u₂] 1 by simp [h])
    exact absurd this (by decide)
  have hne_neg : u₁ ≠ -u₂ := fun h ↦ by
    have h0 : (1 : ℝ) • u₁ + (1 : ℝ) • u₂ = 0 := by simp [h]
    have hsum : ∑ i : Fin 2, (1 : ℝ) • ![u₁, u₂] i = 0 := by simpa [Fin.sum_univ_two] using h0
    have h1 := Fintype.linearIndependent_iff.mp hli (fun _ ↦ (1 : ℝ)) hsum 0
    norm_num at h1
  obtain ⟨α₁, hα₁, hγ₁⟩ := circleParam_eq_of_unit hW hu₁
  obtain ⟨α₂, hα₂, hγ₂⟩ := circleParam_eq_of_unit hW hu₂
  let d : ℝ := if α₁ ≤ α₂ then α₂ - α₁ else α₂ + 2 * Real.pi - α₁
  have hd_pos : 0 < d := by
    dsimp [d]; split_ifs with h
    · refine lt_of_le_of_ne (sub_nonneg.mpr h) fun h0 ↦ hne ?_
      have heq : α₁ = α₂ := by linarith
      rw [← hγ₁, ← hγ₂, heq]
    · linarith [hα₁.2, hα₂.1]
  have hd_lt : d < 2 * Real.pi := by
    dsimp [d]; split_ifs with h
    · linarith [hα₁.1, hα₂.2]
    · push Not at h; linarith
  have hγ_d : circleParam hW (α₁ + d) = u₂ := by
    dsimp [d]; split_ifs with h
    · rw [add_sub_cancel, hγ₂]
    · rw [show α₁ + (α₂ + 2 * Real.pi - α₁) = α₂ + 2 * Real.pi by ring, circleParam_add_two_pi,
        hγ₂]
  have hd_ne_pi : d ≠ Real.pi := fun hpi ↦ hne_neg <| by
    have hneg : circleParam hW (α₁ + Real.pi) = -circleParam hW α₁ := by
      simp only [circleParam, Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_add]
    rw [← hγ₁, ← hγ_d, hpi, hneg, neg_neg]
  have hpair : ∃ (α₀ δ : ℝ), α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ δ ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      ((circleParam hW α₀ = u₁ ∧ circleParam hW (α₀ + δ) = u₂) ∨
       (circleParam hW α₀ = u₂ ∧ circleParam hW (α₀ + δ) = u₁)) := by
    rcases lt_or_gt_of_ne hd_ne_pi with hlt | hgt
    · exact ⟨α₁, d, ⟨hα₁.1, hα₁.2.le⟩, ⟨hd_pos, hlt⟩, Or.inl ⟨hγ₁, hγ_d⟩⟩
    · refine ⟨α₂, 2 * Real.pi - d, ⟨hα₂.1, hα₂.2.le⟩, ⟨by linarith, by linarith⟩, Or.inr ⟨hγ₂, ?_⟩⟩
      dsimp [d] at hgt ⊢; split_ifs at hgt ⊢ with h
      · rw [show α₂ + (2 * Real.pi - (α₂ - α₁)) = α₁ + 2 * Real.pi by ring,
          circleParam_add_two_pi, hγ₁]
      · rw [show α₂ + (2 * Real.pi - (α₂ + 2 * Real.pi - α₁)) = α₁ by ring, hγ₁]
  obtain ⟨α₀, δ, hα₀, hδ, hcase⟩ := hpair
  suffices hgen : ∀ (v₁ v₂ : W), circleParam hW α₀ = v₁ → circleParam hW (α₀ + δ) = v₂ →
      circleAngleMeasure hW {w : W | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • v₁ + b • v₂} =
        ENNReal.ofReal δ ∧
      circleAngleMeasure hW {w : W | ⟪w, v₁⟫ < 0 ∧ ⟪w, v₂⟫ < 0} =
        ENNReal.ofReal (Real.pi - δ) ∧
      circleAngleMeasure hW {w : W | ⟪w, v₁⟫ ≤ 0 ∧ ⟪w, v₂⟫ ≤ 0} =
        ENNReal.ofReal (Real.pi - δ) by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨δ, hδ, hgen u₁ u₂ h1 h2⟩
    · obtain ⟨hN, hTop, hTcl⟩ := hgen u₂ u₁ h1 h2
      refine ⟨δ, hδ, ?_, ?_, ?_⟩
      · convert hN using 2; ext w; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by rw [h, add_comm]⟩,
          fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by rw [h, add_comm]⟩⟩
      · convert hTop using 2; ext w; simp only [Set.mem_ofPred_eq, and_comm]
      · convert hTcl using 2; ext w; simp only [Set.mem_ofPred_eq, and_comm]
  intro v₁ v₂ hv₁ hv₂
  obtain ⟨hdecomp, hcoords⟩ := circleParam_shift_basis hW α₀
  set e₀ := circleParam hW α₀
  set e₁ := circleParam hW (α₀ + Real.pi / 2)
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
  have hv₁_eq : v₁ = e₀ := hv₁.symm
  have hv₂_eq : v₂ = Real.cos δ • e₀ + Real.sin δ • e₁ := by
    rw [← hv₂, hdecomp (circleParam hW (α₀ + δ)), (hcoords δ).1, (hcoords δ).2]
  have hN_eq : {w : W | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • v₁ + b • v₂} =
      {w : W | 0 ≤ ⟪w, e₁⟫ ∧ 0 ≤ ⟪w, e₀⟫ * Real.sin δ - ⟪w, e₁⟫ * Real.cos δ} := by
    have he₀₀ : ⟪e₀, e₀⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_circleParam, one_pow]
    have he₁₁ : ⟪e₁, e₁⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_circleParam, one_pow]
    have he₀₁ : ⟪e₀, e₁⟫ = 0 := by
      dsimp [e₀, e₁]
      rw [inner_circleParam, show α₀ - (α₀ + Real.pi / 2) = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two]
    have he₁₀ : ⟪e₁, e₀⟫ = 0 := by rwa [real_inner_comm]
    ext w; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      rw [hv₁_eq, hv₂_eq]
      have h0 : ⟪a • e₀ + b • (Real.cos δ • e₀ + Real.sin δ • e₁), e₀⟫ = a + b * Real.cos δ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, he₀₀, he₁₀]
        ring
      have h1 : ⟪a • e₀ + b • (Real.cos δ • e₀ + Real.sin δ • e₁), e₁⟫ = b * Real.sin δ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, he₀₁, he₁₁]
        ring
      rw [h0, h1]
      exact ⟨mul_nonneg hb hsinδ.le, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(⟪w, e₀⟫ * Real.sin δ - ⟪w, e₁⟫ * Real.cos δ) / Real.sin δ,
        ⟪w, e₁⟫ / Real.sin δ, div_nonneg h2 hsinδ.le, div_nonneg h1 hsinδ.le, ?_⟩
      rw [hv₁_eq, hv₂_eq]
      conv_lhs => rw [hdecomp w]
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
        div_mul_cancel₀ _ hsinδ.ne',
        show (⟪w, e₀⟫ * Real.sin δ - ⟪w, e₁⟫ * Real.cos δ) / Real.sin δ +
          ⟪w, e₁⟫ / Real.sin δ * Real.cos δ = ⟪w, e₀⟫ by field_simp [hsinδ.ne']; ring]
  have hN_meas : MeasurableSet {w : W | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • v₁ + b • v₂} := by
    rw [hN_eq, Set.ofPred_and]
    exact ((isClosed_le continuous_const (continuous_id.inner continuous_const)).inter
      (isClosed_le continuous_const
        (((continuous_id.inner continuous_const).mul continuous_const).sub
          ((continuous_id.inner continuous_const).mul continuous_const)))).measurableSet
  have hTop_meas : MeasurableSet {w : W | ⟪w, v₁⟫ < 0 ∧ ⟪w, v₂⟫ < 0} := by
    rw [Set.ofPred_and]
    exact ((isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const)).measurableSet
  have hTcl_meas : MeasurableSet {w : W | ⟪w, v₁⟫ ≤ 0 ∧ ⟪w, v₂⟫ ≤ 0} := by
    rw [Set.ofPred_and]
    exact ((isClosed_le (continuous_id.inner continuous_const) continuous_const).inter
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)).measurableSet
  refine ⟨?_, ?_, ?_⟩
  · rw [circleAngleMeasure_apply_shift hW hN_meas hα₀, hN_eq]
    have hset : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        circleParam hW (α₀ + s) ∈
          {w : W | 0 ≤ ⟪w, e₁⟫ ∧ 0 ≤ ⟪w, e₀⟫ * Real.sin δ - ⟪w, e₁⟫ * Real.cos δ}} =
        Set.Icc 0 δ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, (hcoords s).1, (hcoords s).2]
      have hsub_sin : Real.cos s * Real.sin δ - Real.sin s * Real.cos δ = Real.sin (δ - s) := by
        rw [Real.sin_sub]; ring
      rw [hsub_sin]
      constructor
      · rintro ⟨hs, hs1, hs2⟩
        have hs_pi : s ≤ Real.pi := by
          by_contra hgt; push Not at hgt
          have hneg : Real.sin s < 0 := by
            have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi - s) (by linarith [hs.2])
              (by linarith)
            rw [Real.sin_two_pi_sub] at this; linarith
          linarith
        have hs_δ : s ≤ δ := by
          by_contra hgt; push Not at hgt
          have hneg : Real.sin (δ - s) < 0 := by
            have := Real.sin_pos_of_pos_of_lt_pi (x := s - δ) (by linarith)
              (by linarith [hδ.1])
            rw [show δ - s = -(s - δ) by ring, Real.sin_neg]; linarith
          linarith
        exact ⟨hs.1, hs_δ⟩
      · rintro ⟨h0, hle⟩
        refine ⟨⟨h0, by linarith [hδ.2, Real.pi_pos]⟩,
          Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hδ.2]),
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hδ.2])⟩
    rw [hset, Real.volume_Icc, sub_zero]
  · rw [circleAngleMeasure_apply_shift hW hTop_meas hα₀]
    have hset : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        circleParam hW (α₀ + s) ∈ {w : W | ⟪w, v₁⟫ < 0 ∧ ⟪w, v₂⟫ < 0}} =
        Set.Ioo (δ + Real.pi / 2) (3 * Real.pi / 2) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hv₁_eq, (hcoords s).1, ← hv₂, inner_circleParam,
        show α₀ + s - (α₀ + δ) = s - δ by ring]
      constructor
      · rintro ⟨hs, h1, h2⟩
        obtain ⟨hs1, hs2⟩ := (cos_neg_iff_on_Ico hs).mp h1
        refine ⟨?_, hs2⟩
        by_contra hle; push Not at hle
        have hnn : 0 ≤ Real.cos (s - δ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hδ.2], by linarith⟩
        linarith
      · rintro ⟨h1, h2⟩
        have hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith [hδ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
        refine ⟨hs, (cos_neg_iff_on_Ico hs).mpr ⟨by linarith [hδ.1], h2⟩, ?_⟩
        have hsd : s - δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith [Real.pi_pos], by linarith [hδ.1, Real.pi_pos]⟩
        exact (cos_neg_iff_on_Ico hsd).mpr ⟨by linarith, by linarith [hδ.1]⟩
    rw [hset, Real.volume_Ioo, show 3 * Real.pi / 2 - (δ + Real.pi / 2) = Real.pi - δ by ring]
  · rw [circleAngleMeasure_apply_shift hW hTcl_meas hα₀]
    have hset : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        circleParam hW (α₀ + s) ∈ {w : W | ⟪w, v₁⟫ ≤ 0 ∧ ⟪w, v₂⟫ ≤ 0}} =
        Set.Icc (δ + Real.pi / 2) (3 * Real.pi / 2) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, hv₁_eq, (hcoords s).1, ← hv₂, inner_circleParam,
        show α₀ + s - (α₀ + δ) = s - δ by ring]
      constructor
      · rintro ⟨hs, h1, h2⟩
        obtain ⟨hs1, hs2⟩ := (cos_nonpos_iff_on_Ico hs).mp h1
        refine ⟨?_, hs2⟩
        by_contra hlt; push Not at hlt
        have hpos : 0 < Real.cos (s - δ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.2], by linarith⟩
        linarith
      · rintro ⟨h1, h2⟩
        have hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith [hδ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
        refine ⟨hs, (cos_nonpos_iff_on_Ico hs).mpr ⟨by linarith [hδ.1], h2⟩, ?_⟩
        have hsd : s - δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith [Real.pi_pos], by linarith [hδ.1, Real.pi_pos]⟩
        exact (cos_nonpos_iff_on_Ico hsd).mpr ⟨by linarith, by linarith [hδ.1]⟩
    rw [hset, Real.volume_Icc, show 3 * Real.pi / 2 - (δ + Real.pi / 2) = Real.pi - δ by ring]

theorem measure_biUnion_finset_of_pairwise_null {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → Set α)
    (hmeas : ∀ i ∈ s, MeasurableSet (f i))
    (hnull : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (f i ∩ f j) = 0) :
    μ (⋃ i ∈ s, f i) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hmeas_t : MeasurableSet (⋃ i ∈ t, f i) :=
      Finset.measurableSet_biUnion t fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    have hinter : μ (f a ∩ ⋃ i ∈ t, f i) = 0 := by
      rw [Set.inter_iUnion₂]
      refine measure_mono_null Subset.rfl ?_
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        hnull a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hadd := measure_union_add_inter (μ := μ) (f a) hmeas_t
    rw [hinter, add_zero] at hadd
    rw [hadd, ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦ hnull i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)]

end CircleAngleMeasure

/-! ### 2. Subfacet Inward-Step Lemma -/

section SubfacetInwardStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Inward-step lemma at a subfacet relative interior point**: if `G = F₁ ∩ F₂` is a subfacet of
a full-dimensional polytope `P` where `F₁, F₂` are the unique two facets containing `G` with
outward unit normals `u₁, u₂`, and `x ∈ intrinsicInterior ℝ G`, then there exists `r > 0` such that
`x + v ∈ interior P` whenever `‖v‖ < r`, `⟪v, u₁⟫ < 0`, and `⟪v, u₂⟫ < 0`. -/
theorem exists_pos_inward_mem_interior_subfacet
    {P G F₁ F₂ : Set E} (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hG : IsSubfacet P G) (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂)
    (hGF₁ : G ⊆ F₁) (hGF₂ : G ⊆ F₂)
    (huniq : ∀ F : Set E, IsFacet P F → G ⊆ F → F = F₁ ∨ F = F₂)
    {u₁ u₂ : E} (hu₁_norm : ‖u₁‖ = 1) (hu₁_mem : u₁ ∈ normalCone P F₁)
    (hu₂_norm : ‖u₂‖ = 1) (hu₂_mem : u₂ ∈ normalCone P F₂)
    {x : E} (hx : x ∈ intrinsicInterior ℝ G) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : E, ‖v‖ < r → ⟪v, u₁⟫ < 0 → ⟪v, u₂⟫ < 0 → x + v ∈ interior P := by
  classical
  obtain ⟨uF, cF, hprops, hP_inter⟩ := hP.eq_iInter_facet_halfspace hPint
  let ι := {F : Set E // IsFacet P F}
  let _ : Fintype ι := hP.finite_facets.fintype
  have huF₁ : uF ⟨F₁, hF₁⟩ = u₁ :=
    (hP.existsUnique_unit_normal_of_isFacet hPint hF₁).unique
      ⟨(hprops ⟨F₁, hF₁⟩).1, (hprops ⟨F₁, hF₁⟩).2.1⟩ ⟨hu₁_norm, hu₁_mem⟩
  have huF₂ : uF ⟨F₂, hF₂⟩ = u₂ :=
    (hP.existsUnique_unit_normal_of_isFacet hPint hF₂).unique
      ⟨(hprops ⟨F₂, hF₂⟩).1, (hprops ⟨F₂, hF₂⟩).2.1⟩ ⟨hu₂_norm, hu₂_mem⟩
  have hxG : x ∈ G := intrinsicInterior_subset hx
  have hxP : x ∈ P := hG.isFace.subset hxG
  have hstrict : ∀ F : ι, F.1 ≠ F₁ → F.1 ≠ F₂ → ⟪x, uF F⟫ < cF F := by
    intro F hne₁ hne₂
    have hle : ⟪x, uF F⟫ ≤ cF F := Set.mem_iInter.mp (hP_inter ▸ hxP) F
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let a : E →ᵃ[ℝ] ℝ :=
      { toFun := fun z ↦ cF F - ⟪z, uF F⟫
        linear := -(innerSL ℝ (uF F)).toLinearMap
        map_vadd' p v := by
          simp only [vadd_eq_add, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
            innerSL_apply_apply, inner_add_left, real_inner_comm v (uF F)]
          ring }
    have ha_nn : ∀ z ∈ G, 0 ≤ a z := fun z hz ↦ by
      have hzf : ⟪z, uF F⟫ ≤ cF F := Set.mem_iInter.mp (hP_inter ▸ hG.isFace.subset hz) F
      change 0 ≤ cF F - ⟪z, uF F⟫
      linarith
    have ha_x : a x = 0 := by change cF F - ⟪x, uF F⟫ = 0; linarith
    have hGsubF : G ⊆ F.1 := by
      rw [(hprops F).2.2.1]
      intro z hz
      have hzero := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior ha_nn hx ha_x hz
      change cF F - ⟪z, uF F⟫ = 0 at hzero
      refine ⟨hG.isFace.subset hz, fun y hyP ↦ ?_⟩
      have hyf : ⟪y, uF F⟫ ≤ cF F := Set.mem_iInter.mp (hP_inter ▸ hyP) F
      linarith
    rcases huniq F.1 F.2 hGsubF with h1 | h2
    · exact hne₁ h1
    · exact hne₂ h2
  let others : Finset ι := Finset.univ.filter (fun F : ι ↦ F.1 ≠ F₁ ∧ F.1 ≠ F₂)
  let vals : Finset ℝ := insert 1 (others.image (fun F ↦ cF F - ⟪x, uF F⟫))
  have hvals_ne : vals.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let r : ℝ := vals.min' hvals_ne
  have hr_pos : 0 < r := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hv'
      have hne := (Finset.mem_filter.mp hF).2
      exact sub_pos.mpr (hstrict F hne.1 hne.2)
  refine ⟨r, hr_pos, fun v hv_norm hv₁ hv₂ ↦ ?_⟩
  let U : Set E := ⋂ F : ι, {y : E | ⟪y, uF F⟫ < cF F}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun F ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hU_sub : U ⊆ P := by
    rw [hP_inter]
    exact Set.iInter_mono fun F y (hy : ⟪y, uF F⟫ < cF F) ↦ hy.le
  refine mem_interior.mpr ⟨U, hU_sub, hU_open, Set.mem_iInter.mpr fun F ↦ ?_⟩
  by_cases h1 : F.1 = F₁
  · have hFeq : F = ⟨F₁, hF₁⟩ := Subtype.ext h1
    subst hFeq
    have hx_eq : ⟪x, uF ⟨F₁, hF₁⟩⟫ = cF ⟨F₁, hF₁⟩ := (hprops ⟨F₁, hF₁⟩).2.2.2 x (hGF₁ hxG)
    rw [Set.mem_ofPred_eq, inner_add_left, hx_eq, huF₁]
    linarith
  · by_cases h2 : F.1 = F₂
    · have hFeq : F = ⟨F₂, hF₂⟩ := Subtype.ext h2
      subst hFeq
      have hx_eq : ⟪x, uF ⟨F₂, hF₂⟩⟫ = cF ⟨F₂, hF₂⟩ := (hprops ⟨F₂, hF₂⟩).2.2.2 x (hGF₂ hxG)
      rw [Set.mem_ofPred_eq, inner_add_left, hx_eq, huF₂]
      linarith
    · have hr_le : r ≤ cF F - ⟪x, uF F⟫ :=
        Finset.min'_le vals _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, h1, h2⟩)))
      have hvu : ⟪v, uF F⟫ ≤ ‖v‖ := by
        simpa [(hprops F).1] using real_inner_le_norm v (uF F)
      rw [Set.mem_ofPred_eq, inner_add_left]
      linarith

end SubfacetInwardStep

/-! ### 3. Belt Subfacet Geometry, Vertex Bijection, and `L`-Volumes -/

section BeltGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem vectorSpan_eq_top_of_nonempty_interior_aux {K : Set E}
    (hK : (interior K).Nonempty) : vectorSpan ℝ K = ⊤ := by
  obtain ⟨p, hp⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  rw [eq_top_iff]; intro v _
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hmem : p + t • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  have hsub : t • v ∈ vectorSpan ℝ K := by
    simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
  simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ K).smul_mem t⁻¹ hsub

private lemma two_extremePoints_of_one_dim_polytope {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hK : IsPolytope K) (hdim : Module.finrank ℝ (vectorSpan ℝ K) = 1) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ K.extremePoints ℝ = {v₁, v₂} ∧
      2 • symmetryCenter K - v₁ = v₂ ∧ 2 • symmetryCenter K - v₂ = v₁ := by
  have hnot_sub : ¬ (K.extremePoints ℝ).Subsingleton := fun hsub ↦ by
    have hKsub : K.Subsingleton := by
      rw [hK.convexHull_extremePoints]
      rcases hsub.eq_empty_or_singleton with h0 | ⟨x, hx⟩ <;> simp [*]
    have h0 : Module.finrank ℝ (vectorSpan ℝ K) = 0 := by
      rw [← affineDim_def, affineDim_eq_zero_iff_subsingleton]; exact hKsub
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Set.not_subsingleton_iff.mp hnot_sub
  have hall : ∀ w ∈ K.extremePoints ℝ, w = v₁ ∨ w = v₂ := fun w hw ↦ by
    by_contra hne; push Not at hne
    have hsp : Submodule.span ℝ ({v₂ - v₁} : Set V) = vectorSpan ℝ K :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hv₂.1 hv₁.1)))
        (by rw [finrank_span_singleton (sub_ne_zero.mpr h12.symm), hdim])
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hsp.symm ▸ vsub_mem_vectorSpan ℝ hw.1 hv₁.1)
    have hweq : w = v₁ + t • (v₂ - v₁) := eq_add_of_sub_eq' ht.symm
    have ht0 : t ≠ 0 := fun h0 ↦ hne.1 (by rw [hweq, h0, zero_smul, add_zero])
    have ht1 : t ≠ 1 := fun h1 ↦ hne.2 (by rw [hweq, h1, one_smul, add_sub_cancel])
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · have h1mt : 0 < 1 - t := by linarith
      refine hne.1 (hv₁.2 hw.1 hv₂.1 ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr h1mt,
        mul_pos (neg_pos.mpr htneg) (inv_pos.mpr h1mt), by field_simp; ring, ?_⟩)
      rw [hweq]
      have hc1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1mt.ne'
      have hc2 : (1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹ = 0 := by ring
      calc (1 - t)⁻¹ • (v₁ + t • (v₂ - v₁)) + ((-t) * (1 - t)⁻¹) • v₂
          = ((1 - t)⁻¹ * (1 - t)) • v₁ + ((1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹) • v₂ := by module
        _ = v₁ := by rw [hc1, hc2]; simp
    · rcases lt_or_gt_of_ne ht1 with htlt1 | htgt1
      · exact hne.1 (hw.2 hv₁.1 hv₂.1
          ⟨1 - t, t, sub_pos.mpr htlt1, htpos, sub_add_cancel 1 t, by rw [hweq]; module⟩).symm
      · refine h12 (hv₂.2 hv₁.1 hw.1 ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ htgt1),
          inv_pos.mpr htpos, sub_add_cancel 1 t⁻¹, ?_⟩)
        rw [hweq, smul_add, smul_smul, smul_sub, inv_mul_cancel₀ htpos.ne']; module
  have hext : K.extremePoints ℝ = {v₁, v₂} :=
    Subset.antisymm hall (fun _ hx ↦ hx.elim (· ▸ hv₁) (· ▸ hv₂))
  have hK_eq : K = convexHull ℝ {v₁, v₂} := hext ▸ hK.convexHull_extremePoints
  let c : V := (1 / 2 : ℝ) • (v₁ + v₂)
  have h2c : 2 • c = v₁ + v₂ := by
    dsimp [c]; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hrefl : (fun y : V ↦ 2 • c - y) '' K = K := by
    let T : V →ᵃ[ℝ] V :=
      { toFun := fun y ↦ v₁ + v₂ - y
        linear := -LinearMap.id
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.id_apply]; abel }
    rw [h2c]; change T '' K = K; rw [hK_eq, T.image_convexHull]; congr 1
    ext y; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ hz.elim (fun h ↦ Or.inr ?_) (fun h ↦ Or.inl ?_),
      fun hy ↦ hy.elim (fun h ↦ ⟨v₂, Or.inr rfl, ?_⟩) (fun h ↦ ⟨v₁, Or.inl rfl, ?_⟩)⟩
    · rw [← hzy, h]; change v₁ + v₂ - v₁ = v₂; abel
    · rw [← hzy, h]; change v₁ + v₂ - v₂ = v₁; abel
    · rw [h]; change v₁ + v₂ - v₂ = v₁; abel
    · rw [h]; change v₁ + v₂ - v₁ = v₂; abel
  have hc_eq : c = symmetryCenter K :=
    eq_symmetryCenter_of_reflect_eq ⟨v₁, hK_eq ▸ subset_convexHull ℝ _ (Or.inl rfl)⟩
      hK.isCompact.isBounded hrefl
  exact ⟨v₁, v₂, h12, hext, by rw [← hc_eq, h2c]; abel, by rw [← hc_eq, h2c]; abel⟩

/-- Projection, diamond-facet, and 2D normal-cone representation for any subfacet `K` parallel
to `G`. -/
theorem subfacet_proj_data {P G K : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hG : IsSubfacet P G) (hK : IsSubfacet P K) (hspan : vectorSpan ℝ K = vectorSpan ℝ G) :
    let π := subfacetProj G
    let Q := π '' P
    ∃ (v : (vectorSpan ℝ G)ᗮ) (F₁ F₂ : Set E) (w₁ w₂ : (vectorSpan ℝ G)ᗮ),
      v ∈ Q.extremePoints ℝ ∧ π '' K = {v} ∧ K = P ∩ π ⁻¹' {v} ∧
      IsFacet P F₁ ∧ IsFacet P F₂ ∧ F₁ ≠ F₂ ∧ K = F₁ ∩ F₂ ∧
      (∀ F : Set E, IsFacet P F → K ⊆ F → F = F₁ ∨ F = F₂) ∧
      ‖w₁‖ = 1 ∧ (w₁ : E) ∈ normalCone P F₁ ∧
      ‖w₂‖ = 1 ∧ (w₂ : E) ∈ normalCone P F₂ ∧
      LinearIndependent ℝ ![w₁, w₂] ∧
      normalCone Q {v} = {w | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • w₁ + b • w₂} := by
  intro π Q
  have hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := hG.finrank_orthogonal_vectorSpan hPint
  obtain ⟨hQ, _⟩ := isPolytope_image_subfacetProj G hP hPint
  obtain ⟨F₁, F₂, hF₁, hF₂, hFne, hKinter, hKF₁, hKF₂, huniq⟩ := hK.diamond_property hP hPint
  have hKsub₁ : K ⊆ F₁ := hKinter ▸ Set.inter_subset_left
  have hKsub₂ : K ⊆ F₂ := hKinter ▸ Set.inter_subset_right
  obtain ⟨u₁, ⟨hu₁_norm, hu₁_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF₁
  obtain ⟨u₂, ⟨hu₂_norm, hu₂_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF₂
  have hF₁_supp : F₁ = supportFaceSet P u₁ :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₁ hu₁_norm hu₁_mem).1
  have hF₂_supp : F₂ = supportFaceSet P u₂ :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF₂ hu₂_norm hu₂_mem).1
  have hu₁_orth : u₁ ∈ (vectorSpan ℝ G)ᗮ :=
    (Submodule.orthogonal_le (hspan ▸ vectorSpan_mono ℝ hKsub₁))
      (normalCone_subset_orthogonal_vectorSpan P F₁ hu₁_mem)
  have hu₂_orth : u₂ ∈ (vectorSpan ℝ G)ᗮ :=
    (Submodule.orthogonal_le (hspan ▸ vectorSpan_mono ℝ hKsub₂))
      (normalCone_subset_orthogonal_vectorSpan P F₂ hu₂_mem)
  let w₁ : (vectorSpan ℝ G)ᗮ := ⟨u₁, hu₁_orth⟩
  let w₂ : (vectorSpan ℝ G)ᗮ := ⟨u₂, hu₂_orth⟩
  have hw₁_norm : ‖w₁‖ = 1 := hu₁_norm
  have hw₂_norm : ‖w₂‖ = 1 := hu₂_norm
  obtain ⟨x₀, hx₀K⟩ := hK.nonempty
  let v : (vectorSpan ℝ G)ᗮ := π x₀
  have hK_img : π '' K = {v} :=
    image_subfacetProj_eq_singleton_of_vectorSpan_le G hspan.le hx₀K
  have hK_pre : K = P ∩ π ⁻¹' {v} := by
    refine Subset.antisymm (fun x hx ↦ ⟨hK.isFace.subset hx, by
      change π x ∈ ({v} : Set _); rw [← hK_img]; exact ⟨x, hx, rfl⟩⟩) fun x ⟨hxP, hxv⟩ ↦ ?_
    have hpx : π x = π x₀ := hxv
    rw [hKinter]
    refine ⟨?_, ?_⟩
    · rw [hF₁_supp, mem_supportFaceSet_iff]
      refine ⟨hxP, fun y hyP ↦ ?_⟩
      have heq : ⟪x, u₁⟫ = ⟪x₀, u₁⟫ := by
        change ⟪x, (w₁ : E)⟫ = ⟪x₀, (w₁ : E)⟫
        rw [← inner_subfacetProj_left G x w₁, ← inner_subfacetProj_left G x₀ w₁, hpx]
      rw [heq]; exact (hF₁_supp ▸ hKsub₁ hx₀K).2 y hyP
    · rw [hF₂_supp, mem_supportFaceSet_iff]
      refine ⟨hxP, fun y hyP ↦ ?_⟩
      have heq : ⟪x, u₂⟫ = ⟪x₀, u₂⟫ := by
        change ⟪x, (w₂ : E)⟫ = ⟪x₀, (w₂ : E)⟫
        rw [← inner_subfacetProj_left G x w₂, ← inner_subfacetProj_left G x₀ w₂, hpx]
      rw [heq]; exact (hF₂_supp ▸ hKsub₂ hx₀K).2 y hyP
  have hv_supp : {v} = supportFaceSet Q (w₁ + w₂) := by
    ext y
    simp only [mem_singleton_iff, mem_supportFaceSet_iff]
    constructor
    · rintro rfl
      refine ⟨⟨x₀, hK.isFace.subset hx₀K, rfl⟩, ?_⟩
      rintro _ ⟨z, hzP, rfl⟩
      rw [inner_add_right, inner_add_right, inner_subfacetProj_left, inner_subfacetProj_left,
        inner_subfacetProj_left, inner_subfacetProj_left]
      exact add_le_add ((hF₁_supp ▸ hKsub₁ hx₀K).2 z hzP) ((hF₂_supp ▸ hKsub₂ hx₀K).2 z hzP)
    · rintro ⟨⟨z, hzP, rfl⟩, hmax⟩
      have hge := hmax v ⟨x₀, hK.isFace.subset hx₀K, rfl⟩
      rw [inner_add_right, inner_add_right, inner_subfacetProj_left, inner_subfacetProj_left,
        inner_subfacetProj_left, inner_subfacetProj_left] at hge
      have h1 : ⟪z, (w₁ : E)⟫ ≤ ⟪x₀, (w₁ : E)⟫ := (hF₁_supp ▸ hKsub₁ hx₀K).2 z hzP
      have h2 : ⟪z, (w₂ : E)⟫ ≤ ⟪x₀, (w₂ : E)⟫ := (hF₂_supp ▸ hKsub₂ hx₀K).2 z hzP
      have hzF₁ : z ∈ F₁ := by
        rw [hF₁_supp, mem_supportFaceSet_iff]
        exact ⟨hzP, fun y hyP ↦ by linarith [(hF₁_supp ▸ hKsub₁ hx₀K).2 y hyP]⟩
      have hzF₂ : z ∈ F₂ := by
        rw [hF₂_supp, mem_supportFaceSet_iff]
        exact ⟨hzP, fun y hyP ↦ by linarith [(hF₂_supp ▸ hKsub₂ hx₀K).2 y hyP]⟩
      have hzK : z ∈ K := hKinter ▸ ⟨hzF₁, hzF₂⟩
      exact mem_singleton_iff.mp (hK_img ▸ ⟨z, hzK, rfl⟩)
  have hv_face : IsFace Q {v} := hv_supp ▸ isFace_supportFaceSet Q (w₁ + w₂)
  have hv_ext : v ∈ Q.extremePoints ℝ := by
    rwa [hQ.isFace_iff_isExtreme (convex_singleton v), isExtreme_singleton] at hv_face
  have hw_li : LinearIndependent ℝ ![w₁, w₂] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hsum : f 0 • u₁ + f 1 • u₂ = 0 := by
      have hcoe := congrArg (Subtype.val : (vectorSpan ℝ G)ᗮ → E) hf
      simpa [Fin.sum_univ_two, w₁, w₂] using hcoe
    have h0 : f 0 = 0 := by
      by_contra hf0
      have hu₁_eq : u₁ = (-(f 1 / f 0)) • u₂ := by
        have h1 : f 0 • u₁ = (-f 1) • u₂ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hsum
        calc u₁ = (f 0)⁻¹ • (f 0 • u₁) := (inv_smul_smul₀ hf0 u₁).symm
          _ = (f 0)⁻¹ • ((-f 1) • u₂) := by rw [h1]
          _ = (-(f 1 / f 0)) • u₂ := by rw [smul_smul]; congr 1; ring
      have habs : |-(f 1 / f 0)| = 1 := by
        have hn := congrArg norm hu₁_eq
        rw [hu₁_norm, norm_smul, Real.norm_eq_abs, hu₂_norm, mul_one] at hn
        exact hn.symm
      rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
      · rw [hpos, one_smul] at hu₁_eq
        exact hFne (by rw [hF₁_supp, hF₂_supp, hu₁_eq])
      · rw [hneg, neg_one_smul] at hu₁_eq
        have hall : ∀ y ∈ P, ⟪y - x₀, u₂⟫ = 0 := fun y hyP ↦ by
          have hle1 : ⟪y, -u₂⟫ ≤ ⟪x₀, -u₂⟫ := hu₁_eq ▸ (hF₁_supp ▸ hKsub₁ hx₀K).2 y hyP
          have hle2 : ⟪y, u₂⟫ ≤ ⟪x₀, u₂⟫ := (hF₂_supp ▸ hKsub₂ hx₀K).2 y hyP
          rw [inner_neg_right, inner_neg_right] at hle1
          rw [inner_sub_left]; linarith
        have horth : u₂ ∈ (vectorSpan ℝ P)ᗮ := by
          rw [Submodule.mem_orthogonal]; intro z hz
          rw [vectorSpan_def] at hz
          refine Submodule.span_induction (p := fun z _ ↦ ⟪z, u₂⟫ = 0) ?_ (by simp)
            (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
            (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hz
          rintro _ ⟨a, ha, b, hb, rfl⟩
          change ⟪a - b, u₂⟫ = 0
          rw [show a - b = (a - x₀) - (b - x₀) by abel, inner_sub_left, hall a ha, hall b hb,
            sub_self]
        rw [vectorSpan_eq_top_of_nonempty_interior_aux hPint, Submodule.top_orthogonal_eq_bot]
          at horth
        have hu₂0 : u₂ = 0 := horth
        rw [hu₂0, norm_zero] at hu₂_norm
        norm_num at hu₂_norm
    have h1 : f 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hsum
      rcases smul_eq_zero.mp hsum with h | h
      · exact h
      · rw [h, norm_zero] at hu₂_norm; norm_num at hu₂_norm
    intro i; fin_cases i <;> assumption
  let b₂ : Module.Basis (Fin 2) ℝ (vectorSpan ℝ G)ᗮ :=
    Module.Basis.mk hw_li (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin, hW])).ge
  have hb0 : b₂ 0 = w₁ := by simp [b₂]
  have hb1 : b₂ 1 = w₂ := by simp [b₂]
  have hnc_eq : normalCone Q {v} = {w | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • w₁ + b • w₂} := by
    ext w
    rw [mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr
      (show v ∈ Q from ⟨x₀, hK.isFace.subset hx₀K, rfl⟩))]
    simp only [mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    constructor
    · intro hw
      let a : ℝ := b₂.repr w 0
      let b : ℝ := b₂.repr w 1
      have hw_eq : w = a • w₁ + b • w₂ := by
        conv_lhs => rw [← b₂.sum_repr w, Fin.sum_univ_two, hb0, hb1]
      have ha : 0 ≤ a := by
        have hnot : ¬ F₂ ⊆ F₁ := fun hsub ↦ hKF₂.ne (by rw [hKinter, Set.inter_eq_right.mpr hsub])
        obtain ⟨y₂, hy₂F₂, hy₂nF₁⟩ := Set.not_subset.mp hnot
        have hlt : ⟪y₂, u₁⟫ < ⟪x₀, u₁⟫ := by
          refine lt_of_le_of_ne ((hF₁_supp ▸ hKsub₁ hx₀K).2 y₂ (hF₂.isFace.subset hy₂F₂)) fun heq ↦
            hy₂nF₁ ?_
          rw [hF₁_supp, mem_supportFaceSet_iff]
          exact ⟨hF₂.isFace.subset hy₂F₂, fun z hzP ↦ heq.symm ▸ (hF₁_supp ▸ hKsub₁ hx₀K).2 z hzP⟩
        have heq2 : ⟪y₂, u₂⟫ = ⟪x₀, u₂⟫ :=
          le_antisymm ((hF₂_supp ▸ hKsub₂ hx₀K).2 y₂ (hF₂.isFace.subset hy₂F₂))
            ((hF₂_supp ▸ hy₂F₂).2 x₀ (hK.isFace.subset hx₀K))
        have hle := hw (π y₂) (Set.mem_image_of_mem π (hF₂.isFace.subset hy₂F₂))
        rw [hw_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, inner_subfacetProj_left,
          inner_subfacetProj_left, inner_subfacetProj_left, inner_subfacetProj_left] at hle
        change a * ⟪y₂, u₁⟫ + b * ⟪y₂, u₂⟫ ≤ a * ⟪x₀, u₁⟫ + b * ⟪x₀, u₂⟫ at hle
        rw [heq2] at hle
        nlinarith
      have hb : 0 ≤ b := by
        have hnot : ¬ F₁ ⊆ F₂ := fun hsub ↦ hKF₁.ne (by rw [hKinter, Set.inter_eq_left.mpr hsub])
        obtain ⟨y₁, hy₁F₁, hy₁nF₂⟩ := Set.not_subset.mp hnot
        have hlt : ⟪y₁, u₂⟫ < ⟪x₀, u₂⟫ := by
          refine lt_of_le_of_ne ((hF₂_supp ▸ hKsub₂ hx₀K).2 y₁ (hF₁.isFace.subset hy₁F₁)) fun heq ↦
            hy₁nF₂ ?_
          rw [hF₂_supp, mem_supportFaceSet_iff]
          exact ⟨hF₁.isFace.subset hy₁F₁, fun z hzP ↦ heq.symm ▸ (hF₂_supp ▸ hKsub₂ hx₀K).2 z hzP⟩
        have heq1 : ⟪y₁, u₁⟫ = ⟪x₀, u₁⟫ :=
          le_antisymm ((hF₁_supp ▸ hKsub₁ hx₀K).2 y₁ (hF₁.isFace.subset hy₁F₁))
            ((hF₁_supp ▸ hy₁F₁).2 x₀ (hK.isFace.subset hx₀K))
        have hle := hw (π y₁) (Set.mem_image_of_mem π (hF₁.isFace.subset hy₁F₁))
        rw [hw_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, inner_subfacetProj_left,
          inner_subfacetProj_left, inner_subfacetProj_left, inner_subfacetProj_left] at hle
        change a * ⟪y₁, u₁⟫ + b * ⟪y₁, u₂⟫ ≤ a * ⟪x₀, u₁⟫ + b * ⟪x₀, u₂⟫ at hle
        rw [heq1] at hle
        nlinarith
      exact ⟨a, b, ha, hb, hw_eq⟩
    · rintro ⟨a, b, ha, hb, rfl⟩ _ ⟨z, hzP, rfl⟩
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, inner_subfacetProj_left,
        inner_subfacetProj_left, inner_subfacetProj_left, inner_subfacetProj_left]
      exact add_le_add (mul_le_mul_of_nonneg_left ((hF₁_supp ▸ hKsub₁ hx₀K).2 z hzP) ha)
        (mul_le_mul_of_nonneg_left ((hF₂_supp ▸ hKsub₂ hx₀K).2 z hzP) hb)
  exact ⟨v, F₁, F₂, w₁, w₂, hv_ext, hK_img, hK_pre, hF₁, hF₂, hFne, hKinter, huniq,
    hw₁_norm, hu₁_mem, hw₂_norm, hu₂_mem, hw_li, hnc_eq⟩

private lemma facet_in_belt_preimage {P G F : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hF : IsFacet P F) (hle : vectorSpan ℝ G ≤ vectorSpan ℝ F) :
    F = P ∩ subfacetProj G ⁻¹' (subfacetProj G '' F) := by
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  have hF_supp : F = supportFaceSet P u :=
    (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem).1
  let w : (vectorSpan ℝ G)ᗮ :=
    ⟨u, (Submodule.orthogonal_le hle) (normalCone_subset_orthogonal_vectorSpan P F hu_mem)⟩
  refine Subset.antisymm (fun x hx ↦ ⟨hF.isFace.subset hx, ⟨x, hx, rfl⟩⟩) ?_
  rintro x ⟨hxP, y, hyF, hxy⟩
  rw [hF_supp, mem_supportFaceSet_iff]
  refine ⟨hxP, fun z hzP ↦ ?_⟩
  have heq : ⟪x, u⟫ = ⟪y, u⟫ := by
    change ⟪x, (w : E)⟫ = ⟪y, (w : E)⟫
    rw [← inner_subfacetProj_left G x w, ← inner_subfacetProj_left G y w, hxy]
  rw [heq]; exact (hF_supp ▸ hyF).2 z hzP

/-- **Belt subfacet vertex bijection and cardinality**: `ℬ = {G' | BeltSubfacet P G G'}` is finite,
has cardinality `2m = (belt P G).ncard` (`2 ≤ m`), bijects onto the extreme points of
`subfacetProj G '' P`, and contains every subfacet of `P` parallel to `G`. -/
theorem beltSubfacet_vertex_structure {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hPsym : PaperLib.Convex.IsCentrallySymmetric P)
    (hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : IsSubfacet P G) :
    let π := subfacetProj G
    let Q := π '' P
    let ℬ : Set (Set E) := {G' : Set E | BeltSubfacet P G G'}
    ℬ.Finite ∧
    (∃ m : ℕ, 2 ≤ m ∧ (belt P G).ncard = 2 * m ∧ ℬ.ncard = 2 * m) ∧
    (∀ v ∈ Q.extremePoints ℝ, ∃! G' ∈ ℬ, π '' G' = {v}) ∧
    (∀ K : Set E, IsSubfacet P K → vectorSpan ℝ K = vectorSpan ℝ G → K ∈ ℬ) := by
  classical
  intro π Q ℬ
  obtain ⟨hQ, hQint⟩ := isPolytope_image_subfacetProj G hP hPint
  have hW : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := hG.finrank_orthogonal_vectorSpan hPint
  have hdimQ : Module.finrank ℝ (vectorSpan ℝ (subfacetProj G '' P)) = 2 := by
    rw [vectorSpan_eq_top_of_nonempty_interior_aux hQint, finrank_top, hW]
  obtain ⟨hbelt_eq, hbij⟩ := belt_eq_and_bijOn_facets_proj hP hPint hFacSym hG
  obtain ⟨m, hm2, hbelt_card⟩ := belt_ncard_even_and_ge_four hP hPint hPsym hFacSym hG
  have hℬ_fin : ℬ.Finite := hP.finite_faces.subset fun G' hG' ↦ (hG'.isSubfacet hP hG).isFace
  have hsurj : ∀ v ∈ Q.extremePoints ℝ, ∃ G' ∈ ℬ, π '' G' = {v} := by
    intro v hv_ext
    have hv_face : IsFace Q {v} := by
      rw [hQ.isFace_iff_isExtreme (convex_singleton v), isExtreme_singleton]; exact hv_ext
    have hv_neQ : ({v} : Set (vectorSpan ℝ G)ᗮ) ≠ Q := fun heq ↦ by
      have h0 : Module.finrank ℝ (vectorSpan ℝ (subfacetProj G '' P)) = 0 := by
        change Module.finrank ℝ (vectorSpan ℝ Q) = 0
        rw [← heq, vectorSpan_singleton, finrank_bot]
      omega
    obtain ⟨e, he_fac, hve_sub⟩ := exists_isFacet_superset hQ hv_face (singleton_nonempty v) hv_neQ
    have hve : v ∈ e := hve_sub rfl
    obtain ⟨F, hF_belt, hFe⟩ := hbij.surjOn he_fac
    dsimp only at hFe
    obtain ⟨hF_fac, G₁, hG₁b, hG₁F⟩ := hF_belt
    let G₂ : Set E := (2 • symmetryCenter F) +ᵥ (-G₁)
    have hG₂b : BeltSubfacet P G G₂ := .step hG₁b hF_fac (hFacSym F hF_fac) hG₁F
    have hG₂F : G₂ ⊆ F := by
      conv_rhs => rw [eq_two_smul_symmetryCenter_vadd_neg (hFacSym F hF_fac)]
      exact vadd_set_mono (neg_subset_neg.mpr hG₁F)
    obtain ⟨v₁, _, _, _, _, hv₁_ext, hG₁_img, -⟩ :=
      subfacet_proj_data hP hPint hG (hG₁b.isSubfacet hP hG) hG₁b.vectorSpan_eq
    obtain ⟨v₂, _, _, _, _, _, hG₂_img, -⟩ :=
      subfacet_proj_data hP hPint hG (hG₂b.isSubfacet hP hG) hG₂b.vectorSpan_eq
    have hv₁_e : v₁ ∈ e := by
      have hsub : π '' G₁ ⊆ π '' F := Set.image_mono hG₁F
      rwa [hG₁_img, hFe, Set.singleton_subset_iff] at hsub
    have hdim_e : Module.finrank ℝ (vectorSpan ℝ e) = 1 := by
      have h1 := he_fac.finrank_vectorSpan
      change Module.finrank ℝ (vectorSpan ℝ e) + 1 =
        Module.finrank ℝ (vectorSpan ℝ (subfacetProj G '' P)) at h1
      omega
    obtain ⟨p₁, p₂, hpne, hpext, hswap₁, hswap₂⟩ :=
      two_extremePoints_of_one_dim_polytope (hQ.of_isFace he_fac.isFace) hdim_e
    have hc_e : π (symmetryCenter F) = symmetryCenter e := by
      refine eq_symmetryCenter_of_reflect_eq he_fac.nonempty
        (hQ.of_isFace he_fac.isFace).isCompact.isBounded ?_
      rw [← hFe]; ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨2 • symmetryCenter F - x,
          two_smul_symmetryCenter_sub_mem (hFacSym F hF_fac) hx,
          by rw [← hxy, map_sub, map_nsmul]⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨π (2 • symmetryCenter F - x),
          ⟨_, two_smul_symmetryCenter_sub_mem (hFacSym F hF_fac) hx, rfl⟩,
          by rw [← hxy, map_sub, map_nsmul, sub_sub_cancel]⟩⟩
    have hv₂_eq : v₂ = 2 • symmetryCenter e - v₁ := by
      obtain ⟨x₁, hx₁⟩ := (hG₁b.isSubfacet hP hG).nonempty
      have hv₁_x₁ : π x₁ = v₁ := mem_singleton_iff.mp (hG₁_img ▸ ⟨x₁, hx₁, rfl⟩)
      have hx₂_mem : 2 • symmetryCenter F - x₁ ∈ G₂ :=
        ⟨-x₁, by simpa using hx₁, by simp only [vadd_eq_add, two_smul]; abel⟩
      have hv₂_x₂ : π (2 • symmetryCenter F - x₁) = v₂ :=
        mem_singleton_iff.mp (hG₂_img ▸ ⟨_, hx₂_mem, rfl⟩)
      rw [← hv₂_x₂, map_sub, map_nsmul, hc_e, hv₁_x₁]
    have hv₁_ext_e : v₁ ∈ e.extremePoints ℝ := by
      rw [he_fac.isFace.extremePoints_eq]; exact ⟨hv₁_ext, hv₁_e⟩
    have hv_ext_e : v ∈ e.extremePoints ℝ := by
      rw [he_fac.isFace.extremePoints_eq]; exact ⟨hv_ext, hve⟩
    rw [hpext] at hv₁_ext_e hv_ext_e
    rcases hv₁_ext_e with rfl | rfl
    · rw [hswap₁] at hv₂_eq
      rcases hv_ext_e with rfl | rfl
      · exact ⟨G₁, hG₁b, hG₁_img⟩
      · exact ⟨G₂, hG₂b, hv₂_eq ▸ hG₂_img⟩
    · rw [hswap₂] at hv₂_eq
      rcases hv_ext_e with rfl | rfl
      · exact ⟨G₂, hG₂b, hv₂_eq ▸ hG₂_img⟩
      · exact ⟨G₁, hG₁b, hG₁_img⟩
  have huniq_v : ∀ v ∈ Q.extremePoints ℝ, ∃! G' ∈ ℬ, π '' G' = {v} := by
    intro v hv
    obtain ⟨G', hG'b, hG'img⟩ := hsurj v hv
    refine ⟨G', ⟨hG'b, hG'img⟩, fun G'' ⟨hG''b, hG''img⟩ ↦ ?_⟩
    obtain ⟨v', _, _, _, _, _, hG'img', hG'pre, -⟩ :=
      subfacet_proj_data hP hPint hG (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
    obtain ⟨v'', _, _, _, _, _, hG''img', hG''pre, -⟩ :=
      subfacet_proj_data hP hPint hG (hG''b.isSubfacet hP hG) hG''b.vectorSpan_eq
    have hv1 : v' = v := singleton_eq_singleton_iff.mp (hG'img'.symm.trans hG'img)
    have hv2 : v'' = v := singleton_eq_singleton_iff.mp (hG''img'.symm.trans hG''img)
    rw [hG''pre, hG'pre, hv1, hv2]
  have hall_K : ∀ K : Set E, IsSubfacet P K → vectorSpan ℝ K = vectorSpan ℝ G → K ∈ ℬ := by
    intro K hK hspan
    obtain ⟨v, _, _, _, _, hv_ext, hK_img, hK_pre, -⟩ := subfacet_proj_data hP hPint hG hK hspan
    obtain ⟨G', ⟨hG'b, hG'img⟩, -⟩ := huniq_v v hv_ext
    obtain ⟨v', _, _, _, _, _, hG'img', hG'pre, -⟩ :=
      subfacet_proj_data hP hPint hG (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
    have hv' : v' = v := singleton_eq_singleton_iff.mp (hG'img'.symm.trans hG'img)
    have hKe : K = G' := by rw [hK_pre, hG'pre, hv']
    exact hKe ▸ hG'b
  let Vfin : Finset (vectorSpan ℝ G)ᗮ := hQ.extremePoints_finite.toFinset
  let Efin : Finset (Set (vectorSpan ℝ G)ᗮ) := hQ.finite_facets.toFinset
  have hdeg_e : ∀ e ∈ Efin, (Vfin.filter (fun v ↦ v ∈ e)).card = 2 := by
    intro e he
    have he_fac : IsFacet Q e := (Set.Finite.mem_toFinset _).mp he
    have hdim_e : Module.finrank ℝ (vectorSpan ℝ e) = 1 := by
      have h1 := he_fac.finrank_vectorSpan
      change Module.finrank ℝ (vectorSpan ℝ e) + 1 =
        Module.finrank ℝ (vectorSpan ℝ (subfacetProj G '' P)) at h1
      omega
    obtain ⟨p₁, p₂, hpne, hpext, -⟩ :=
      two_extremePoints_of_one_dim_polytope (hQ.of_isFace he_fac.isFace) hdim_e
    have hfilt : Vfin.filter (fun v ↦ v ∈ e) = {p₁, p₂} := by
      ext v
      simp only [Vfin, Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
        Finset.mem_singleton]
      have hmem : v ∈ e.extremePoints ℝ ↔ v ∈ Q.extremePoints ℝ ∧ v ∈ e := by
        rw [he_fac.isFace.extremePoints_eq]; rfl
      rw [← hmem, hpext]; rfl
    rw [hfilt, Finset.card_pair hpne]
  have hdeg_v : ∀ v ∈ Vfin, (Efin.filter (fun e ↦ v ∈ e)).card = 2 := by
    intro v hv
    have hv_ext : v ∈ Q.extremePoints ℝ := (Set.Finite.mem_toFinset _).mp hv
    obtain ⟨G', ⟨hG'b, hG'img⟩, -⟩ := huniq_v v hv_ext
    obtain ⟨v', F₁, F₂, _, _, _, hG'img', _, hF₁, hF₂, hFne, hKinter, huniqF, -⟩ :=
      subfacet_proj_data hP hPint hG (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
    have hv' : v' = v := singleton_eq_singleton_iff.mp (hG'img'.symm.trans hG'img)
    have hF₁_belt : F₁ ∈ belt P G := ⟨hF₁, G', hG'b, hKinter ▸ Set.inter_subset_left⟩
    have hF₂_belt : F₂ ∈ belt P G := ⟨hF₂, G', hG'b, hKinter ▸ Set.inter_subset_right⟩
    have he₁_fac : IsFacet Q (π '' F₁) := hbij.mapsTo hF₁_belt
    have he₂_fac : IsFacet Q (π '' F₂) := hbij.mapsTo hF₂_belt
    have hene : π '' F₁ ≠ π '' F₂ := fun heq ↦ hFne (hbij.injOn hF₁_belt hF₂_belt heq)
    have hfilt : Efin.filter (fun e ↦ v ∈ e) = {π '' F₁, π '' F₂} := by
      ext e
      simp only [Efin, Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨he_fac, hve⟩
        obtain ⟨F, hF_belt, hFe⟩ := hbij.surjOn he_fac
        dsimp only at hFe
        have hF_fac : IsFacet P F := hF_belt.1
        have hFle : vectorSpan ℝ G ≤ vectorSpan ℝ F := (hbelt_eq ▸ hF_belt).2
        have hFpre := facet_in_belt_preimage hP hPint hF_fac hFle
        have hG'F : G' ⊆ F := fun x hx ↦ by
          rw [hFpre]
          refine ⟨(hG'b.isSubfacet hP hG).isFace.subset hx, ?_⟩
          change π x ∈ π '' F
          rw [hFe]
          have hpx : π x = v := mem_singleton_iff.mp (hG'img ▸ ⟨x, hx, rfl⟩)
          exact hpx ▸ hve
        rcases huniqF F hF_fac hG'F with rfl | rfl
        · exact Or.inl hFe.symm
        · exact Or.inr hFe.symm
      · rintro (rfl | rfl)
        · refine ⟨he₁_fac, ?_⟩
          have hsub : π '' G' ⊆ π '' F₁ := Set.image_mono (hKinter ▸ Set.inter_subset_left)
          rwa [hG'img, Set.singleton_subset_iff] at hsub
        · refine ⟨he₂_fac, ?_⟩
          have hsub : π '' G' ⊆ π '' F₂ := Set.image_mono (hKinter ▸ Set.inter_subset_right)
          rwa [hG'img, Set.singleton_subset_iff] at hsub
    rw [hfilt, Finset.card_pair hene]
  have hdouble : ∑ v ∈ Vfin, (Efin.filter (fun e ↦ v ∈ e)).card =
      ∑ e ∈ Efin, (Vfin.filter (fun v ↦ v ∈ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hVE_card : Vfin.card = Efin.card := by
    have hL : ∑ v ∈ Vfin, (Efin.filter (fun e ↦ v ∈ e)).card = Vfin.card * 2 := by
      rw [Finset.sum_congr rfl hdeg_v, Finset.sum_const, smul_eq_mul]
    have hR : ∑ e ∈ Efin, (Vfin.filter (fun v ↦ v ∈ e)).card = Efin.card * 2 := by
      rw [Finset.sum_congr rfl hdeg_e, Finset.sum_const, smul_eq_mul]
    omega
  have hE_eq_belt : Efin.card = (belt P G).ncard := by
    have h1 : Efin.card = {e : Set (vectorSpan ℝ G)ᗮ | IsFacet Q e}.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hQ.finite_facets]
    rw [h1]
    exact (Set.ncard_congr (fun F _ ↦ π '' F) (fun _ h ↦ hbij.mapsTo h)
      (fun _ _ h₁ h₂ hEq ↦ hbij.injOn h₁ h₂ hEq)
      (fun e he ↦ let ⟨F, hF, hFe⟩ := hbij.surjOn he; ⟨F, hF, hFe⟩)).symm
  have hℬ_card : ℬ.ncard = Vfin.card := by
    have hV_ncard : Vfin.card = (Q.extremePoints ℝ).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hQ.extremePoints_finite]
    rw [hV_ncard]
    let f : ∀ G' ∈ ℬ, (vectorSpan ℝ G)ᗮ := fun G' hG' ↦
      (subfacet_proj_data hP hPint hG (hG'.isSubfacet hP hG) hG'.vectorSpan_eq).choose
    have hf_spec : ∀ G' (hG' : G' ∈ ℬ), f G' hG' ∈ Q.extremePoints ℝ ∧
        π '' G' = {f G' hG'} := fun G' hG' ↦ by
      have hs :=
        (subfacet_proj_data hP hPint hG (hG'.isSubfacet hP hG) hG'.vectorSpan_eq).choose_spec
      obtain ⟨_, _, _, _, hv_ext, himg, -⟩ := hs
      exact ⟨hv_ext, himg⟩
    exact Set.ncard_congr f (fun G' hG' ↦ (hf_spec G' hG').1)
      (fun G₁ G₂ h₁ h₂ hEq ↦ (huniq_v (f G₁ h₁) (hf_spec G₁ h₁).1).unique
        ⟨h₁, (hf_spec G₁ h₁).2⟩ ⟨h₂, hEq ▸ (hf_spec G₂ h₂).2⟩)
      (fun v hv ↦ by
        obtain ⟨G', ⟨hG'b, hG'img⟩, -⟩ := huniq_v v hv
        exact ⟨G', hG'b, singleton_eq_singleton_iff.mp ((hf_spec G' hG'b).2.symm.trans hG'img)⟩)
  exact ⟨hℬ_fin, ⟨m, hm2, hbelt_card, by rw [hℬ_card, hVE_card, hE_eq_belt, hbelt_card]⟩,
    huniq_v, hall_K⟩

theorem normalCone_extremePoints_cover {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Q : Set W} (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    (⋃ v ∈ Q.extremePoints ℝ, normalCone Q {v}) = Set.univ := by
  ext w
  simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
  let F := supportFaceSet Q w
  have hF_ne : F.Nonempty := supportFaceSet_nonempty hQ.isCompact hQne w
  have hF_poly : IsPolytope F := hQ.of_isFace (isFace_supportFaceSet Q w)
  have hF_ext_ne : (F.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hFe : F = ∅ := by rw [hF_poly.convexHull_extremePoints, hemp, convexHull_empty]
    exact hF_ne.ne_empty hFe
  obtain ⟨v, hvF⟩ := hF_ext_ne
  rw [(isFace_supportFaceSet Q w).extremePoints_eq] at hvF
  exact ⟨v, hvF.1, Set.singleton_subset_iff.mpr hvF.2⟩

theorem normalCone_inter_subset_orth {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Q : Set W} {v₁ v₂ : W} (hv₁ : v₁ ∈ Q) (hv₂ : v₂ ∈ Q) :
    normalCone Q {v₁} ∩ normalCone Q {v₂} ⊆ {w : W | ⟪w, v₁ - v₂⟫ = 0} := by
  rintro w ⟨hw₁, hw₂⟩
  have h1 : ⟪v₂, w⟫ ≤ ⟪v₁, w⟫ := (hw₁ rfl).2 v₂ hv₂
  have h2 : ⟪v₁, w⟫ ≤ ⟪v₂, w⟫ := (hw₂ rfl).2 v₁ hv₁
  change ⟪w, v₁ - v₂⟫ = 0
  rw [inner_sub_right, real_inner_comm v₁ w, real_inner_comm v₂ w]
  linarith

private lemma slice_subspace_decomposition (G : Set E) (x : E) :
    x - (subfacetProj G x : E) ∈ vectorSpan ℝ G := by
  have h1 : x - (vectorSpan ℝ G)ᗮ.starProjection x ∈ (vectorSpan ℝ G)ᗮᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  rwa [Submodule.orthogonal_orthogonal] at h1

private lemma subfacetProj_coe_vectorSpan (G : Set E) (z : vectorSpan ℝ G) :
    subfacetProj G (z : E) = 0 := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_subfacetProj_left, inner_zero_left]
  exact (Submodule.mem_orthogonal (vectorSpan ℝ G) (u : E)).mp u.2 (z : E) z.2

private lemma subfacetProj_add_orthogonal_vectorSpan (G : Set E)
    (y : (vectorSpan ℝ G)ᗮ) (z : vectorSpan ℝ G) :
    subfacetProj G ((y : E) + (z : E)) = y := by
  rw [map_add, subfacetProj_coe_orthogonal, subfacetProj_coe_vectorSpan, add_zero]

/-- Uniform `(d - 2)`-dimensional Haar volume of belt subfacet relative interiors along
`vectorSpan ℝ G`. -/
theorem slice_intrinsicInterior_properties {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hG : IsSubfacet P G)
    [MeasurableSpace (vectorSpan ℝ G)] [BorelSpace (vectorSpan ℝ G)]
    (μL : Measure (vectorSpan ℝ G)) [Measure.IsAddHaarMeasure μL] :
    ∃ volG : ℝ, 0 < volG ∧
      ∀ (G' : Set E) (_hG' : BeltSubfacet P G G') (v' : (vectorSpan ℝ G)ᗮ),
        subfacetProj G '' G' = {v'} → ∀ (t : E) (y : (vectorSpan ℝ G)ᗮ),
          let S : Set (vectorSpan ℝ G) :=
            {z : vectorSpan ℝ G | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'}
          IsOpen S ∧ μL S < ⊤ ∧
            (y = subfacetProj G t + v' → μL S = ENNReal.ofReal volG) ∧
            (y ≠ subfacetProj G t + v' → μL S = 0) := by
  let L := vectorSpan ℝ G
  let π := subfacetProj G
  obtain ⟨vG, _, _, _, _, _, hG_img, -⟩ := subfacet_proj_data hP hPint hG hG rfl
  let ψ : L →ᵃⁱ[ℝ] E :=
    { toFun := fun z ↦ (vG : E) + (z : E)
      linear := L.subtypeₗᵢ
      map_vadd' := fun p v ↦ by
        change (vG : E) + ((v + p : L) : E) = (v : E) + ((vG : E) + (p : E))
        rw [Submodule.coe_add]; abel
      norm_map := fun _ ↦ rfl }
  let G₀ : Set L := ψ ⁻¹' G
  have hG₀_img : ψ '' G₀ = G := by
    ext x
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz, fun hxG ↦ ?_⟩
    have hpx : π x = vG := mem_singleton_iff.mp (hG_img ▸ ⟨x, hxG, rfl⟩)
    let z : L := ⟨x - (vG : E), hpx ▸ slice_subspace_decomposition G x⟩
    refine ⟨z, ?_, ?_⟩
    · change (vG : E) + (x - (vG : E)) ∈ G; simpa using hxG
    · change (vG : E) + (x - (vG : E)) = x; abel
  have hG₀_cpt : IsCompact G₀ := by
    have hclosed : IsClosed G₀ :=
      (hG.isPolytope hP).isCompact.isClosed.preimage ψ.continuous
    obtain ⟨R, hR⟩ := (hG.isPolytope hP).isCompact.isBounded.subset_closedBall (vG : E)
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : L) R) hclosed fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖ψ z - (vG : E)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hR hz
    change ‖(vG : E) + (z : E) - (vG : E)‖ ≤ R at h1
    simpa [add_sub_cancel_left] using h1
  have hG₀_ne : G₀.Nonempty := by
    obtain ⟨x, hx⟩ := hG.nonempty
    obtain ⟨z, hz, _⟩ := (hG₀_img ▸ hx : x ∈ ψ '' G₀)
    exact ⟨z, hz⟩
  have hmap_span : (vectorSpan ℝ G₀).map L.subtype = vectorSpan ℝ G := by
    have himgψ : ψ.toAffineMap '' G₀ = G := hG₀_img
    rw [← direction_affineSpan, ← direction_affineSpan, ← himgψ, ← AffineSubspace.map_span,
      AffineSubspace.map_direction]
    rfl
  have hfin_G₀ : Module.finrank ℝ (vectorSpan ℝ G₀) = Module.finrank ℝ L := by
    rw [← Submodule.finrank_map_subtype_eq L (vectorSpan ℝ G₀), hmap_span]
  have haff_top : affineSpan ℝ G₀ = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (hG₀_ne.mono (subset_affineSpan ℝ G₀))).mp
        (by rw [direction_affineSpan]; exact Submodule.eq_top_of_finrank_eq hfin_G₀)
  have hri_G₀ : intrinsicInterior ℝ G₀ = interior G₀ := by
    ext z
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
    simp [haff_top]
  have hri_G : intrinsicInterior ℝ G = ψ '' interior G₀ := by
    rw [← hG₀_img, AffineIsometry.intrinsicInterior_image, hri_G₀]
  have hint_G₀_ne : (interior G₀).Nonempty := by
    obtain ⟨x, hx⟩ := hG.nonempty.intrinsicInterior (hG.isPolytope hP).convex
    rw [hri_G] at hx
    obtain ⟨z, hz, _⟩ := hx
    exact ⟨z, hz⟩
  have hvol_pos : 0 < μL (interior G₀) := isOpen_interior.measure_pos μL hint_G₀_ne
  have hvol_lt_top : μL (interior G₀) < ⊤ :=
    (measure_mono interior_subset).trans_lt hG₀_cpt.measure_lt_top
  refine ⟨(μL (interior G₀)).toReal, ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne, ?_⟩
  intro G' hG' v' hG'_img t y
  dsimp only
  by_cases hy : y = π t + v'
  · obtain ⟨c, hceq | hceq⟩ := hG'.exists_vadd_eq
    · let cL : L := ⟨c - (π c : E), slice_subspace_decomposition G c⟩
      let tL : L := ⟨t - (π t : E), slice_subspace_decomposition G t⟩
      have hv'_eq : v' = π c + vG := by
        obtain ⟨x, hxG⟩ := hG.nonempty
        have hpx : π x = vG := mem_singleton_iff.mp (hG_img ▸ ⟨x, hxG, rfl⟩)
        have hpcx : π (c + x) = v' :=
          mem_singleton_iff.mp (hG'_img ▸ ⟨c + x, hceq ▸ vadd_mem_vadd_set hxG, rfl⟩)
        rw [← hpcx, map_add, hpx]
      have hri_eq : t +ᵥ intrinsicInterior ℝ G' = (t + c) +ᵥ intrinsicInterior ℝ G := by
        have h1 : intrinsicInterior ℝ (c +ᵥ G) = c +ᵥ intrinsicInterior ℝ G := by
          have h := (AffineIsometryEquiv.constVAdd ℝ E c).toAffineIsometry.intrinsicInterior_image G
          have himg (S : Set E) : (AffineIsometryEquiv.constVAdd ℝ E c).toAffineIsometry '' S =
              c +ᵥ S := by ext x; rfl
          rwa [himg G, himg (intrinsicInterior ℝ G)] at h
        rw [hceq, h1, vadd_vadd]
      have hS_eq : {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'} =
          (tL + cL) +ᵥ interior G₀ := by
        have hdecomp_t : (π t : E) + (tL : E) = t := by dsimp [tL]; abel
        have hdecomp_c : (π c : E) + (cL : E) = c := by dsimp [cL]; abel
        have htc : t + c = ((π t : E) + (tL : E)) + ((π c : E) + (cL : E)) := by
          rw [hdecomp_t, hdecomp_c]
        have hy_coe : (y : E) = (π t : E) + (π c : E) + (vG : E) := by
          rw [hy, hv'_eq, Submodule.coe_add, Submodule.coe_add]; abel
        have hshift (z : L) :
            -(t + c) + ((y : E) + (z : E)) = (vG : E) + ((-(tL + cL) + z : L) : E) := by
          rw [htc, hy_coe, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_add]
          abel
        ext z
        simp only [Set.mem_ofPred_eq, hri_eq, hri_G, Set.mem_vadd_set_iff_neg_vadd_mem,
          Set.mem_image, vadd_eq_add, hshift z]
        constructor
        · rintro ⟨w, hw, hweq⟩
          have hzw : w = -(tL + cL) + z := Subtype.ext (add_left_cancel hweq)
          rwa [← hzw]
        · intro hz
          exact ⟨-(tL + cL) + z, hz, rfl⟩
      rw [hS_eq]
      refine ⟨isOpen_interior.vadd (tL + cL), ?_, fun _ ↦ ?_, fun hne ↦ (hne hy).elim⟩
      · rw [measure_vadd]; exact hvol_lt_top
      · rw [measure_vadd, ENNReal.ofReal_toReal hvol_lt_top.ne]
    · let cL : L := ⟨c - (π c : E), slice_subspace_decomposition G c⟩
      let tL : L := ⟨t - (π t : E), slice_subspace_decomposition G t⟩
      have hv'_eq : v' = π c - vG := by
        obtain ⟨x, hxG⟩ := hG.nonempty
        have hpx : π x = vG := mem_singleton_iff.mp (hG_img ▸ ⟨x, hxG, rfl⟩)
        have hpcx : π (c + (-x)) = v' :=
          mem_singleton_iff.mp (hG'_img ▸ ⟨c + (-x),
            hceq ▸ vadd_mem_vadd_set (Set.neg_mem_neg.mpr hxG), rfl⟩)
        rw [← hpcx, map_add, map_neg, hpx, sub_eq_add_neg]
      have hri_eq : t +ᵥ intrinsicInterior ℝ G' = (t + c) +ᵥ (-(intrinsicInterior ℝ G)) := by
        have hneg : intrinsicInterior ℝ (-G) = -(intrinsicInterior ℝ G) := by
          have h :=
            (LinearIsometryEquiv.neg (R := ℝ)
              (E := E)).toLinearIsometry.toAffineIsometry.intrinsicInterior_image G
          simpa [Set.image_neg_eq_neg] using h
        have h1 : intrinsicInterior ℝ (c +ᵥ (-G)) = c +ᵥ (-(intrinsicInterior ℝ G)) := by
          have h :=
            (AffineIsometryEquiv.constVAdd ℝ E c).toAffineIsometry.intrinsicInterior_image (-G)
          have himg (S : Set E) : (AffineIsometryEquiv.constVAdd ℝ E c).toAffineIsometry '' S =
              c +ᵥ S := by ext x; rfl
          rwa [himg (-G), himg (intrinsicInterior ℝ (-G)), hneg] at h
        rw [hceq, h1, vadd_vadd]
      have hS_eq : {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'} =
          (tL + cL) +ᵥ (-(interior G₀)) := by
        have hdecomp_t : (π t : E) + (tL : E) = t := by dsimp [tL]; abel
        have hdecomp_c : (π c : E) + (cL : E) = c := by dsimp [cL]; abel
        have htc : t + c = ((π t : E) + (tL : E)) + ((π c : E) + (cL : E)) := by
          rw [hdecomp_t, hdecomp_c]
        have hy_coe : (y : E) = (π t : E) + (π c : E) - (vG : E) := by
          rw [hy, hv'_eq, Submodule.coe_add, Submodule.coe_sub]; abel
        have hshift (z : L) :
            -(-(t + c) + ((y : E) + (z : E))) = (vG : E) + ((-(-(tL + cL) + z) : L) : E) := by
          rw [htc, hy_coe, Submodule.coe_neg, Submodule.coe_add,
            Submodule.coe_neg, Submodule.coe_add]
          abel
        ext z
        simp only [Set.mem_ofPred_eq, hri_eq, hri_G, Set.mem_vadd_set_iff_neg_vadd_mem,
          Set.mem_neg, Set.mem_image, vadd_eq_add, hshift z]
        constructor
        · rintro ⟨w, hw, hweq⟩
          have hzw : w = -(-(tL + cL) + z) := Subtype.ext (add_left_cancel hweq)
          rwa [← hzw]
        · intro hz
          exact ⟨-(-(tL + cL) + z), hz, rfl⟩
      have hneg_meas : μL (-(interior G₀)) = μL (interior G₀) := by
        have hsmul : -(interior G₀) = (-1 : ℝ) • interior G₀ := by
          ext z; simp
        rw [hsmul, Measure.addHaar_smul μL (-1 : ℝ) (interior G₀)]
        simp
      rw [hS_eq]
      refine ⟨isOpen_interior.neg.vadd (tL + cL), ?_, fun _ ↦ ?_, fun hne ↦ (hne hy).elim⟩
      · rw [measure_vadd, hneg_meas]; exact hvol_lt_top
      · rw [measure_vadd, hneg_meas, ENNReal.ofReal_toReal hvol_lt_top.ne]
  · have hemp : {z : L | (y : E) + (z : E) ∈ t +ᵥ intrinsicInterior ℝ G'} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      obtain ⟨p, hp, htp⟩ := hz
      have htp' : t + p = (y : E) + (z : E) := htp
      have hpG' : p ∈ G' := intrinsicInterior_subset hp
      have hp_img : π p = v' := mem_singleton_iff.mp (hG'_img ▸ ⟨p, hpG', rfl⟩)
      have hpy : π ((y : E) + (z : E)) = y := subfacetProj_add_orthogonal_vectorSpan G y z
      have hptp : π (t + p) = π t + v' := by rw [map_add, hp_img]
      exact hy (by rw [← hpy, ← htp', hptp])
    rw [hemp]
    exact ⟨isOpen_empty, by simp, fun heq ↦ (hy heq).elim, fun _ ↦ by simp⟩

end BeltGeometry

end PaperLib.Geometry.Convex.Parallelohedron
