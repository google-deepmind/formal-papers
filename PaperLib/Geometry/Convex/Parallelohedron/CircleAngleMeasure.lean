/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Two-Dimensional Circle Angle Measure and Polar-Wedge Duality

This module develops the canonical angle measure on the unit circle of a two-dimensional real
inner product space `W`:

1. **Unit-circle parametrization (`circleParam`)**: maps `α ∈ ℝ` to
   `cos α • b 0 + sin α • b 1` using the canonical orthonormal basis of `W`, with continuity,
   unit norm, `2π`-periodicity, inner-product formula, and surjectivity onto the unit sphere.
2. **Circle angle measure (`circleAngleMeasure`)**: pushforward of Lebesgue measure on `[0, 2π)`
   along `circleParam`, which is a finite measure of total mass `2π`, assigns measure `0` to
   lines (`circleAngleMeasure_orth_eq_zero`), and assigns measure `π` to open and closed
   half-planes (`circleAngleMeasure_halfspace_lt`, `circleAngleMeasure_halfspace_le`).
3. **Polar-wedge identity (`circleAngleMeasure_dual_cone`)**: for linearly independent unit
   vectors `u₁, u₂ ∈ W`, the positive cone `cone{u₁, u₂}` has angle measure `δ ∈ (0, π)`, while
   both the open and closed dual inward sectors have angle measure `π - δ`.

## Main declarations

- `PaperLib.Geometry.Convex.Parallelohedron.circleParam`
- `PaperLib.Geometry.Convex.Parallelohedron.circleAngleMeasure`
- `PaperLib.Geometry.Convex.Parallelohedron.circleAngleMeasure_orth_eq_zero`
- `PaperLib.Geometry.Convex.Parallelohedron.circleAngleMeasure_halfspace_lt`
- `PaperLib.Geometry.Convex.Parallelohedron.circleAngleMeasure_halfspace_le`
- `PaperLib.Geometry.Convex.Parallelohedron.circleAngleMeasure_dual_cone`

## References

- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121, Theorem 3.
- P. M. Gruber, *Convex and Discrete Geometry*, Springer, 2007, Chapter 32.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

section CircleAngleMeasure

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Unit-circle parametrization of a two-dimensional real inner product space `W` using its
canonical orthonormal basis. -/
@[expose] noncomputable def circleParam (hW : Module.finrank ℝ W = 2) (α : ℝ) : W :=
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  Real.cos α • b 0 + Real.sin α • b 1

/-- The unit-circle parametrization `circleParam hW` is continuous. -/
@[fun_prop] theorem continuous_circleParam (hW : Module.finrank ℝ W = 2) :
    Continuous (circleParam hW) := by
  unfold circleParam
  fun_prop

/-- Inner product of two points on the unit circle parametrized by `circleParam`. -/
theorem inner_circleParam (hW : Module.finrank ℝ W = 2) (α β : ℝ) :
    ⟪circleParam hW α, circleParam hW β⟫ = Real.cos (α - β) := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  have hb00 : ⟪b 0, b 0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.left 0, one_pow]
  have hb11 : ⟪b 1, b 1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.left 1, one_pow]
  have hb01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.right (by decide)
  have hb10 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.right (by decide)
  dsimp only [circleParam]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, hb00, hb11, hb01, hb10, Real.cos_sub]
  ring

/-- Every value of `circleParam hW` has unit norm. -/
@[simp] theorem norm_circleParam (hW : Module.finrank ℝ W = 2) (α : ℝ) :
    ‖circleParam hW α‖ = 1 := by
  have hsq : ‖circleParam hW α‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_circleParam, sub_self, Real.cos_zero]
  nlinarith [norm_nonneg (circleParam hW α)]

/-- The unit-circle parametrization `circleParam hW` is `2π`-periodic. -/
@[simp] theorem circleParam_add_two_pi (hW : Module.finrank ℝ W = 2) (α : ℝ) :
    circleParam hW (α + 2 * Real.pi) = circleParam hW α := by
  simp only [circleParam, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Every unit vector in a two-dimensional real inner product space lies in the image of
`circleParam hW` on `[0, 2π)`. -/
theorem exists_circleParam_eq_of_norm_eq_one (hW : Module.finrank ℝ W = 2)
    {u : W} (hu : ‖u‖ = 1) :
    ∃ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi), circleParam hW α = u := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  have hrepr : u = ⟪u, b 0⟫ • b 0 + ⟪u, b 1⟫ • b 1 := by
    simpa [Fin.sum_univ_two, real_inner_comm] using (b.sum_repr' u).symm
  let x : ℝ := ⟪u, b 0⟫
  let y : ℝ := ⟪u, b 1⟫
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply, real_inner_comm, x, y]
    rw [hu, one_pow] at hsq
    exact hsq.symm
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  let β : ℝ := Real.arccos x
  have hβ0 : 0 ≤ β := Real.arccos_nonneg x
  have hβπ : β ≤ Real.pi := Real.arccos_le_pi x
  have hcosβ : Real.cos β = x := Real.cos_arccos hx1 hx2
  have hsinβ : Real.sin β = |y| := by
    have h1mx : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [Real.sin_arccos, h1mx, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · refine ⟨β, ⟨hβ0, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [hrepr]
    dsimp only [circleParam]
    rw [hcosβ, hsinβ, abs_of_nonneg hy]
  · push Not at hy
    have hβ_pos : 0 < β := by
      refine lt_of_le_of_ne hβ0 fun h0 ↦ ?_
      have hx_eq : x = 1 := by rw [← hcosβ, ← h0, Real.cos_zero]
      nlinarith
    refine ⟨2 * Real.pi - β, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hrepr]
    dsimp only [circleParam]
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
    dsimp only [e₁, circleParam]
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
  · dsimp only [e₀]; rw [inner_circleParam, add_sub_cancel_left]
  · dsimp only [e₁]
    have hrew : α₀ + t - (α₀ + Real.pi / 2) = t - Real.pi / 2 := by ring
    rw [inner_circleParam, hrew, Real.cos_sub_pi_div_two]

/-- Pushforward of Lebesgue measure on `[0, 2π)` to the unit circle in a 2D inner product space. -/
@[expose] noncomputable def circleAngleMeasure [MeasurableSpace W]
    (hW : Module.finrank ℝ W = 2) : Measure W :=
  (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))).map (circleParam hW)

/-- The total mass of `circleAngleMeasure hW` is `2π`. -/
@[simp] theorem circleAngleMeasure_univ [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) :
    circleAngleMeasure hW Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [circleAngleMeasure, Measure.map_apply (continuous_circleParam hW).measurable .univ,
    Set.preimage_univ, Measure.restrict_apply .univ, Set.univ_inter, Real.volume_Ico, sub_zero]

/-- `circleAngleMeasure hW` is a finite measure. -/
instance instIsFiniteMeasureCircleAngleMeasure [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) : IsFiniteMeasure (circleAngleMeasure hW) :=
  ⟨by rw [circleAngleMeasure_univ hW]; exact ENNReal.ofReal_lt_top⟩

private lemma volume_inter_Ico_periodic_shift {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_per : ∀ t : ℝ, t + 2 * Real.pi ∈ S ↔ t ∈ S)
    {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    volume (S ∩ Set.Ico (0 : ℝ) (2 * Real.pi)) =
      volume (S ∩ Set.Ico α₀ (α₀ + 2 * Real.pi)) := by
  obtain ⟨hα0, hα2π⟩ := hα₀
  have hsplit1 : Set.Ico (0 : ℝ) (2 * Real.pi) = Set.Ico 0 α₀ ∪ Set.Ico α₀ (2 * Real.pi) :=
    (Set.Ico_union_Ico_eq_Ico hα0 hα2π).symm
  have hsplit2 : Set.Ico α₀ (α₀ + 2 * Real.pi) =
      Set.Ico α₀ (2 * Real.pi) ∪ Set.Ico (2 * Real.pi) (α₀ + 2 * Real.pi) :=
    (Set.Ico_union_Ico_eq_Ico hα2π (by linarith)).symm
  have hdisj1 : Disjoint (S ∩ Set.Ico 0 α₀) (S ∩ Set.Ico α₀ (2 * Real.pi)) := by
    rw [Set.disjoint_left]; rintro t ⟨_, _, ht1⟩ ⟨_, ht2, _⟩; exact not_lt.mpr ht2 ht1
  have hdisj2 : Disjoint (S ∩ Set.Ico α₀ (2 * Real.pi))
      (S ∩ Set.Ico (2 * Real.pi) (α₀ + 2 * Real.pi)) := by
    rw [Set.disjoint_left]; rintro t ⟨_, _, ht1⟩ ⟨_, ht2, _⟩; exact not_lt.mpr ht2 ht1
  have hshift_tail : S ∩ Set.Ico (2 * Real.pi) (α₀ + 2 * Real.pi) =
      (2 * Real.pi) +ᵥ (S ∩ Set.Ico 0 α₀) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    have hper' : -(2 * Real.pi) + t ∈ S ↔ t ∈ S := by
      simpa using (hS_per (-(2 * Real.pi) + t)).symm
    rw [hper']
    exact ⟨fun ⟨hS, h1, h2⟩ ↦ ⟨hS, by linarith, by linarith⟩,
      fun ⟨hS, h1, h2⟩ ↦ ⟨hS, by linarith, by linarith⟩⟩
  rw [hsplit1, hsplit2, Set.inter_union_distrib_left, Set.inter_union_distrib_left,
    measure_union hdisj1 (hS_meas.inter measurableSet_Ico),
    measure_union hdisj2 (hS_meas.inter measurableSet_Ico),
    hshift_tail, measure_vadd, add_comm]

private lemma circleAngleMeasure_apply_shift [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {A : Set W} (hA : MeasurableSet A)
    {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    circleAngleMeasure hW A =
      volume {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ circleParam hW (α₀ + s) ∈ A} := by
  let S : Set ℝ := (circleParam hW) ⁻¹' A
  have hS_meas : MeasurableSet S := hA.preimage (continuous_circleParam hW).measurable
  have hS_per : ∀ t : ℝ, t + 2 * Real.pi ∈ S ↔ t ∈ S := fun t ↦ by
    simp [S]
  have h1 : circleAngleMeasure hW A = volume (S ∩ Set.Ico 0 (2 * Real.pi)) := by
    rw [circleAngleMeasure, Measure.map_apply (continuous_circleParam hW).measurable hA,
      Measure.restrict_apply hS_meas]
  have hshift_all : S ∩ Set.Ico α₀ (α₀ + 2 * Real.pi) =
      α₀ +ᵥ {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ circleParam hW (α₀ + s) ∈ A} := by
    ext t
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_ofPred_eq]
    have hadd : α₀ + (-α₀ + t) = t := by ring
    rw [hadd]
    exact ⟨fun ⟨hA, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, hA⟩,
      fun ⟨⟨h1, h2⟩, hA⟩ ↦ ⟨hA, by linarith, by linarith⟩⟩
  rw [h1, volume_inter_Ico_periodic_shift hS_meas hS_per hα₀, hshift_all, measure_vadd]

private lemma cos_neg_iff_on_Ico {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Real.cos s < 0 ↔ s ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
  obtain ⟨hs0, hs2π⟩ := hs
  constructor
  · intro hneg
    have h1 : Real.pi / 2 < s := by
      by_contra hle; push Not at hle
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
      linarith
    have h2 : s < 3 * Real.pi / 2 := by
      by_contra hge; push Not at hge
      have hnn := Real.cos_nonneg_of_mem_Icc (x := 2 * Real.pi - s)
        ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [Real.cos_two_pi_sub] at hnn
      linarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hsin : 0 < Real.sin (s - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos : Real.cos s = -Real.sin (s - Real.pi / 2) := by
      have h := Real.cos_add (s - Real.pi / 2) (Real.pi / 2)
      rw [sub_add_cancel, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
      linarith
    linarith

private lemma cos_nonpos_iff_on_Ico {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Real.cos s ≤ 0 ↔ s ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
  obtain ⟨hs0, hs2π⟩ := hs
  constructor
  · intro hnp
    have h1 : Real.pi / 2 ≤ s := by
      by_contra hlt; push Not at hlt
      have hpos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      linarith
    have h2 : s ≤ 3 * Real.pi / 2 := by
      by_contra hgt; push Not at hgt
      have hpos := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi - s)
        ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [Real.cos_two_pi_sub] at hpos
      linarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hsin : 0 ≤ Real.sin (s - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hcos : Real.cos s = -Real.sin (s - Real.pi / 2) := by
      have h := Real.cos_add (s - Real.pi / 2) (Real.pi / 2)
      rw [sub_add_cancel, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
      linarith
    linarith

private lemma cos_eq_zero_iff_on_Ico {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Real.cos s = 0 ↔ s = Real.pi / 2 ∨ s = 3 * Real.pi / 2 := by
  constructor
  · intro h0
    obtain ⟨h1, h2⟩ := (cos_nonpos_iff_on_Ico hs).mp h0.le
    by_contra hne; push Not at hne
    obtain ⟨hne1, hne2⟩ := hne
    have hoo : s ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
      ⟨lt_of_le_of_ne h1 (Ne.symm hne1), lt_of_le_of_ne h2 hne2⟩
    linarith [(cos_neg_iff_on_Ico hs).mpr hoo]
  · rintro (rfl | rfl)
    · exact Real.cos_pi_div_two
    · have hrew : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [hrew, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

/-- Any line orthogonal to a nonzero vector has `circleAngleMeasure` zero. -/
@[simp] theorem circleAngleMeasure_orth_eq_zero [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {v : W} (hv : v ≠ 0) :
    circleAngleMeasure hW {w : W | ⟪w, v⟫ = 0} = 0 := by
  have hmeas : MeasurableSet {w : W | ⟪w, v⟫ = 0} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : W := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨α₀, ⟨hα₀0, hα₀2π⟩, hγ⟩ := exists_circleParam_eq_of_norm_eq_one hW hu
  rw [circleAngleMeasure_apply_shift hW hmeas ⟨hα₀0, hα₀2π.le⟩]
  have hsub : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      circleParam hW (α₀ + s) ∈ {w : W | ⟪w, v⟫ = 0}} ⊆
      {Real.pi / 2, 3 * Real.pi / 2} := by
    rintro s ⟨hs, h0⟩
    have h0' : ⟪circleParam hW (α₀ + s), v⟫ = 0 := h0
    have hu0 : ⟪circleParam hW (α₀ + s), u⟫ = 0 := by
      dsimp only [u]; rw [real_inner_smul_right, h0', mul_zero]
    rw [← hγ, inner_circleParam, add_sub_cancel_left] at hu0
    exact (cos_eq_zero_iff_on_Ico hs).mp hu0
  exact measure_mono_null hsub ((Set.toFinite ({Real.pi / 2, 3 * Real.pi / 2} : Set ℝ)).measure_zero
    volume)

/-- Every open half-plane through the origin has `circleAngleMeasure` equal to `π`. -/
theorem circleAngleMeasure_halfspace_lt [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {u : W} (hu : ‖u‖ = 1) :
    circleAngleMeasure hW {w : W | ⟪w, u⟫ < 0} = ENNReal.ofReal Real.pi := by
  have hmeas : MeasurableSet {w : W | ⟪w, u⟫ < 0} :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  obtain ⟨α₀, ⟨hα₀0, hα₀2π⟩, hγ⟩ := exists_circleParam_eq_of_norm_eq_one hW hu
  rw [circleAngleMeasure_apply_shift hW hmeas ⟨hα₀0, hα₀2π.le⟩]
  have heq : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      circleParam hW (α₀ + s) ∈ {w : W | ⟪w, u⟫ < 0}} =
      Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
    ext s
    simp only [Set.mem_ofPred_eq, ← hγ, inner_circleParam, add_sub_cancel_left]
    exact ⟨fun ⟨hs, hlt⟩ ↦ (cos_neg_iff_on_Ico hs).mp hlt, fun ⟨h1, h2⟩ ↦ by
      have hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact ⟨hs, (cos_neg_iff_on_Ico hs).mpr ⟨h1, h2⟩⟩⟩
  have hdiff : 3 * Real.pi / 2 - Real.pi / 2 = Real.pi := by ring
  rw [heq, Real.volume_Ioo, hdiff]

/-- Every closed half-plane through the origin has `circleAngleMeasure` equal to `π`. -/
theorem circleAngleMeasure_halfspace_le [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {u : W} (hu : ‖u‖ = 1) :
    circleAngleMeasure hW {w : W | ⟪w, u⟫ ≤ 0} = ENNReal.ofReal Real.pi := by
  have hmeas : MeasurableSet {w : W | ⟪w, u⟫ ≤ 0} :=
    (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
  obtain ⟨α₀, ⟨hα₀0, hα₀2π⟩, hγ⟩ := exists_circleParam_eq_of_norm_eq_one hW hu
  rw [circleAngleMeasure_apply_shift hW hmeas ⟨hα₀0, hα₀2π.le⟩]
  have heq : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      circleParam hW (α₀ + s) ∈ {w : W | ⟪w, u⟫ ≤ 0}} =
      Set.Icc (Real.pi / 2) (3 * Real.pi / 2) := by
    ext s
    simp only [Set.mem_ofPred_eq, ← hγ, inner_circleParam, add_sub_cancel_left]
    exact ⟨fun ⟨hs, hle⟩ ↦ (cos_nonpos_iff_on_Ico hs).mp hle, fun ⟨h1, h2⟩ ↦ by
      have hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact ⟨hs, (cos_nonpos_iff_on_Ico hs).mpr ⟨h1, h2⟩⟩⟩
  have hdiff : 3 * Real.pi / 2 - Real.pi / 2 = Real.pi := by ring
  rw [heq, Real.volume_Icc, hdiff]

private lemma exists_ordered_circleParam_pair (hW : Module.finrank ℝ W = 2)
    {u₁ u₂ : W} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hli : LinearIndependent ℝ ![u₁, u₂]) :
    ∃ (α₀ δ : ℝ), α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ δ ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      ((circleParam hW α₀ = u₁ ∧ circleParam hW (α₀ + δ) = u₂) ∨
       (circleParam hW α₀ = u₂ ∧ circleParam hW (α₀ + δ) = u₁)) := by
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have h01 : (![u₁, u₂] : Fin 2 → W) 0 = ![u₁, u₂] 1 := by simp [h]
    exact absurd (hli.injective h01) (by decide)
  have hne_neg : u₁ ≠ -u₂ := fun h ↦ by
    have hsum : ∑ i : Fin 2, (1 : ℝ) • ![u₁, u₂] i = 0 := by simp [Fin.sum_univ_two, h]
    have h1 := Fintype.linearIndependent_iff.mp hli (fun _ ↦ (1 : ℝ)) hsum 0
    norm_num at h1
  obtain ⟨α₁, ⟨hα₁0, hα₁2π⟩, hγ₁⟩ := exists_circleParam_eq_of_norm_eq_one hW hu₁
  obtain ⟨α₂, ⟨hα₂0, hα₂2π⟩, hγ₂⟩ := exists_circleParam_eq_of_norm_eq_one hW hu₂
  let d : ℝ := if α₁ ≤ α₂ then α₂ - α₁ else α₂ + 2 * Real.pi - α₁
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with h
    · refine lt_of_le_of_ne (sub_nonneg.mpr h) fun h0 ↦ hne ?_
      have heq : α₁ = α₂ := by linarith
      rw [← hγ₁, ← hγ₂, heq]
    · linarith
  have hd_lt : d < 2 * Real.pi := by
    dsimp only [d]; split_ifs with h
    · linarith
    · push Not at h; linarith
  have hγ_d : circleParam hW (α₁ + d) = u₂ := by
    dsimp only [d]; split_ifs with h
    · rw [add_sub_cancel, hγ₂]
    · have hrew : α₁ + (α₂ + 2 * Real.pi - α₁) = α₂ + 2 * Real.pi := by ring
      rw [hrew, circleParam_add_two_pi, hγ₂]
  have hd_ne_pi : d ≠ Real.pi := fun hpi ↦ hne_neg <| by
    have hneg : circleParam hW (α₁ + Real.pi) = -circleParam hW α₁ := by
      simp only [circleParam, Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_add]
    rw [← hγ₁, ← hγ_d, hpi, hneg, neg_neg]
  rcases lt_or_gt_of_ne hd_ne_pi with hlt | hgt
  · exact ⟨α₁, d, ⟨hα₁0, hα₁2π.le⟩, ⟨hd_pos, hlt⟩, Or.inl ⟨hγ₁, hγ_d⟩⟩
  · refine ⟨α₂, 2 * Real.pi - d, ⟨hα₂0, hα₂2π.le⟩, ⟨by linarith, by linarith⟩, Or.inr ⟨hγ₂, ?_⟩⟩
    dsimp only [d] at hgt ⊢; split_ifs at hgt ⊢ with h
    · have hrew : α₂ + (2 * Real.pi - (α₂ - α₁)) = α₁ + 2 * Real.pi := by ring
      rw [hrew, circleParam_add_two_pi, hγ₁]
    · have hrew : α₂ + (2 * Real.pi - (α₂ + 2 * Real.pi - α₁)) = α₁ := by ring
      rw [hrew, hγ₁]

private lemma positive_cone_eq_setOf_inner_coords (hW : Module.finrank ℝ W = 2)
    {α₀ δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) Real.pi)
    {v₁ v₂ : W} (hv₁ : circleParam hW α₀ = v₁) (hv₂ : circleParam hW (α₀ + δ) = v₂) :
    let e₀ := circleParam hW α₀
    let e₁ := circleParam hW (α₀ + Real.pi / 2)
    {w : W | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • v₁ + b • v₂} =
      {w : W | 0 ≤ ⟪w, e₁⟫ ∧ 0 ≤ ⟪w, e₀⟫ * Real.sin δ - ⟪w, e₁⟫ * Real.cos δ} := by
  intro e₀ e₁
  obtain ⟨hdecomp, hcoords⟩ := circleParam_shift_basis hW α₀
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ.left hδ.right
  have hv₁_eq : v₁ = e₀ := hv₁.symm
  have hv₂_eq : v₂ = Real.cos δ • e₀ + Real.sin δ • e₁ := by
    rw [← hv₂, hdecomp (circleParam hW (α₀ + δ)), (hcoords δ).left, (hcoords δ).right]
  have he₀₀ : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_circleParam, one_pow]
  have he₁₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_circleParam, one_pow]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by
    dsimp only [e₀, e₁]
    have hrew : α₀ - (α₀ + Real.pi / 2) = -(Real.pi / 2) := by ring
    rw [inner_circleParam, hrew, Real.cos_neg, Real.cos_pi_div_two]
  have he₁₀ : ⟪e₁, e₀⟫ = 0 := by rwa [real_inner_comm]
  ext w; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [hv₁_eq, hv₂_eq]
    have h0 : ⟪a • e₀ + b • (Real.cos δ • e₀ + Real.sin δ • e₁), e₀⟫ = a + b * Real.cos δ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, he₀₀, he₁₀]; ring
    have h1 : ⟪a • e₀ + b • (Real.cos δ • e₀ + Real.sin δ • e₁), e₁⟫ = b * Real.sin δ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, he₀₁, he₁₁]; ring
    rw [h0, h1]
    exact ⟨mul_nonneg hb hsinδ.le, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(⟪w, e₀⟫ * Real.sin δ - ⟪w, e₁⟫ * Real.cos δ) / Real.sin δ,
      ⟪w, e₁⟫ / Real.sin δ, div_nonneg h2 hsinδ.le, div_nonneg h1 hsinδ.le, ?_⟩
    rw [hv₁_eq, hv₂_eq]
    conv_lhs => rw [hdecomp w]
    have hcoeff : (⟪w, e₀⟫ * Real.sin δ - ⟪w, e₁⟫ * Real.cos δ) / Real.sin δ +
        ⟪w, e₁⟫ / Real.sin δ * Real.cos δ = ⟪w, e₀⟫ := by field_simp [hsinδ.ne']; ring
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      div_mul_cancel₀ _ hsinδ.ne', hcoeff]

private lemma circleAngleMeasure_cone_of_circleParam [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {α₀ δ : ℝ}
    (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hδ : δ ∈ Set.Ioo (0 : ℝ) Real.pi)
    {v₁ v₂ : W} (hv₁ : circleParam hW α₀ = v₁) (hv₂ : circleParam hW (α₀ + δ) = v₂) :
    circleAngleMeasure hW {w : W | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • v₁ + b • v₂} =
      ENNReal.ofReal δ := by
  obtain ⟨_, hcoords⟩ := circleParam_shift_basis hW α₀
  set e₀ := circleParam hW α₀
  set e₁ := circleParam hW (α₀ + Real.pi / 2)
  have hN_eq := positive_cone_eq_setOf_inner_coords hW hδ hv₁ hv₂
  have hN_meas : MeasurableSet {w : W | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • v₁ + b • v₂} := by
    rw [hN_eq, Set.ofPred_and]
    exact ((isClosed_le continuous_const (continuous_id.inner continuous_const)).inter
      (isClosed_le continuous_const
        (((continuous_id.inner continuous_const).mul continuous_const).sub
          ((continuous_id.inner continuous_const).mul continuous_const)))).measurableSet
  rw [circleAngleMeasure_apply_shift hW hN_meas hα₀, hN_eq]
  have hset : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      circleParam hW (α₀ + s) ∈
        {w : W | 0 ≤ ⟪w, e₁⟫ ∧ 0 ≤ ⟪w, e₀⟫ * Real.sin δ - ⟪w, e₁⟫ * Real.cos δ}} =
      Set.Icc 0 δ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, (hcoords s).left, (hcoords s).right]
    have hsub_sin : Real.cos s * Real.sin δ - Real.sin s * Real.cos δ = Real.sin (δ - s) := by
      rw [Real.sin_sub]; ring
    rw [hsub_sin]
    obtain ⟨hδ0, hδπ⟩ := hδ
    constructor
    · rintro ⟨⟨hs0, hs2π⟩, hs1, hs2⟩
      have hs_pi : s ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi - s)
          (by linarith) (by linarith)
        rw [Real.sin_two_pi_sub] at hpos; linarith
      have hs_δ : s ≤ δ := by
        by_contra hgt; push Not at hgt
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := s - δ) (by linarith) (by linarith)
        have hneg : δ - s = -(s - δ) := by ring
        rw [hneg, Real.sin_neg] at hs2; linarith
      exact ⟨hs0, hs_δ⟩
    · rintro ⟨h0, hle⟩
      exact ⟨⟨h0, by linarith [Real.pi_pos]⟩,
        Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith),
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
  rw [hset, Real.volume_Icc, sub_zero]

private lemma circleAngleMeasure_dual_open_of_circleParam [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {α₀ δ : ℝ}
    (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hδ : δ ∈ Set.Ioo (0 : ℝ) Real.pi)
    {v₁ v₂ : W} (hv₁ : circleParam hW α₀ = v₁) (hv₂ : circleParam hW (α₀ + δ) = v₂) :
    circleAngleMeasure hW {w : W | ⟪w, v₁⟫ < 0 ∧ ⟪w, v₂⟫ < 0} =
      ENNReal.ofReal (Real.pi - δ) := by
  have hmeas : MeasurableSet {w : W | ⟪w, v₁⟫ < 0 ∧ ⟪w, v₂⟫ < 0} := by
    rw [Set.ofPred_and]
    exact ((isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const)).measurableSet
  rw [circleAngleMeasure_apply_shift hW hmeas hα₀]
  obtain ⟨hδ0, hδπ⟩ := hδ
  have hset : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      circleParam hW (α₀ + s) ∈ {w : W | ⟪w, v₁⟫ < 0 ∧ ⟪w, v₂⟫ < 0}} =
      Set.Ioo (δ + Real.pi / 2) (3 * Real.pi / 2) := by
    ext s
    have hsub : α₀ + s - (α₀ + δ) = s - δ := by ring
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, ← hv₁, ← hv₂, inner_circleParam,
      add_sub_cancel_left, hsub]
    constructor
    · rintro ⟨hs, h1, h2⟩
      obtain ⟨_, hs2⟩ := (cos_neg_iff_on_Ico hs).mp h1
      refine ⟨?_, hs2⟩
      by_contra hle; push Not at hle
      have hnn := Real.cos_nonneg_of_mem_Icc (x := s - δ) ⟨by linarith, by linarith⟩
      linarith
    · rintro ⟨h1, h2⟩
      have hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsd : s - δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact ⟨hs, (cos_neg_iff_on_Ico hs).mpr ⟨by linarith, h2⟩,
        (cos_neg_iff_on_Ico hsd).mpr ⟨by linarith, by linarith⟩⟩
  have hdiff : 3 * Real.pi / 2 - (δ + Real.pi / 2) = Real.pi - δ := by ring
  rw [hset, Real.volume_Ioo, hdiff]

private lemma circleAngleMeasure_dual_closed_of_circleParam [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) {α₀ δ : ℝ}
    (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hδ : δ ∈ Set.Ioo (0 : ℝ) Real.pi)
    {v₁ v₂ : W} (hv₁ : circleParam hW α₀ = v₁) (hv₂ : circleParam hW (α₀ + δ) = v₂) :
    circleAngleMeasure hW {w : W | ⟪w, v₁⟫ ≤ 0 ∧ ⟪w, v₂⟫ ≤ 0} =
      ENNReal.ofReal (Real.pi - δ) := by
  have hmeas : MeasurableSet {w : W | ⟪w, v₁⟫ ≤ 0 ∧ ⟪w, v₂⟫ ≤ 0} := by
    rw [Set.ofPred_and]
    exact ((isClosed_le (continuous_id.inner continuous_const) continuous_const).inter
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)).measurableSet
  rw [circleAngleMeasure_apply_shift hW hmeas hα₀]
  obtain ⟨hδ0, hδπ⟩ := hδ
  have hset : {s : ℝ | s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      circleParam hW (α₀ + s) ∈ {w : W | ⟪w, v₁⟫ ≤ 0 ∧ ⟪w, v₂⟫ ≤ 0}} =
      Set.Icc (δ + Real.pi / 2) (3 * Real.pi / 2) := by
    ext s
    have hsub : α₀ + s - (α₀ + δ) = s - δ := by ring
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, ← hv₁, ← hv₂, inner_circleParam,
      add_sub_cancel_left, hsub]
    constructor
    · rintro ⟨hs, h1, h2⟩
      obtain ⟨_, hs2⟩ := (cos_nonpos_iff_on_Ico hs).mp h1
      refine ⟨?_, hs2⟩
      by_contra hlt; push Not at hlt
      have hpos := Real.cos_pos_of_mem_Ioo (x := s - δ) ⟨by linarith, by linarith⟩
      linarith
    · rintro ⟨h1, h2⟩
      have hs : s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsd : s - δ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact ⟨hs, (cos_nonpos_iff_on_Ico hs).mpr ⟨by linarith, h2⟩,
        (cos_nonpos_iff_on_Ico hsd).mpr ⟨by linarith, by linarith⟩⟩
  have hdiff : 3 * Real.pi / 2 - (δ + Real.pi / 2) = Real.pi - δ := by ring
  rw [hset, Real.volume_Icc, hdiff]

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
  obtain ⟨α₀, δ, hα₀, hδ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
    exists_ordered_circleParam_pair hW hu₁ hu₂ hli
  · exact ⟨δ, hδ,
      circleAngleMeasure_cone_of_circleParam hW hα₀ hδ h1 h2,
      circleAngleMeasure_dual_open_of_circleParam hW hα₀ hδ h1 h2,
      circleAngleMeasure_dual_closed_of_circleParam hW hα₀ hδ h1 h2⟩
  · refine ⟨δ, hδ, ?_, ?_, ?_⟩
    · convert circleAngleMeasure_cone_of_circleParam hW hα₀ hδ h1 h2 using 2
      ext w; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by rw [h, add_comm]⟩,
        fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by rw [h, add_comm]⟩⟩
    · convert circleAngleMeasure_dual_open_of_circleParam hW hα₀ hδ h1 h2 using 2
      ext w; simp only [Set.mem_ofPred_eq, and_comm]
    · convert circleAngleMeasure_dual_closed_of_circleParam hW hα₀ hδ h1 h2 using 2
      ext w; simp only [Set.mem_ofPred_eq, and_comm]

end CircleAngleMeasure

end PaperLib.Geometry.Convex.Parallelohedron
