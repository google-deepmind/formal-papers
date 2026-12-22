/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Parabolic Hausdorff Measures, Content, and Peres--Sousi Scaling

This module develops the $\alpha$-parabolic Hausdorff outer measure, content, and dimension on
Euclidean spacetime `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`, together with the canonical
isometry `MeasureTheory.euclideanConsEquiv` to `EuclideanSpace ℝ (Fin (1 + d))`, Carathéodory
metric outer measure structure, countable stability, and Peres--Sousi $H$-parabolic content scaling.

## Main declarations

* `MeasureTheory.euclideanConsEquiv`: linear isometry equivalence
  `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 + d))`, preserving
  `Metric.ediam`, `μH[β]`, and `dimH`, plus `MeasureTheory.isometry_toLp_pair_right` and
  `MeasureTheory.dimH_lt_top_spacetime`.
* `MeasureTheory.alphaParabolicCylinder`, `MeasureTheory.IsAlphaParabolicCylinder`: closed
  $\alpha$-parabolic cylinders $[t, t + c] \times \prod_{j=1}^d [x_j, x_j + c^{1/\alpha}]$ for
  $c \in (0, 1]$, with compactness, nonemptiness, exact Euclidean diameter formulas, and scaling
  bounds in both regimes $0 < \alpha \le 1$ and $1 \le \alpha$ (`[NeZero d]`).
* `MeasureTheory.parabolicHausdorffPreMeasure`, `MeasureTheory.parabolicHausdorffMeasure`,
  `MeasureTheory.parabolicHausdorffOuterMeasure`, `MeasureTheory.parabolicHausdorffContent`:
  pre-measure, Carathéodory metric outer measure, exponent dichotomy, singleton nullity, and
  content null-equivalence (`MeasureTheory.parabolicHausdorffMeasure_eq_zero_iff_content_eq_zero`).
* `MeasureTheory.parabolicHausdorffDim`: $\alpha$-parabolic Hausdorff dimension, $\inf$/$\sup$
  characterizations (`_eq_sInf_pos`, `_eq_sSup_top`), and countable stability
  (`MeasureTheory.parabolicHausdorffDim_iUnion`).
* `MeasureTheory.peresSousiContent`, `MeasureTheory.peresSousiDim`,
  `MeasureTheory.parabolicHausdorffDim_eq_div_peresSousiDim`: Peres--Sousi $H$-parabolic
  content scaling for $0 < H \le 1$ and `[NeZero d]`.

## References

* Peter Kern, Leonard Pleschberger, *Parabolic Fractal Geometry of Stable L\'evy Processes with
  Drift*, arXiv:2312.13800 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Module
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Euclidean Spacetime Carrier and Coordinate Splitting Equivalence -/

section SpacetimeEquiv

/-- Canonical linear isometry equivalence identifying Euclidean spacetime
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` with `EuclideanSpace ℝ (Fin (1 + d))`. -/
noncomputable def euclideanConsEquiv (d : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 + d)) where
  toFun p := WithLp.toLp 2 (Fin.addCases (fun _ : Fin 1 ↦ (WithLp.ofLp p).1)
    (fun j : Fin d ↦ (WithLp.ofLp p).2 j))
  invFun q := WithLp.toLp 2 (q 0, WithLp.toLp 2 fun j : Fin d ↦ q (Fin.natAdd 1 j))
  left_inv p := by
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ (by ext j; simp [Fin.addCases_right])
    change Fin.addCases (fun _ : Fin 1 ↦ (WithLp.ofLp p).1)
      (fun j : Fin d ↦ (WithLp.ofLp p).2 j) (Fin.castAdd d 0) = (WithLp.ofLp p).1
    rw [Fin.addCases_left]
  right_inv q := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun _ ↦ ?_) i
    · fin_cases j; change q (Fin.castAdd d 0) = q 0; rfl
    · simp [Fin.addCases_right]
  map_add' _ _ := by
    ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
      simp [Fin.addCases_left, Fin.addCases_right]
  map_smul' _ _ := by
    ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
      simp [Fin.addCases_left, Fin.addCases_right]
  norm_map' p := by
    let v : EuclideanSpace ℝ (Fin (1 + d)) := WithLp.toLp 2 (Fin.addCases
      (fun _ : Fin 1 ↦ (WithLp.ofLp p).1) (fun j : Fin d ↦ (WithLp.ofLp p).2 j))
    have hsq : ‖v‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, Fin.sum_univ_one,
        WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
      simp [v, Fin.addCases_left, Fin.addCases_right, Real.norm_eq_abs]
    change ‖v‖ = ‖p‖; nlinarith [norm_nonneg v, norm_nonneg p]

@[grind =]
theorem euclideanConsEquiv_apply (d : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    euclideanConsEquiv d p = WithLp.toLp 2 (Fin.addCases (fun _ : Fin 1 ↦ (WithLp.ofLp p).1)
      (fun j : Fin d ↦ (WithLp.ofLp p).2 j)) := rfl

@[simp, grind =]
theorem euclideanConsEquiv_symm_apply (d : ℕ) (q : EuclideanSpace ℝ (Fin (1 + d))) :
    (euclideanConsEquiv d).symm q =
      WithLp.toLp 2 (q 0, WithLp.toLp 2 fun j : Fin d ↦ q (Fin.natAdd 1 j)) := rfl

@[simp]
theorem euclideanConsEquiv_apply_zero (d : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    euclideanConsEquiv d p 0 = (WithLp.ofLp p).1 := by
  change Fin.addCases (fun _ : Fin 1 ↦ (WithLp.ofLp p).1)
    (fun j : Fin d ↦ (WithLp.ofLp p).2 j) (Fin.castAdd d 0) = (WithLp.ofLp p).1
  rw [Fin.addCases_left]

@[simp]
theorem euclideanConsEquiv_apply_natAdd (d : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))
    (j : Fin d) : euclideanConsEquiv d p (Fin.natAdd 1 j) = (WithLp.ofLp p).2 j := by
  simp [euclideanConsEquiv_apply, Fin.addCases_right]

/-- `MeasureTheory.euclideanConsEquiv` preserves extended diameters. -/
theorem ediam_image_euclideanConsEquiv (d : ℕ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    Metric.ediam (euclideanConsEquiv d '' A) = Metric.ediam A :=
  (euclideanConsEquiv d).isometry.ediam_image A

/-- `MeasureTheory.euclideanConsEquiv` preserves `μH[β]`. -/
theorem hausdorffMeasure_image_euclideanConsEquiv (d : ℕ) (β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    μH[β] (euclideanConsEquiv d '' A) = μH[β] A :=
  (euclideanConsEquiv d).isometry.hausdorffMeasure_image
    (Or.inr (euclideanConsEquiv d).surjective) A

/-- `MeasureTheory.euclideanConsEquiv` preserves `dimH`. -/
theorem dimH_image_euclideanConsEquiv (d : ℕ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    dimH (euclideanConsEquiv d '' A) = dimH A :=
  (euclideanConsEquiv d).isometry.dimH_image A

/-- Fixing the spatial coordinate `C` embeds `ℝ` isometrically into Euclidean spacetime. -/
theorem isometry_toLp_pair_right {d : ℕ} (C : EuclideanSpace ℝ (Fin d)) :
    Isometry (fun t : ℝ ↦ WithLp.toLp 2 (t, C)) := by
  intro t₁ t₂; rw [WithLp.prod_edist_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  change (edist t₁ t₂ ^ (2 : ℝ≥0∞).toReal + edist C C ^ (2 : ℝ≥0∞).toReal) ^
      (1 / (2 : ℝ≥0∞).toReal) = edist t₁ t₂
  simp only [edist_self, ENNReal.toReal_ofNat,
    ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 2 by norm_num), add_zero]
  rw [← ENNReal.rpow_mul]; norm_num

/-- Every subset of Euclidean spacetime has Hausdorff dimension at most `1 + d`. -/
theorem dimH_le_one_add_spacetime (d : ℕ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : dimH A ≤ (1 + d : ℕ) := by
  rw [← dimH_image_euclideanConsEquiv d A]
  exact (dimH_mono (subset_univ _)).trans_eq
    (by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin])

/-- Every subset of Euclidean spacetime has finite Hausdorff dimension. -/
theorem dimH_lt_top_spacetime (d : ℕ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : dimH A < ⊤ :=
  (dimH_le_one_add_spacetime d A).trans_lt (ENNReal.natCast_lt_top (1 + d))

end SpacetimeEquiv

/-! ### $\alpha$-Parabolic Cylinders and Metric Geometry -/

section AlphaParabolicCylinder

/-- Closed $\alpha$-parabolic cylinder `[t, t + c] × ∏ j, [x j, x j + c ^ (1 / α)]`. -/
def alphaParabolicCylinder (d : ℕ) (α t c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  {p | (WithLp.equiv 2 _ p).1 ∈ Icc t (t + c) ∧
    ∀ j : Fin d, (WithLp.equiv 2 _ p).2 j ∈ Icc (x j) (x j + c ^ (1 / α))}

theorem alphaParabolicCylinder_def (d : ℕ) (α t c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alphaParabolicCylinder d α t c x =
      {p | (WithLp.equiv 2 _ p).1 ∈ Icc t (t + c) ∧
        ∀ j : Fin d, (WithLp.equiv 2 _ p).2 j ∈ Icc (x j) (x j + c ^ (1 / α))} := rfl

@[simp, grind =]
theorem mem_alphaParabolicCylinder_iff {d : ℕ} {α t c : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    p ∈ alphaParabolicCylinder d α t c x ↔
      (WithLp.ofLp p).1 ∈ Icc t (t + c) ∧
        ∀ j : Fin d, (WithLp.ofLp p).2 j ∈ Icc (x j) (x j + c ^ (1 / α)) := Iff.rfl

/-- Predicate asserting that `P` is a canonical $\alpha$-parabolic cylinder with `c ∈ (0, 1]`. -/
def IsAlphaParabolicCylinder (d : ℕ) (α : ℝ)
    (P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∃ (t c : ℝ) (x : EuclideanSpace ℝ (Fin d)), c ∈ Ioc 0 1 ∧ P = alphaParabolicCylinder d α t c x

theorem isAlphaParabolicCylinder_def (d : ℕ) (α : ℝ)
    (P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    IsAlphaParabolicCylinder d α P =
      (∃ (t c : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        c ∈ Ioc 0 1 ∧ P = alphaParabolicCylinder d α t c x) := rfl

@[simp, grind =]
theorem isAlphaParabolicCylinder_iff {d : ℕ} {α : ℝ}
    {P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} :
    IsAlphaParabolicCylinder d α P ↔
      ∃ (t c : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        c ∈ Ioc 0 1 ∧ P = alphaParabolicCylinder d α t c x := Iff.rfl

/-- Every `alphaParabolicCylinder d α t c x` with `c ∈ Ioc 0 1` is canonical. -/
theorem isAlphaParabolicCylinder_alphaParabolicCylinder {d : ℕ} {α t c : ℝ}
    (hc : c ∈ Ioc 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    IsAlphaParabolicCylinder d α (alphaParabolicCylinder d α t c x) := ⟨t, c, x, hc, rfl⟩

/-- Nonemptiness characterization for `alphaParabolicCylinder`: nonempty iff `0 ≤ c`. -/
theorem alphaParabolicCylinder_nonempty_iff {d : ℕ} {α t c : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    (alphaParabolicCylinder d α t c x).Nonempty ↔ 0 ≤ c := by
  constructor
  · rintro ⟨p, hp⟩; rw [mem_alphaParabolicCylinder_iff] at hp; linarith [hp.1.1, hp.1.2]
  · intro hc; refine ⟨WithLp.toLp 2 (t, x), ?_⟩; rw [mem_alphaParabolicCylinder_iff]
    exact ⟨⟨le_rfl, by linarith⟩, fun j ↦ ⟨le_rfl, by linarith [Real.rpow_nonneg hc (1 / α)]⟩⟩

theorem alphaParabolicCylinder_nonempty {d : ℕ} {α t c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) : (alphaParabolicCylinder d α t c x).Nonempty :=
  alphaParabolicCylinder_nonempty_iff.2 hc

theorem IsAlphaParabolicCylinder.nonempty {d : ℕ} {α : ℝ}
    {P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hP : IsAlphaParabolicCylinder d α P) :
    P.Nonempty := by
  rcases hP with ⟨_, _, _, hc, rfl⟩; exact alphaParabolicCylinder_nonempty hc.1.le _

/-- Every $\alpha$-parabolic cylinder is compact in Euclidean spacetime. -/
theorem isCompact_alphaParabolicCylinder (d : ℕ) (α t c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact (alphaParabolicCylinder d α t c x) := by
  let S : Set (ℝ × (Fin d → ℝ)) :=
    Icc t (t + c) ×ˢ Set.univ.pi fun j : Fin d ↦ Icc (x j) (x j + c ^ (1 / α))
  let f : ℝ × (Fin d → ℝ) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ WithLp.toLp 2 (p.1, WithLp.toLp 2 p.2)
  have hf : Continuous f := (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin d))).comp
    (continuous_fst.prodMk ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp continuous_snd))
  have heq : alphaParabolicCylinder d α t c x = f '' S := by
    ext p; constructor
    · intro hp; rw [mem_alphaParabolicCylinder_iff] at hp
      exact ⟨((WithLp.ofLp p).1, (WithLp.ofLp p).2.ofLp), ⟨hp.1, fun j _ ↦ hp.2 j⟩, rfl⟩
    · rintro ⟨⟨τ, v⟩, ⟨hτ, hv⟩, rfl⟩; rw [mem_alphaParabolicCylinder_iff]
      exact ⟨hτ, fun j ↦ hv j (mem_univ j)⟩
  rw [heq]; exact (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image hf

theorem IsAlphaParabolicCylinder.isCompact {d : ℕ} {α : ℝ}
    {P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hP : IsAlphaParabolicCylinder d α P) :
    IsCompact P := by
  rcases hP with ⟨_, _, _, _, rfl⟩; exact isCompact_alphaParabolicCylinder _ _ _ _ _

/-- Exact Euclidean diameter formula for `alphaParabolicCylinder d α t c x` (`0 ≤ c`). -/
theorem diam_alphaParabolicCylinder (d : ℕ) (α t : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) :
    Metric.diam (alphaParabolicCylinder d α t c x) = √(c ^ 2 + d * (c ^ (1 / α)) ^ 2) := by
  let s := c ^ (1 / α); have hs : 0 ≤ s := Real.rpow_nonneg hc (1 / α)
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun p hp q hq ↦ ?_
    rw [mem_alphaParabolicCylinder_iff] at hp hq
    rw [WithLp.prod_dist_eq_of_L2, EuclideanSpace.dist_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · have hp1 : p.fst ∈ Icc t (t + c) := hp.1
      have hq1 : q.fst ∈ Icc t (t + c) := hq.1
      rw [Real.dist_eq, sq_abs]
      exact sq_le_sq' (by linarith [hp1.1, hp1.2, hq1.1, hq1.2])
        (by linarith [hp1.1, hp1.2, hq1.1, hq1.2])
    · calc ∑ j : Fin d, dist ((WithLp.ofLp p).2 j) ((WithLp.ofLp q).2 j) ^ 2
          ≤ ∑ _j : Fin d, s ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.dist_eq, sq_abs]
            exact sq_le_sq' (by linarith [(hp.2 j).1, (hp.2 j).2, (hq.2 j).1, (hq.2 j).2])
              (by linarith [(hp.2 j).1, (hp.2 j).2, (hq.2 j).1, (hq.2 j).2])
        _ = d * s ^ 2 := by simp
  · let p₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 (t, x)
    let p₂ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
      WithLp.toLp 2 (t + c, x + WithLp.toLp 2 fun _ : Fin d ↦ s)
    have hp₁ : p₁ ∈ alphaParabolicCylinder d α t c x := by
      rw [mem_alphaParabolicCylinder_iff]
      exact ⟨⟨le_rfl, by linarith⟩, fun j ↦ ⟨le_rfl, by linarith⟩⟩
    have hp₂ : p₂ ∈ alphaParabolicCylinder d α t c x := by
      rw [mem_alphaParabolicCylinder_iff]
      exact ⟨⟨by linarith, le_rfl⟩, fun j ↦ ⟨by simp [p₂, hs], by simp [p₂, s]⟩⟩
    have hdist : dist p₁ p₂ = √(c ^ 2 + d * s ^ 2) := by
      rw [WithLp.prod_dist_eq_of_L2, EuclideanSpace.dist_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      congr 1; rw [show dist p₁.fst p₂.fst ^ 2 = c ^ 2 by simp [p₁, p₂, abs_of_nonneg hc],
        show ∑ j : Fin d, dist (p₁.snd j) (p₂.snd j) ^ 2 = d * s ^ 2 by
          simp [p₁, p₂, abs_of_nonneg hs]]
    exact hdist ▸ Metric.dist_le_diam_of_mem
      (isCompact_alphaParabolicCylinder d α t c x).isBounded hp₁ hp₂

/-- Exact extended Euclidean diameter formula for `alphaParabolicCylinder d α t c x` (`0 ≤ c`). -/
theorem ediam_alphaParabolicCylinder (d : ℕ) (α t : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) :
    Metric.ediam (alphaParabolicCylinder d α t c x) =
      ENNReal.ofReal √(c ^ 2 + d * (c ^ (1 / α)) ^ 2) := by
  rw [← diam_alphaParabolicCylinder d α t hc x, Metric.diam,
    ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder d α t c x).isBounded.ediam_ne_top]

theorem IsAlphaParabolicCylinder.ediam_ne_top {d : ℕ} {α : ℝ}
    {P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hP : IsAlphaParabolicCylinder d α P) :
    Metric.ediam P ≠ ⊤ := hP.isCompact.isBounded.ediam_ne_top

theorem le_diam_alphaParabolicCylinder (d : ℕ) (α t : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) : c ≤ Metric.diam (alphaParabolicCylinder d α t c x) := by
  rw [diam_alphaParabolicCylinder d α t hc x]
  exact (Real.sqrt_sq hc).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))

theorem IsAlphaParabolicCylinder.diam_pos {d : ℕ} {α : ℝ}
    {P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hP : IsAlphaParabolicCylinder d α P) :
    0 < Metric.diam P := by
  rcases hP with ⟨t, c, x, hc, rfl⟩
  exact hc.1.trans_le (le_diam_alphaParabolicCylinder d α t hc.1.le x)

theorem IsAlphaParabolicCylinder.ediam_pos {d : ℕ} {α : ℝ}
    {P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hP : IsAlphaParabolicCylinder d α P) :
    0 < Metric.ediam P := by
  rw [← ENNReal.ofReal_toReal hP.ediam_ne_top]; exact ENNReal.ofReal_pos.2 hP.diam_pos

/-- Diameter upper bound for `0 < α ≤ 1`: `diam P ≤ √(1 + d) * c`. -/
theorem diam_alphaParabolicCylinder_le_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (t : ℝ) {c : ℝ} (hc : c ∈ Ioc 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.diam (alphaParabolicCylinder d α t c x) ≤ √(1 + d) * c := by
  rw [diam_alphaParabolicCylinder d α t hc.1.le x]
  have hle : c ^ (1 / α) ≤ c := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2 ((one_le_div hα0).2 hα1)
  have h1 : (c ^ (1 / α)) ^ 2 ≤ c ^ 2 :=
    sq_le_sq' (by linarith [Real.rpow_nonneg hc.1.le (1 / α)]) hle
  have hsq : c ^ 2 + d * (c ^ (1 / α)) ^ 2 ≤ (1 + d) * c ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.1.le])

/-- Spatial side length lower bound for `[NeZero d]`: `c ^ (1 / α) ≤ diam P`. -/
theorem rpow_le_diam_alphaParabolicCylinder {d : ℕ} [NeZero d] {α : ℝ} (t : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    c ^ (1 / α) ≤ Metric.diam (alphaParabolicCylinder d α t c x) := by
  rw [diam_alphaParabolicCylinder d α t hc x]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hle : (c ^ (1 / α)) ^ 2 ≤ c ^ 2 + d * (c ^ (1 / α)) ^ 2 := by
    nlinarith [sq_nonneg c, sq_nonneg (c ^ (1 / α))]
  exact (Real.sqrt_sq (Real.rpow_nonneg hc _)).symm.trans_le (Real.sqrt_le_sqrt hle)

/-- Diameter upper bound for `1 ≤ α`: `diam P ≤ √(1 + d) * c ^ (1 / α)`. -/
theorem diam_alphaParabolicCylinder_le_of_one_le {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (t : ℝ) {c : ℝ} (hc : c ∈ Ioc 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.diam (alphaParabolicCylinder d α t c x) ≤ √(1 + d) * c ^ (1 / α) := by
  rw [diam_alphaParabolicCylinder d α t hc.1.le x]
  have hle : c ≤ c ^ (1 / α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2 (div_le_one_of_le₀ hα (by linarith))
  have h0 : 0 ≤ c ^ (1 / α) := Real.rpow_nonneg hc.1.le (1 / α)
  have h1 : c ^ 2 ≤ (c ^ (1 / α)) ^ 2 := sq_le_sq' (by linarith [hc.1]) hle
  have hsq : c ^ 2 + d * (c ^ (1 / α)) ^ 2 ≤ (1 + d) * (c ^ (1 / α)) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h0])

end AlphaParabolicCylinder

/-! ### Parabolic Hausdorff Pre-Measure, Outer Measure, Measure, and Content -/

section ParabolicMeasure

/-- The $\alpha$-parabolic $\beta$-Hausdorff pre-measure at scale `δ`. -/
noncomputable def parabolicHausdorffPreMeasure (d : ℕ) (α β δ : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ⨅ (P : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (_ : A ⊆ ⋃ k, P k)
    (_ : ∀ k, (P k).Nonempty → IsAlphaParabolicCylinder d α (P k))
    (_ : ∀ k, Metric.ediam (P k) ≤ ENNReal.ofReal δ),
    ∑' k, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β

theorem parabolicHausdorffPreMeasure_def (d : ℕ) (α β δ : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffPreMeasure d α β δ A =
      ⨅ (P : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (_ : A ⊆ ⋃ k, P k)
        (_ : ∀ k, (P k).Nonempty → IsAlphaParabolicCylinder d α (P k))
        (_ : ∀ k, Metric.ediam (P k) ≤ ENNReal.ofReal δ),
        ∑' k, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β := rfl

/-- The $\alpha$-parabolic $\beta$-Hausdorff outer measure evaluated as a set function. -/
noncomputable def parabolicHausdorffMeasure (d : ℕ) (α β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), parabolicHausdorffPreMeasure d α β δ A

theorem parabolicHausdorffMeasure_def (d : ℕ) (α β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffMeasure d α β A =
      ⨆ (δ : ℝ) (_ : 0 < δ), parabolicHausdorffPreMeasure d α β δ A := rfl

theorem parabolicHausdorffPreMeasure_mono (d : ℕ) (α β δ : ℝ)
    {A B : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hAB : A ⊆ B) :
    parabolicHausdorffPreMeasure d α β δ A ≤ parabolicHausdorffPreMeasure d α β δ B :=
  iInf_mono fun _ ↦ iInf_mono' fun hcov ↦ ⟨hAB.trans hcov, le_rfl⟩

theorem parabolicHausdorffPreMeasure_anti (d : ℕ) (α β : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffPreMeasure d α β δ₂ A ≤ parabolicHausdorffPreMeasure d α β δ₁ A :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    iInf_mono' fun hle ↦ ⟨fun k ↦ (hle k).trans (ENNReal.ofReal_le_ofReal hδ), le_rfl⟩

@[simp]
theorem parabolicHausdorffPreMeasure_empty (d : ℕ) (α β δ : ℝ) :
    parabolicHausdorffPreMeasure d α β δ
      (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) = 0 :=
  le_antisymm (iInf_le_of_le (fun _ ↦ ∅) <| iInf_le_of_le (empty_subset _) <|
    iInf_le_of_le (fun _ ⟨_, hx⟩ ↦ False.elim hx) <| iInf_le_of_le (fun _ ↦ by simp) <|
    by simp) bot_le

/-- Countable subadditivity of `MeasureTheory.parabolicHausdorffPreMeasure`. -/
theorem parabolicHausdorffPreMeasure_iUnion_le (d : ℕ) (α β δ : ℝ)
    (A : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffPreMeasure d α β δ (⋃ n, A n) ≤
      ∑' n, parabolicHausdorffPreMeasure d α β δ (A n) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hsum_lt ↦ ?_
  obtain ⟨ε', hε'_pos, hε'_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have hex : ∀ n, ∃ P : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))),
      (A n ⊆ ⋃ k, P k) ∧ (∀ k, (P k).Nonempty → IsAlphaParabolicCylinder d α (P k)) ∧
      (∀ k, Metric.ediam (P k) ≤ ENNReal.ofReal δ) ∧
      (∑' k, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β) <
        parabolicHausdorffPreMeasure d α β δ (A n) + ε' n := fun n ↦ by
    have hlt := ENNReal.lt_add_right (ne_top_of_le_ne_top hsum_lt.ne
      (le_tsum (fun m ↦ parabolicHausdorffPreMeasure d α β δ (A m)) n))
      (ENNReal.coe_ne_zero.2 (hε'_pos n).ne')
    simp only [parabolicHausdorffPreMeasure_def, iInf_lt_iff] at hlt
    obtain ⟨P, hcov, hcyl, hdiam, hcost⟩ := hlt; exact ⟨P, hcov, hcyl, hdiam, hcost⟩
  choose P hcov hcyl hdiam hcost using hex
  let Q := fun m ↦ P (Nat.unpair m).1 (Nat.unpair m).2
  have hcovU : (⋃ n, A n) ⊆ ⋃ m, Q m := iUnion_subset fun n _ hx ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov n hx)
    exact mem_iUnion.2 ⟨Nat.pair n k, by simpa [Q, Nat.unpair_pair] using hk⟩
  let w : ℕ → ℕ → ℝ≥0∞ := fun n k ↦ ⨆ _ : (P n k).Nonempty, Metric.ediam (P n k) ^ β
  have hpre : parabolicHausdorffPreMeasure d α β δ (⋃ n, A n) ≤
      ∑' m, w (Nat.unpair m).1 (Nat.unpair m).2 :=
    iInf_le_of_le Q <| iInf_le_of_le hcovU <| iInf_le_of_le (fun _ ↦ hcyl _ _) <|
      iInf_le_of_le (fun _ ↦ hdiam _ _) le_rfl
  calc parabolicHausdorffPreMeasure d α β δ (⋃ n, A n)
      ≤ ∑' p : ℕ × ℕ, w p.1 p.2 := hpre.trans_eq (by rw [← Nat.pairEquiv.symm.tsum_eq]; rfl)
    _ = ∑' n, ∑' k, w n k := tsum_prod (f := w)
    _ ≤ ∑' n, (parabolicHausdorffPreMeasure d α β δ (A n) + (ε' n : ℝ≥0∞)) :=
        tsum_le_tsum fun n ↦ (hcost n).le
    _ = (∑' n, parabolicHausdorffPreMeasure d α β δ (A n)) + ∑' n, (ε' n : ℝ≥0∞) := tsum_add
    _ ≤ (∑' n, parabolicHausdorffPreMeasure d α β δ (A n)) + ε := add_le_add_right hε'_sum.le _

/-- Repackaging `tsum` of `ediam ^ β` along `Encodable.decode₂` (shared by Hausdorff covers). -/
lemma tsum_decode₂_ediam_rpow {X : Type*} [PseudoEMetricSpace X] {ι : Type*} [Encodable ι]
    (β : ℝ) (P : ι → Set X) :
    (∑' n, ⨆ _ : ((Encodable.decode₂ ι n).elim ∅ P).Nonempty,
        Metric.ediam ((Encodable.decode₂ ι n).elim ∅ P) ^ β) =
      ∑' i, ⨆ _ : (P i).Nonempty, Metric.ediam (P i) ^ β := by
  let Q := fun n ↦ (Encodable.decode₂ ι n).elim ∅ P
  let F : ℕ → ℝ≥0∞ := fun n ↦ ⨆ _ : (Q n).Nonempty, Metric.ediam (Q n) ^ β
  have hinj : (∑' i : ι, F (Encodable.encode i)) = ∑' n, F n :=
    Encodable.encode_injective.tsum_eq fun n hn ↦ by
      cases h : Encodable.decode₂ ι n with
      | none => exact False.elim (hn (by simp [F, Q, h]))
      | some i => exact ⟨i, (Encodable.decode₂_eq_some (α := ι)).1 h⟩
  exact hinj.symm.trans (tsum_congr fun i ↦ by simp [F, Q, Encodable.decode₂_encode])

private lemma parabolicHausdorffPreMeasure_le_tsum_of_countable {ι : Type*} [Countable ι]
    (d : ℕ) (α β δ : ℝ) {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (P : ι → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))
    (hcov : A ⊆ ⋃ i, P i) (hcyl : ∀ i, (P i).Nonempty → IsAlphaParabolicCylinder d α (P i))
    (hdiam : ∀ i, Metric.ediam (P i) ≤ ENNReal.ofReal δ) :
    parabolicHausdorffPreMeasure d α β δ A ≤
      ∑' i, ⨆ _ : (P i).Nonempty, Metric.ediam (P i) ^ β := by
  classical
  have : Encodable ι := Encodable.ofCountable ι
  let Q := fun n ↦ (Encodable.decode₂ ι n).elim ∅ P
  have hQ_cov : A ⊆ ⋃ n, Q n := hcov.trans <| iUnion_subset fun i _ hx ↦
    mem_iUnion.2 ⟨Encodable.encode i, by simpa [Q, Encodable.decode₂_encode] using hx⟩
  have hQ_cyl : ∀ n, (Q n).Nonempty → IsAlphaParabolicCylinder d α (Q n) := fun n hn ↦ by
    cases h : Encodable.decode₂ ι n with
    | none => simp [Q, h] at hn
    | some i => simpa [Q, h] using hcyl i (by simpa [Q, h] using hn)
  have hQ_diam : ∀ n, Metric.ediam (Q n) ≤ ENNReal.ofReal δ := fun n ↦ by
    cases h : Encodable.decode₂ ι n with
    | none => simp [Q, h]
    | some i => simpa [Q, h] using hdiam i
  rw [← tsum_decode₂_ediam_rpow β P]
  exact iInf_le_of_le Q <| iInf_le_of_le hQ_cov <| iInf_le_of_le hQ_cyl <|
    iInf_le_of_le hQ_diam le_rfl

theorem parabolicHausdorffMeasure_mono (d : ℕ) (α β : ℝ)
    {A B : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hAB : A ⊆ B) :
    parabolicHausdorffMeasure d α β A ≤ parabolicHausdorffMeasure d α β B :=
  iSup₂_mono fun δ _ ↦ parabolicHausdorffPreMeasure_mono d α β δ hAB

@[simp]
theorem parabolicHausdorffMeasure_empty (d : ℕ) (α β : ℝ) :
    parabolicHausdorffMeasure d α β (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) = 0 := by
  rw [parabolicHausdorffMeasure_def]
  exact le_antisymm (iSup₂_le fun _ _ ↦ (parabolicHausdorffPreMeasure_empty d α β _).le) bot_le

/-- Bundled `OuterMeasure` for the $\alpha$-parabolic $\beta$-Hausdorff outer measure. -/
noncomputable def parabolicHausdorffOuterMeasure (d : ℕ) (α β : ℝ) :
    OuterMeasure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) where
  measureOf := parabolicHausdorffMeasure d α β
  empty := parabolicHausdorffMeasure_empty d α β
  mono {_ _} h := parabolicHausdorffMeasure_mono d α β h
  iUnion_nat A _ := by
    rw [parabolicHausdorffMeasure_def]
    exact iSup₂_le fun δ hδ ↦ (parabolicHausdorffPreMeasure_iUnion_le d α β δ A).trans <|
      tsum_le_tsum fun n ↦
        le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ parabolicHausdorffPreMeasure d α β δ (A n)) δ hδ

@[simp]
theorem parabolicHausdorffOuterMeasure_apply (d : ℕ) (α β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffOuterMeasure d α β A = parabolicHausdorffMeasure d α β A := rfl

/-- Countable subadditivity of `MeasureTheory.parabolicHausdorffMeasure`. -/
theorem parabolicHausdorffMeasure_iUnion_le {ι : Type*} [Countable ι] (d : ℕ) (α β : ℝ)
    (A : ι → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffMeasure d α β (⋃ i, A i) ≤ ∑' i, parabolicHausdorffMeasure d α β (A i) := by
  simpa using measure_iUnion_le (μ := parabolicHausdorffOuterMeasure d α β) A

/-- `MeasureTheory.parabolicHausdorffOuterMeasure` is a Carathéodory metric outer measure. -/
theorem isMetric_parabolicHausdorffOuterMeasure (d : ℕ) (α β : ℝ) :
    (parabolicHausdorffOuterMeasure d α β).IsMetric := by
  classical
  rintro S T ⟨r, hr0, hr⟩; refine le_antisymm (measure_union_le S T) ?_
  obtain ⟨δ₀, hδ₀, hδ₀r⟩ : ∃ δ₀ > 0, ENNReal.ofReal δ₀ < r := by
    by_cases htop : r = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < r.toReal := ENNReal.toReal_pos hr0 htop
      exact ⟨r.toReal / 2, half_pos hpos, ((ENNReal.ofReal_lt_ofReal_iff hpos).2
        (half_lt_self hpos)).trans_eq (ENNReal.ofReal_toReal htop)⟩
  have hpre : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      parabolicHausdorffPreMeasure d α β δ S + parabolicHausdorffPreMeasure d α β δ T ≤
        parabolicHausdorffPreMeasure d α β δ (S ∪ T) := fun {δ} _ hδ ↦ by
    refine le_iInf₂ fun P hcov ↦ le_iInf fun hcyl ↦ le_iInf fun hdiam ↦ ?_
    let subP (U : Set _) (k : ℕ) := if (P k ∩ U).Nonempty then P k else ∅
    have hU : ∀ U ⊆ S ∪ T, parabolicHausdorffPreMeasure d α β δ U ≤
        ∑' k, ⨆ _ : (subP U k).Nonempty, Metric.ediam (subP U k) ^ β := fun U hUS ↦
      iInf_le_of_le (subP U) <| iInf_le_of_le (fun x hx ↦ by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov (hUS hx))
        exact mem_iUnion.2 ⟨k, by simp [subP, show (P k ∩ U).Nonempty from ⟨x, hk, hx⟩, hk]⟩) <|
        iInf_le_of_le (fun k hk ↦ by
          dsimp only [subP] at hk ⊢; split_ifs at hk ⊢
          · exact hcyl k hk
          · simp at hk) <|
        iInf_le_of_le (fun k ↦ by by_cases hne : (P k ∩ U).Nonempty <;> simp [subP, hne, hdiam k])
          le_rfl
    refine (add_le_add (hU S subset_union_left) (hU T subset_union_right)).trans ?_
    rw [← tsum_add]; refine tsum_le_tsum fun k ↦ ?_
    by_cases hs : (P k ∩ S).Nonempty <;> by_cases ht : (P k ∩ T).Nonempty
    · obtain ⟨⟨x, hxP, hxS⟩, ⟨y, hyP, hyT⟩⟩ := hs, ht
      exact False.elim ((hr x hxS y hyT).not_gt <| (Metric.edist_le_ediam_of_mem hxP hyP).trans_lt
        ((hdiam k).trans_lt ((ENNReal.ofReal_le_ofReal hδ).trans_lt hδ₀r)))
    · simp [subP, hs, ht]
    · simp [subP, hs, ht]
    · simp [subP, hs, ht]
  have hpair : ∀ δ₁ > 0, ∀ δ₂ > 0,
      parabolicHausdorffPreMeasure d α β δ₁ S + parabolicHausdorffPreMeasure d α β δ₂ T ≤
        parabolicHausdorffMeasure d α β (S ∪ T) := fun δ₁ hδ₁ δ₂ hδ₂ ↦ by
    let δ := min δ₀ (min δ₁ δ₂); have hδpos : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
    calc parabolicHausdorffPreMeasure d α β δ₁ S + parabolicHausdorffPreMeasure d α β δ₂ T
        ≤ parabolicHausdorffPreMeasure d α β δ S + parabolicHausdorffPreMeasure d α β δ T :=
          add_le_add (parabolicHausdorffPreMeasure_anti d α β
              ((min_le_right _ _).trans (min_le_left _ _)) S)
            (parabolicHausdorffPreMeasure_anti d α β
              ((min_le_right _ _).trans (min_le_right _ _)) T)
      _ ≤ parabolicHausdorffPreMeasure d α β δ (S ∪ T) := hpre hδpos (min_le_left _ _)
      _ ≤ parabolicHausdorffMeasure d α β (S ∪ T) :=
          le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ parabolicHausdorffPreMeasure d α β δ (S ∪ T)) δ hδpos
  have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
  simp only [parabolicHausdorffOuterMeasure_apply, parabolicHausdorffMeasure_def]
  rw [iSup_subtype', ENNReal.iSup_add]; refine iSup_le fun δ₁ ↦ ?_
  rw [iSup_subtype',
    ENNReal.add_iSup]; exact iSup_le fun δ₂ ↦ hpair δ₁.val δ₁.property δ₂.val δ₂.property

/-- Every Borel subset is Carathéodory measurable for `parabolicHausdorffOuterMeasure`. -/
theorem borel_le_caratheodory_parabolicHausdorffOuterMeasure (d : ℕ) (α β : ℝ) :
    borel (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) ≤
      (parabolicHausdorffOuterMeasure d α β).caratheodory :=
  (isMetric_parabolicHausdorffOuterMeasure d α β).borel_le_caratheodory

/-- Exponent dichotomy for $\alpha$-parabolic Hausdorff measure. -/
theorem parabolicHausdorffMeasure_zero_or_top {d : ℕ} {α β₁ β₂ : ℝ} (hβ : β₁ < β₂)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffMeasure d α β₂ A = 0 ∨ parabolicHausdorffMeasure d α β₁ A = ⊤ := by
  by_contra! H; obtain ⟨h2, h1⟩ := H; let M := parabolicHausdorffMeasure d α β₁ A
  have hpre_bound : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      parabolicHausdorffPreMeasure d α β₂ δ A ≤ (ENNReal.ofReal δ) ^ (β₂ - β₁) * M := by
    intro δ hδ0 _; let c := (ENNReal.ofReal δ) ^ (β₂ - β₁)
    have hne0 : c ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hδ0) ENNReal.ofReal_ne_top).ne'
    have htop : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hβ.le) ENNReal.ofReal_ne_top
    have hpre_le : parabolicHausdorffPreMeasure d α β₂ δ A ≤
        c * parabolicHausdorffPreMeasure d α β₁ δ A := by
      rw [parabolicHausdorffPreMeasure_def, parabolicHausdorffPreMeasure_def,
        ENNReal.mul_iInf_of_ne hne0 htop]; refine iInf_mono fun P ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hne0 htop]; refine iInf_mono fun _ ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hne0 htop]; refine iInf_mono fun hcyl ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hne0 htop]; refine iInf_mono fun hdiam ↦ ?_
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦ iSup_le fun hk ↦ ?_
      rw [ENNReal.mul_iSup]; refine le_iSup_of_le hk ?_
      calc Metric.ediam (P k) ^ β₂ = Metric.ediam (P k) ^ ((β₂ - β₁) + β₁) := by ring_nf
        _ = Metric.ediam (P k) ^ (β₂ - β₁) * Metric.ediam (P k) ^ β₁ :=
            ENNReal.rpow_add _ _ (hcyl k hk).ediam_pos.ne' (hcyl k hk).ediam_ne_top
        _ ≤ c * Metric.ediam (P k) ^ β₁ := by
            gcongr; exact ENNReal.rpow_le_rpow (hdiam k) (sub_nonneg.2 hβ.le)
    exact hpre_le.trans (mul_le_mul_right (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦
      parabolicHausdorffPreMeasure d α β₁ δ A) δ hδ0) _)
  have htend : Tendsto (fun δ : ℝ ↦ (ENNReal.ofReal δ) ^ (β₂ - β₁) * M) (𝓝[>] 0) (𝓝 0) := by
    have hexp : 0 < β₂ - β₁ := sub_pos.2 hβ
    have h1r : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ (β₂ - β₁))) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hexp.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Function.comp_def, Real.zero_rpow hexp.ne'] using
        (ENNReal.continuous_ofReal.tendsto (0 ^ (β₂ - β₁))).comp h
    have h2r : Tendsto (fun δ : ℝ ↦ (ENNReal.ofReal δ) ^ (β₂ - β₁)) (𝓝[>] 0) (𝓝 0) :=
      h1r.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦
        (ENNReal.ofReal_rpow_of_pos hδ).symm)
    simpa [zero_mul] using ENNReal.Tendsto.mul_const h2r (Or.inr h1)
  apply h2; rw [parabolicHausdorffMeasure_def]
  refine le_antisymm (iSup₂_le fun δ₀ hδ₀ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨δ, hδ_lt, hδ_mem⟩ := ((htend.eventually (gt_mem_nhds (ENNReal.coe_pos.2 hε))).and
    (Ioo_mem_nhdsGT (lt_min hδ₀ zero_lt_one))).exists
  exact (parabolicHausdorffPreMeasure_anti d α β₂ (hδ_mem.2.le.trans (min_le_left _ _)) A).trans
    ((hpre_bound hδ_mem.1 (hδ_mem.2.le.trans (min_le_right _ _))).trans hδ_lt.le)

/-- Antitonicity of `MeasureTheory.parabolicHausdorffMeasure` in `β`. -/
theorem parabolicHausdorffMeasure_mono_exp {d : ℕ} {α β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffMeasure d α β₂ A ≤ parabolicHausdorffMeasure d α β₁ A := by
  rcases hβ.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rcases parabolicHausdorffMeasure_zero_or_top (d := d) (α := α) hlt A with h0 | htop <;> simp [*]

/-- Covering criterion for `parabolicHausdorffMeasure d α β A = 0`. -/
theorem parabolicHausdorffMeasure_eq_zero_of_forall_cover {d : ℕ} {α β : ℝ}
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (h : ∀ δ > 0, ∀ ε > (0 : ℝ≥0∞),
      ∃ (ι : Type) (_ : Countable ι) (P : ι → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
        (A ⊆ ⋃ i, P i) ∧ (∀ i, (P i).Nonempty → IsAlphaParabolicCylinder d α (P i)) ∧
        (∀ i, Metric.ediam (P i) ≤ ENNReal.ofReal δ) ∧
        (∑' i, ⨆ _ : (P i).Nonempty, Metric.ediam (P i) ^ β) ≤ ε) :
    parabolicHausdorffMeasure d α β A = 0 := by
  rw [parabolicHausdorffMeasure_def]
  refine le_antisymm (iSup₂_le fun δ hδ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨ι, hcnt, P, hcov, hcyl, hdiam, hsum⟩ := h δ hδ ε (ENNReal.coe_pos.2 hε)
  exact (parabolicHausdorffPreMeasure_le_tsum_of_countable d α β δ P hcov hcyl hdiam).trans hsum

/-- Every singleton has zero $\alpha$-parabolic $\beta$-Hausdorff measure (`0 < α`, `0 < β`). -/
theorem parabolicHausdorffMeasure_singleton {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    parabolicHausdorffMeasure d α β ({p} : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) = 0 := by
  refine parabolicHausdorffMeasure_eq_zero_of_forall_cover fun δ hδ ε hε ↦ ?_
  let γ := 1 / max α 1; have hγ_pos : 0 < γ := one_div_pos.2 (lt_max_iff.2 (Or.inr zero_lt_one))
  have h1 : Tendsto (fun c : ℝ ↦ √(1 + d) * c ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((Real.continuous_rpow_const hγ_pos.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow hγ_pos.ne'] using h0.const_mul √(1 + d)
  have htend_diam : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (√(1 + d) * c ^ γ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have htend_pow : Tendsto (fun c : ℝ ↦ ENNReal.ofReal ((√(1 + d) * c ^ γ) ^ β))
      (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun c : ℝ ↦ (√(1 + d) * c ^ γ) ^ β) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hβ.ne'] using
        ((Real.continuous_rpow_const hβ.le).tendsto 0).comp h1
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h2
  obtain ⟨c, ⟨hc_diam, hc_pow⟩, hc_mem⟩ :=
    ((htend_diam.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).and
      (htend_pow.eventually (gt_mem_nhds hε)) |>.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  let P := alphaParabolicCylinder d α (WithLp.ofLp p).1 c (WithLp.ofLp p).2
  have hP_ediam : Metric.ediam P ≤ ENNReal.ofReal (√(1 + d) * c ^ γ) := by
    rw [← ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder d α _ c _).isBounded.ediam_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_; change Metric.diam P ≤ _
    rcases le_or_gt α 1 with hα1 | hα1
    · simpa [γ, max_eq_right hα1] using diam_alphaParabolicCylinder_le_of_le_one hα hα1 _ hc_mem _
    · simpa [γ, max_eq_left hα1.le] using diam_alphaParabolicCylinder_le_of_one_le hα1.le _ hc_mem _
  refine ⟨PUnit, inferInstance, fun _ ↦ P, fun q hq ↦ ?_, fun _ _ ↦ ⟨_, c, _, hc_mem, rfl⟩,
    fun _ ↦ hP_ediam.trans hc_diam.le, ?_⟩
  · rw [mem_singleton_iff.1 hq]; refine mem_iUnion.2 ⟨PUnit.unit, ?_⟩
    rw [mem_alphaParabolicCylinder_iff]
    exact ⟨⟨le_rfl, by linarith [hc_mem.1]⟩,
      fun j ↦ ⟨le_rfl, by linarith [Real.rpow_nonneg hc_mem.1.le (1 / α)]⟩⟩
  · rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    refine iSup_le fun _ ↦ (ENNReal.rpow_le_rpow hP_ediam hβ.le).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hc_mem.1.le _)) hβ.le]
    exact hc_pow.le

/-- The $\alpha$-parabolic $\beta$-Hausdorff content $\Phi_\alpha^\beta(A)$. -/
noncomputable def parabolicHausdorffContent (d : ℕ) (α β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ⨅ (P : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (_ : A ⊆ ⋃ k, P k)
    (_ : ∀ k, (P k).Nonempty → IsAlphaParabolicCylinder d α (P k)),
    ∑' k, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β

theorem parabolicHausdorffContent_def (d : ℕ) (α β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffContent d α β A =
      ⨅ (P : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (_ : A ⊆ ⋃ k, P k)
        (_ : ∀ k, (P k).Nonempty → IsAlphaParabolicCylinder d α (P k)),
        ∑' k, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β := rfl

theorem parabolicHausdorffContent_mono (d : ℕ) (α β : ℝ)
    {A B : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hAB : A ⊆ B) :
    parabolicHausdorffContent d α β A ≤ parabolicHausdorffContent d α β B :=
  iInf_mono fun _ ↦ iInf_mono' fun hcov ↦ ⟨hAB.trans hcov, le_rfl⟩

@[simp]
theorem parabolicHausdorffContent_empty (d : ℕ) (α β : ℝ) :
    parabolicHausdorffContent d α β (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) = 0 :=
  le_antisymm (iInf_le_of_le (fun _ ↦ ∅) <| iInf_le_of_le (empty_subset _) <|
    iInf_le_of_le (fun _ ⟨_, hx⟩ ↦ False.elim hx) <| by simp) bot_le

/-- Content is bounded above by the $\alpha$-parabolic Hausdorff measure. -/
theorem parabolicHausdorffContent_le_measure (d : ℕ) (α β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffContent d α β A ≤ parabolicHausdorffMeasure d α β A :=
  (iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ le_iInf fun _ ↦ le_rfl).trans
    (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ parabolicHausdorffPreMeasure d α β δ A) 1 zero_lt_one)

/-- Null-set equivalence between $\alpha$-parabolic Hausdorff measure and content (`0 ≤ β`). -/
theorem parabolicHausdorffMeasure_eq_zero_iff_content_eq_zero {d : ℕ} {α β : ℝ} (hβ : 0 ≤ β)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffMeasure d α β A = 0 ↔ parabolicHausdorffContent d α β A = 0 := by
  refine ⟨fun h ↦ le_antisymm ((parabolicHausdorffContent_le_measure d α β A).trans h.le) bot_le,
    fun h ↦ ?_⟩
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have h1 : 1 ≤ parabolicHausdorffContent d α 0 A := by
        refine le_iInf₂ fun P hcov ↦ le_iInf fun _ ↦ ?_
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx); have hne : (P k).Nonempty := ⟨x, hk⟩
        calc (1 : ℝ≥0∞) = ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ (0 : ℝ) := by simp [hne]
          _ ≤ ∑' j, ⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ (0 : ℝ) :=
              le_tsum (fun j ↦ ⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ (0 : ℝ)) k
      exact absurd (h1.trans_eq h) (by norm_num)
  · rw [parabolicHausdorffMeasure_def]
    refine le_antisymm (iSup₂_le fun δ hδ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    let η : ℝ≥0∞ := min (ε : ℝ≥0∞) ((ENNReal.ofReal δ) ^ β)
    have hη_pos : 0 < η := lt_min (ENNReal.coe_pos.2 hε)
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hδ) ENNReal.ofReal_ne_top)
    have hlt : parabolicHausdorffContent d α β A < η := h.symm ▸ hη_pos
    simp only [parabolicHausdorffContent_def, iInf_lt_iff] at hlt
    obtain ⟨P, hcov, hcyl, hsum⟩ := hlt
    have hdiam : ∀ k, Metric.ediam (P k) ≤ ENNReal.ofReal δ := fun k ↦ by
      by_cases hk : (P k).Nonempty
      · have hterm : Metric.ediam (P k) ^ β < (ENNReal.ofReal δ) ^ β :=
          calc Metric.ediam (P k) ^ β = ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β := by simp [hk]
            _ ≤ ∑' j, ⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ β :=
                le_tsum (fun j ↦ ⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ β) k
            _ < η := hsum
            _ ≤ (ENNReal.ofReal δ) ^ β := min_le_right _ _
        by_contra! hgt; exact hterm.not_ge (ENNReal.rpow_le_rpow hgt.le hβ)
      · simp [not_nonempty_iff_eq_empty.1 hk]
    have hpre : parabolicHausdorffPreMeasure d α β δ A ≤
        ∑' k, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β :=
      iInf_le_of_le P <| iInf_le_of_le hcov <| iInf_le_of_le hcyl <| iInf_le_of_le hdiam le_rfl
    exact hpre.trans (hsum.le.trans (min_le_left _ _))

end ParabolicMeasure

/-! ### $\alpha$-Parabolic Hausdorff Dimension and Peres--Sousi Scaling -/

section ParabolicDim

/-- The $\alpha$-parabolic Hausdorff dimension $\mathcal{P}^\alpha\text{-}\dim A$. -/
noncomputable def parabolicHausdorffDim (d : ℕ) (α : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ⨅ (β : ℝ≥0) (_ : parabolicHausdorffMeasure d α (β : ℝ) A = 0), (β : ℝ≥0∞)

theorem parabolicHausdorffDim_def (d : ℕ) (α : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A =
      ⨅ (β : ℝ≥0) (_ : parabolicHausdorffMeasure d α (β : ℝ) A = 0), (β : ℝ≥0∞) := rfl

theorem parabolicHausdorffDim_le_of_measure_eq_zero {d : ℕ} {α : ℝ} {β : ℝ≥0}
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (h : parabolicHausdorffMeasure d α (β : ℝ) A = 0) :
    parabolicHausdorffDim d α A ≤ (β : ℝ≥0∞) := iInf₂_le β h

theorem parabolicHausdorffDim_le_ofReal_of_measure_eq_zero {d : ℕ} {α β : ℝ} (hβ : 0 ≤ β)
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (h : parabolicHausdorffMeasure d α β A = 0) :
    parabolicHausdorffDim d α A ≤ ENNReal.ofReal β := by
  lift β to ℝ≥0 using hβ; simpa using parabolicHausdorffDim_le_of_measure_eq_zero h

theorem parabolicHausdorffMeasure_of_dim_lt {d : ℕ} {α : ℝ} {β : ℝ≥0}
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (h : parabolicHausdorffDim d α A < (β : ℝ≥0∞)) :
    parabolicHausdorffMeasure d α (β : ℝ) A = 0 := by
  rw [parabolicHausdorffDim_def] at h
  rcases ENNReal.lt_iff_exists_nnreal_btwn.1 h with ⟨β', hdim_lt, hlt⟩
  contrapose! hdim_lt; refine le_iInf₂ fun γ hγ ↦ ?_; by_contra! hγlt
  exact hdim_lt (le_antisymm ((parabolicHausdorffMeasure_mono_exp
    ((ENNReal.coe_lt_coe.1 hγlt).le.trans (ENNReal.coe_lt_coe.1 hlt).le) A).trans hγ.le) bot_le)

theorem parabolicHausdorffMeasure_of_dim_lt_ofReal {d : ℕ} {α β : ℝ} (hβ : 0 ≤ β)
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (h : parabolicHausdorffDim d α A < ENNReal.ofReal β) :
    parabolicHausdorffMeasure d α β A = 0 := by
  lift β to ℝ≥0 using hβ; exact parabolicHausdorffMeasure_of_dim_lt (by simpa using h)

theorem le_parabolicHausdorffDim_of_measure_ne_zero {d : ℕ} {α : ℝ} {β : ℝ≥0}
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (h : parabolicHausdorffMeasure d α (β : ℝ) A ≠ 0) :
    (β : ℝ≥0∞) ≤ parabolicHausdorffDim d α A :=
  le_of_not_gt <| mt parabolicHausdorffMeasure_of_dim_lt h

theorem parabolicHausdorffMeasure_of_lt_dim {d : ℕ} {α : ℝ} {β : ℝ≥0}
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (h : (β : ℝ≥0∞) < parabolicHausdorffDim d α A) :
    parabolicHausdorffMeasure d α (β : ℝ) A = ⊤ := by
  rcases ENNReal.lt_iff_exists_nnreal_btwn.1 h with ⟨β', hlt, hdim⟩
  exact (parabolicHausdorffMeasure_zero_or_top
    (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hlt)) A).resolve_left fun h0 ↦
    hdim.not_ge (parabolicHausdorffDim_le_of_measure_eq_zero h0)

theorem le_parabolicHausdorffDim_of_measure_eq_top {d : ℕ} {α : ℝ} {β : ℝ≥0}
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (h : parabolicHausdorffMeasure d α (β : ℝ) A = ⊤) :
    (β : ℝ≥0∞) ≤ parabolicHausdorffDim d α A :=
  le_parabolicHausdorffDim_of_measure_ne_zero (h ▸ ENNReal.top_ne_zero)

private lemma parabolicHausdorffDim_eq_iInf_pos (d : ℕ) (α : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A =
      ⨅ (β : ℝ) (_ : 0 < β) (_ : parabolicHausdorffMeasure d α β A = 0), ENNReal.ofReal β := by
  refine le_antisymm (le_iInf₂ fun β hβ ↦ le_iInf fun h0 ↦
    parabolicHausdorffDim_le_ofReal_of_measure_eq_zero hβ.le h0) (le_iInf₂ fun β hβ ↦ ?_)
  by_cases h0 : β = 0
  · subst h0; rw [ENNReal.coe_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; rw [zero_add]
    have hε0 : parabolicHausdorffMeasure d α (ε : ℝ) A = 0 :=
      le_antisymm ((parabolicHausdorffMeasure_mono_exp ε.coe_nonneg A).trans hβ.le) bot_le
    exact (iInf_le_of_le (ε : ℝ) <| iInf_le_of_le hε <| iInf_le_of_le hε0 le_rfl).trans (by simp)
  · have hpos : (0 : ℝ) < (β : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
    exact (iInf_le_of_le (β : ℝ) <| iInf_le_of_le hpos <| iInf_le_of_le hβ le_rfl).trans_eq
      ENNReal.ofReal_coe_nnreal

/-- Set-infimum characterization of `parabolicHausdorffDim` over strictly positive exponents. -/
theorem parabolicHausdorffDim_eq_sInf_pos (d : ℕ) (α : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A =
      sInf (ENNReal.ofReal '' {β : ℝ | 0 < β ∧ parabolicHausdorffMeasure d α β A = 0}) := by
  rw [sInf_image]; simp only [mem_ofPred_eq, iInf_and]
  exact parabolicHausdorffDim_eq_iInf_pos d α A

/-- Supremum characterization of `parabolicHausdorffDim` over nonnegative exponents. -/
theorem parabolicHausdorffDim_eq_iSup_top (d : ℕ) (α : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A =
      ⨆ (β : ℝ≥0) (_ : parabolicHausdorffMeasure d α (β : ℝ) A = ⊤), (β : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup₂_le fun β h ↦ le_parabolicHausdorffDim_of_measure_eq_top h)
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hr with ⟨β, hrb, hbd⟩
  exact hrb.le.trans (le_iSup₂ (f := fun (β : ℝ≥0)
    (_ : parabolicHausdorffMeasure d α (β : ℝ) A = ⊤) ↦ (β : ℝ≥0∞)) β
    (parabolicHausdorffMeasure_of_lt_dim hbd))

/-- Set-supremum characterization of `parabolicHausdorffDim` over strictly positive exponents. -/
theorem parabolicHausdorffDim_eq_sSup_top (d : ℕ) (α : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A =
      sSup (ENNReal.ofReal '' {β : ℝ | 0 < β ∧ parabolicHausdorffMeasure d α β A = ⊤}) := by
  rw [sSup_image]; simp only [mem_ofPred_eq, iSup_and]
  refine le_antisymm ?_ (iSup₂_le fun β hβ ↦ iSup_le fun htop ↦ ?_)
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hr with ⟨β, hrb, hbd⟩
    have hβ_pos : (0 : ℝ) < (β : ℝ) := NNReal.coe_pos.2 (ENNReal.coe_pos.1 (zero_le.trans_lt hrb))
    have h1 : (β : ℝ≥0∞) ≤ ⨆ (_ : parabolicHausdorffMeasure d α (β : ℝ) A = ⊤),
        ENNReal.ofReal (β : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact le_iSup (fun _ : parabolicHausdorffMeasure d α (β : ℝ) A = ⊤ ↦ (β : ℝ≥0∞))
        (parabolicHausdorffMeasure_of_lt_dim hbd)
    exact hrb.le.trans (h1.trans (le_iSup₂ (f := fun b (_ : 0 < b) ↦
      ⨆ (_ : parabolicHausdorffMeasure d α b A = ⊤), ENNReal.ofReal b) (β : ℝ) hβ_pos))
  · lift β to ℝ≥0 using hβ.le; simpa using le_parabolicHausdorffDim_of_measure_eq_top htop

@[gcongr, mono]
theorem parabolicHausdorffDim_mono {d : ℕ} {α : ℝ}
    {A B : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hAB : A ⊆ B) :
    parabolicHausdorffDim d α A ≤ parabolicHausdorffDim d α B := by
  refine iInf₂_mono' fun β hβ ↦ ⟨β, ?_, le_rfl⟩
  exact le_antisymm ((parabolicHausdorffMeasure_mono d α (β : ℝ) hAB).trans hβ.le) bot_le

@[simp]
theorem parabolicHausdorffDim_empty (d : ℕ) (α : ℝ) :
    parabolicHausdorffDim d α (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) = 0 :=
  le_antisymm (parabolicHausdorffDim_le_of_measure_eq_zero (β := 0) (by simp)) bot_le

@[simp]
theorem parabolicHausdorffDim_singleton {d : ℕ} {α : ℝ} (hα : 0 < α)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    parabolicHausdorffDim d α ({p} : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) = 0 := by
  refine le_antisymm ?_ bot_le; rw [parabolicHausdorffDim_eq_iInf_pos]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; rw [zero_add]
  have h0 := parabolicHausdorffMeasure_singleton hα hε p
  exact (iInf_le_of_le (ε : ℝ) <| iInf_le_of_le hε <| iInf_le_of_le h0 le_rfl).trans (by simp)

/-- Countable stability of $\alpha$-parabolic Hausdorff dimension. -/
@[simp]
theorem parabolicHausdorffDim_iUnion {ι : Sort*} [Countable ι] {d : ℕ} {α : ℝ}
    (A : ι → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α (⋃ i, A i) = ⨆ i, parabolicHausdorffDim d α (A i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ parabolicHausdorffDim_mono (subset_iUnion _ _))
  rw [parabolicHausdorffDim_eq_iSup_top]; refine iSup₂_le fun β hβ ↦ ?_; by_contra! hlt
  have h0 : ∀ i, parabolicHausdorffMeasure d α (β : ℝ) (A i) = 0 := fun i ↦
    parabolicHausdorffMeasure_of_dim_lt
      ((le_iSup (fun i ↦ parabolicHausdorffDim d α (A i)) i).trans_lt hlt)
  have hU : parabolicHausdorffMeasure d α (β : ℝ) (⋃ i, A i) = 0 := by
    have : (⋃ i, A i) = ⋃ i : PLift ι, A i.down := by ext x; simp
    rw [this]
    refine le_antisymm ((parabolicHausdorffMeasure_iUnion_le d α (β : ℝ) _).trans ?_) bot_le
    simp [h0]
  exact ENNReal.zero_ne_top (hU.symm.trans hβ)

@[simp]
theorem parabolicHausdorffDim_union {d : ℕ} {α : ℝ}
    (A B : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α (A ∪ B) =
      max (parabolicHausdorffDim d α A) (parabolicHausdorffDim d α B) := by
  rw [union_eq_iUnion, parabolicHausdorffDim_iUnion, iSup_bool_eq, cond, cond]

/-- Peres--Sousi $H$-parabolic $\beta$-Hausdorff content $\Psi_H^\beta(A)$. -/
noncomputable def peresSousiContent (d : ℕ) (H β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (ℝ × ℝ × EuclideanSpace ℝ (Fin d)))
    (_ : ∀ k p, u k = some p → p.2.1 ∈ Ioc 0 1)
    (_ : A ⊆ ⋃ k, (u k).elim ∅ fun p ↦ alphaParabolicCylinder d (1 / H) p.1 p.2.1 p.2.2),
    ∑' k, (u k).elim 0 fun p ↦ (ENNReal.ofReal p.2.1) ^ β

theorem peresSousiContent_def (d : ℕ) (H β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    peresSousiContent d H β A =
      ⨅ (u : ℕ → Option (ℝ × ℝ × EuclideanSpace ℝ (Fin d)))
        (_ : ∀ k p, u k = some p → p.2.1 ∈ Ioc 0 1)
        (_ : A ⊆ ⋃ k, (u k).elim ∅ fun p ↦ alphaParabolicCylinder d (1 / H) p.1 p.2.1 p.2.2),
        ∑' k, (u k).elim 0 fun p ↦ (ENNReal.ofReal p.2.1) ^ β := rfl

theorem peresSousiContent_mono (d : ℕ) (H β : ℝ)
    {A B : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hAB : A ⊆ B) :
    peresSousiContent d H β A ≤ peresSousiContent d H β B :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hcov ↦ ⟨hAB.trans hcov, le_rfl⟩

@[simp]
theorem peresSousiContent_empty (d : ℕ) (H β : ℝ) :
    peresSousiContent d H β (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) = 0 :=
  le_antisymm (iInf_le_of_le (fun _ ↦ none) <| iInf_le_of_le (fun _ _ h ↦ by simp at h) <|
    iInf_le_of_le (empty_subset _) <| by simp) bot_le

/-- Antitonicity of `MeasureTheory.peresSousiContent` in `β`. -/
theorem peresSousiContent_mono_exp {d : ℕ} {H β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    peresSousiContent d H β₂ A ≤ peresSousiContent d H β₁ A := by
  refine iInf_mono fun u ↦ iInf_mono fun hu ↦ iInf_mono fun _ ↦ tsum_le_tsum fun k ↦ ?_
  cases h : u k with
  | none => simp
  | some p => exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.2 (hu k p h).2) hβ

/-- Peres--Sousi $H$-parabolic Hausdorff dimension $\dim_{\Psi, H}(A)$. -/
noncomputable def peresSousiDim (d : ℕ) (H : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ⨅ (β : ℝ≥0) (_ : peresSousiContent d H (β : ℝ) A = 0), (β : ℝ≥0∞)

theorem peresSousiDim_def (d : ℕ) (H : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    peresSousiDim d H A =
      ⨅ (β : ℝ≥0) (_ : peresSousiContent d H (β : ℝ) A = 0), (β : ℝ≥0∞) := rfl

/-- Lower bound for Peres--Sousi content by $\alpha$-parabolic content (`[NeZero d]`). -/
theorem peresSousiContent_le_parabolicHausdorffContent {d : ℕ} [NeZero d] {H β : ℝ}
    (hβ : 0 ≤ β) (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    peresSousiContent d H (H * β) A ≤ parabolicHausdorffContent d (1 / H) β A := by
  classical
  refine le_iInf₂ fun P hcov ↦ le_iInf fun hcyl ↦ ?_
  choose t c x hc hP using fun k (hk : (P k).Nonempty) ↦ hcyl k hk
  let u : ℕ → Option (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) := fun k ↦
    if hk : (P k).Nonempty then some (t k hk, c k hk, x k hk) else none
  have hu : ∀ k p, u k = some p → p.2.1 ∈ Ioc 0 1 := fun k p hkp ↦ by
    dsimp only [u] at hkp; split_ifs at hkp with hk
    cases hkp; exact hc k hk
  have hucov : A ⊆ ⋃ k, (u k).elim ∅ fun p ↦ alphaParabolicCylinder d (1 / H) p.1 p.2.1 p.2.2 :=
    hcov.trans <| iUnion_mono fun k ↦ by
      dsimp only [u]; split_ifs with hk
      · rw [Option.elim_some, ← hP k hk]
      · simp [not_nonempty_iff_eq_empty.1 hk]
  have hle : peresSousiContent d H (H * β) A ≤
      ∑' k, (u k).elim 0 fun p ↦ (ENNReal.ofReal p.2.1) ^ (H * β) :=
    iInf_le_of_le u <| iInf_le_of_le hu <| iInf_le_of_le hucov le_rfl
  refine hle.trans (tsum_le_tsum fun k ↦ ?_)
  dsimp only [u]; split_ifs with hk
  · rw [Option.elim_some, iSup_pos hk]
    have hdiam : (ENNReal.ofReal (c k hk)) ^ H ≤ Metric.ediam (P k) := by
      rw [ENNReal.ofReal_rpow_of_pos (hc k hk).1, ← ENNReal.ofReal_toReal (hcyl k hk).ediam_ne_top]
      refine ENNReal.ofReal_le_ofReal ?_; change _ ≤ Metric.diam (P k); rw [hP k hk]
      simpa [one_div_one_div] using
        rpow_le_diam_alphaParabolicCylinder (d := d) (α := 1 / H) (t k hk) (hc k hk).1.le (x k hk)
    calc (ENNReal.ofReal (c k hk)) ^ (H * β) = ((ENNReal.ofReal (c k hk)) ^ H) ^ β := by
          rw [ENNReal.rpow_mul]
      _ ≤ Metric.ediam (P k) ^ β := ENNReal.rpow_le_rpow hdiam hβ
  · simp

/-- Upper bound for $\alpha$-parabolic content by a multiple of Peres--Sousi content
(`0 < H ≤ 1`). -/
theorem parabolicHausdorffContent_le_mul_peresSousiContent {d : ℕ} {H β : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1) (hβ : 0 ≤ β)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffContent d (1 / H) β A ≤
      (ENNReal.ofReal √(1 + d)) ^ β * peresSousiContent d H (H * β) A := by
  let C : ℝ≥0∞ := (ENNReal.ofReal √(1 + d)) ^ β
  have hC0 : C ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hCtop : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hβ ENNReal.ofReal_ne_top
  rw [peresSousiContent_def, ENNReal.mul_iInf_of_ne hC0 hCtop]; refine le_iInf fun u ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hC0 hCtop]; refine le_iInf fun hu ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hC0 hCtop]; refine le_iInf fun hucov ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  let P := fun k ↦ (u k).elim ∅ fun p ↦ alphaParabolicCylinder d (1 / H) p.1 p.2.1 p.2.2
  have hcyl : ∀ k, (P k).Nonempty → IsAlphaParabolicCylinder d (1 / H) (P k) := fun k hk ↦ by
    cases hk_u : u k with
    | none => simp [P, hk_u] at hk
    | some p => exact ⟨p.1, p.2.1, p.2.2, hu k p hk_u, by simp [P, hk_u]⟩
  have hle : parabolicHausdorffContent d (1 / H) β A ≤
      ∑' k, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β :=
    iInf_le_of_le P <| iInf_le_of_le hucov <| iInf_le_of_le hcyl le_rfl
  refine hle.trans (tsum_le_tsum fun k ↦ ?_)
  cases hk_u : u k with
  | none => simp [P, hk_u]
  | some p =>
    dsimp only [P]; rw [hk_u, Option.elim_some,
      iSup_pos (alphaParabolicCylinder_nonempty (hu k p hk_u).1.le p.2.2)]
    have hdiam : Metric.ediam (alphaParabolicCylinder d (1 / H) p.1 p.2.1 p.2.2) ≤
        ENNReal.ofReal √(1 + d) * (ENNReal.ofReal p.2.1) ^ H := by
      rw [← ENNReal.ofReal_toReal
          (isCompact_alphaParabolicCylinder _ _ _ _ _).isBounded.ediam_ne_top,
        ENNReal.ofReal_rpow_of_pos (hu k p hk_u).1, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_; change Metric.diam _ ≤ _
      simpa [one_div_one_div] using
        diam_alphaParabolicCylinder_le_of_one_le ((one_le_div hH0).2 hH1) p.1 (hu k p hk_u) p.2.2
    calc Metric.ediam (alphaParabolicCylinder d (1 / H) p.1 p.2.1 p.2.2) ^ β
        ≤ (ENNReal.ofReal √(1 + d) * (ENNReal.ofReal p.2.1) ^ H) ^ β :=
          ENNReal.rpow_le_rpow hdiam hβ
      _ = C * ((ENNReal.ofReal p.2.1) ^ H) ^ β := ENNReal.mul_rpow_of_nonneg _ _ hβ
      _ = C * (ENNReal.ofReal p.2.1) ^ (H * β) := by rw [ENNReal.rpow_mul]

/-- Null-set equivalence between $\alpha$-parabolic and Peres--Sousi contents (`0 < H ≤ 1`). -/
theorem parabolicHausdorffContent_eq_zero_iff_peresSousiContent_eq_zero {d : ℕ} [NeZero d]
    {H β : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (hβ : 0 ≤ β)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffContent d (1 / H) β A = 0 ↔ peresSousiContent d H (H * β) A = 0 :=
  ⟨fun h ↦ le_antisymm ((peresSousiContent_le_parabolicHausdorffContent hβ A).trans h.le) bot_le,
    fun h ↦ le_antisymm ((parabolicHausdorffContent_le_mul_peresSousiContent hH0 hH1 hβ A).trans
      (by simp [h])) bot_le⟩

/-- Peres--Sousi dimension scaling (`0 < H ≤ 1`, `[NeZero d]`). -/
theorem parabolicHausdorffDim_eq_div_peresSousiDim {d : ℕ} [NeZero d] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d (1 / H) A = ENNReal.ofReal (1 / H) * peresSousiDim d H A := by
  let h : ℝ≥0 := Real.toNNReal H
  have hh : (h : ℝ) = H := Real.coe_toNNReal H hH0.le
  have hh0 : h ≠ 0 := by rw [← NNReal.coe_ne_zero, hh]; exact hH0.ne'
  have hinv_ne0 : ENNReal.ofReal (1 / H) ≠ 0 := (ENNReal.ofReal_pos.2 (one_div_pos.2 hH0)).ne'
  have hinv_top : ENNReal.ofReal (1 / H) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [peresSousiDim_def, ENNReal.mul_iInf_of_ne hinv_ne0 hinv_top]
  simp_rw [ENNReal.mul_iInf_of_ne hinv_ne0 hinv_top]
  refine le_antisymm (le_iInf₂ fun γ hγ ↦ ?_) (le_iInf₂ fun β hβ ↦ ?_)
  · let β : ℝ≥0 := γ / h
    have hmul : H * (β : ℝ) = (γ : ℝ) := by rw [← hh, ← NNReal.coe_mul, mul_div_cancel₀ γ hh0]
    have h1 : parabolicHausdorffContent d (1 / H) (β : ℝ) A = 0 :=
      (parabolicHausdorffContent_eq_zero_iff_peresSousiContent_eq_zero hH0 hH1 β.val_nonneg A).2
        (by simpa [hmul] using hγ)
    have h0 : parabolicHausdorffMeasure d (1 / H) (β : ℝ) A = 0 :=
      (parabolicHausdorffMeasure_eq_zero_iff_content_eq_zero (d := d) (α :=
        1 / H) β.val_nonneg A).2 h1
    refine (parabolicHausdorffDim_le_of_measure_eq_zero h0).trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (one_div_nonneg.2 hH0.le)]
    congr 1; dsimp [β]; rw [hh, div_eq_mul_inv, mul_comm, one_div]
  · let γ : ℝ≥0 := h * β
    have hγ0 : peresSousiContent d H (γ : ℝ) A = 0 := by
      simpa [γ, NNReal.coe_mul, hh] using
        (parabolicHausdorffContent_eq_zero_iff_peresSousiContent_eq_zero hH0 hH1 β.val_nonneg A).1
          ((parabolicHausdorffMeasure_eq_zero_iff_content_eq_zero (d := d) (α := 1 / H)
            β.val_nonneg A).1 hβ)
    have hle : (⨅ γ : ℝ≥0, ⨅ (_ : peresSousiContent d H (γ : ℝ) A = 0),
        ENNReal.ofReal (1 / H) * (γ : ℝ≥0∞)) ≤ ENNReal.ofReal (1 / H) * (γ : ℝ≥0∞) :=
      iInf_le_of_le γ <| iInf_le_of_le hγ0 le_rfl
    refine hle.trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (one_div_nonneg.2 hH0.le)]
    congr 1; dsimp [γ]; rw [hh]; field_simp [hH0.ne']

end ParabolicDim

end MeasureTheory
