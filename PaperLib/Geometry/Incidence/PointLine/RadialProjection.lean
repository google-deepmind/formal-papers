/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.RadialProjection.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import PaperLib.Analysis.TwoEndsFurstenberg.FurstenbergSet
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Continuous Euclidean Radial Projections and Exceptional-Set Conjectures

Open Liu–Orponen and supercritical Hausdorff-dimension exceptional-set conjectures formulated as
`Prop` predicates on the canonical Euclidean radial projection `EuclideanSpace.radialProjSet`,
together with unconditional base cases and affine-subspace sharpness witnesses:

- **Canonical open conjectures**: `EuclideanSpace.LiuOrponenConjectureAt`,
  `EuclideanSpace.LiuOrponenConjecture`, `EuclideanSpace.SupercriticalRadialProjConjectureAt`, and
  `EuclideanSpace.SupercriticalRadialProjConjecture`, together with unfolding, `iff`, and
  positive-threshold equivalences.
- **Unconditional base cases and affine-subspace sharpness**:
  `EuclideanSpace.liuOrponenConjectureAt_zero`, `EuclideanSpace.liuOrponenConjectureAt_of_dim_one`,
  `EuclideanSpace.supercriticalRadialProjConjectureAt_of_nonpos`,
  `EuclideanSpace.supercriticalRadialProjConjectureAt_dim_one`,
  `EuclideanSpace.radialProjSet_image_coe_subset_direction_inter_sphere`,
  `EuclideanSpace.dimH_radialProjSet_le_pred_of_subset_affineSubspace`,
  `EuclideanSpace.le_dimH_exceptionalSet_affineSubspace`, and
  `EuclideanSpace.le_dimH_exceptionalSet_coordSubspace`.

## Main declarations

- `EuclideanSpace.LiuOrponenConjectureAt`, `EuclideanSpace.LiuOrponenConjecture`,
  `EuclideanSpace.liuOrponenConjectureAt_def`, `EuclideanSpace.liuOrponenConjecture_def`,
  `EuclideanSpace.liuOrponenConjectureAt_iff`, `EuclideanSpace.liuOrponenConjecture_iff`,
  `EuclideanSpace.liuOrponenConjectureAt_pos_iff`.
- `EuclideanSpace.SupercriticalRadialProjConjectureAt`,
  `EuclideanSpace.SupercriticalRadialProjConjecture`,
  `EuclideanSpace.supercriticalRadialProjConjectureAt_def`,
  `EuclideanSpace.supercriticalRadialProjConjecture_def`,
  `EuclideanSpace.supercriticalRadialProjConjectureAt_iff`,
  `EuclideanSpace.supercriticalRadialProjConjecture_iff`.
- `EuclideanSpace.liuOrponenConjectureAt_zero`,
  `EuclideanSpace.liuOrponenConjectureAt_of_dim_one`,
  `EuclideanSpace.supercriticalRadialProjConjectureAt_of_nonpos`,
  `EuclideanSpace.supercriticalRadialProjConjectureAt_dim_one`.
- `EuclideanSpace.radialProjSet_image_coe_subset_direction_inter_sphere`,
  `EuclideanSpace.dimH_radialProjSet_le_pred_of_subset_affineSubspace`,
  `EuclideanSpace.le_dimH_exceptionalSet_affineSubspace`,
  `EuclideanSpace.le_dimH_exceptionalSet_coordSubspace`.

## References

* Ben Lund, Thang Pham, Vu Thi Huong Thu, *Radial projection theorems in finite spaces*,
  arXiv:2205.07431 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal

namespace EuclideanSpace

/-! ### 1. Canonical Open Liu–Orponen and Supercritical Radial Projection Conjectures -/

section LiuOrponenConjecture

/-- **Liu–Orponen radial projection conjecture at `(d, k)`**: for any measurable set
`E ⊆ ℝ^d` with `(k : ℝ) - 1 < (dimH E).toReal` and `dimH E ≤ k`, the exceptional set
`{y ∈ ℝ^d | dimH (radialProjSet y E) < dimH E}` has Hausdorff dimension at most `k`. -/
def LiuOrponenConjectureAt (d k : ℕ) : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
    (k : ℝ) - 1 < (dimH E).toReal → dimH E ≤ (k : ℝ≥0∞) →
    dimH {y : EuclideanSpace ℝ (Fin d) | dimH (radialProjSet y E) < dimH E} ≤ (k : ℝ≥0∞)

/-- **Liu–Orponen radial projection conjecture**: `LiuOrponenConjectureAt d k` holds for all
dimensions `d ≥ 1` and all `k < d`. -/
def LiuOrponenConjecture : Prop :=
  ∀ d k : ℕ, 1 ≤ d → k < d → LiuOrponenConjectureAt d k

/-- Unfolding lemma for `EuclideanSpace.LiuOrponenConjectureAt`. -/
theorem liuOrponenConjectureAt_def (d k : ℕ) :
    LiuOrponenConjectureAt d k =
      (∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
        (k : ℝ) - 1 < (dimH E).toReal → dimH E ≤ (k : ℝ≥0∞) →
        dimH {y : EuclideanSpace ℝ (Fin d) | dimH (radialProjSet y E) < dimH E} ≤
          (k : ℝ≥0∞)) := by
  unfold LiuOrponenConjectureAt
  rfl

/-- Unfolding lemma for `EuclideanSpace.LiuOrponenConjecture`. -/
theorem liuOrponenConjecture_def :
    LiuOrponenConjecture =
      (∀ d k : ℕ, 1 ≤ d → k < d → LiuOrponenConjectureAt d k) := by
  unfold LiuOrponenConjecture
  rfl

/-- Characterization of `EuclideanSpace.LiuOrponenConjectureAt`. -/
@[simp, grind =]
theorem liuOrponenConjectureAt_iff (d k : ℕ) :
    LiuOrponenConjectureAt d k ↔
      ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
        (k : ℝ) - 1 < (dimH E).toReal → dimH E ≤ (k : ℝ≥0∞) →
        dimH {y : EuclideanSpace ℝ (Fin d) | dimH (radialProjSet y E) < dimH E} ≤
          (k : ℝ≥0∞) := by
  unfold LiuOrponenConjectureAt
  exact Iff.rfl

/-- Characterization of `EuclideanSpace.LiuOrponenConjecture`. -/
@[simp, grind =]
theorem liuOrponenConjecture_iff :
    LiuOrponenConjecture ↔ ∀ d k : ℕ, 1 ≤ d → k < d → LiuOrponenConjectureAt d k := by
  unfold LiuOrponenConjecture
  exact Iff.rfl

/-- For `k ≥ 1`, `(k : ℝ) - 1 < (dimH E).toReal` is equivalent to
`((k - 1 : ℕ) : ℝ≥0∞) < dimH E`. -/
theorem liuOrponenConjectureAt_pos_iff {d k : ℕ} (hk : 1 ≤ k) :
    LiuOrponenConjectureAt d k ↔
      ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
        ((k - 1 : ℕ) : ℝ≥0∞) < dimH E → dimH E ≤ (k : ℝ≥0∞) →
        dimH {y : EuclideanSpace ℝ (Fin d) | dimH (radialProjSet y E) < dimH E} ≤
          (k : ℝ≥0∞) := by
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hofReal : ((k - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) - 1) := by
    rw [← hcast, ENNReal.ofReal_natCast]
  have hiff : ∀ E : Set (EuclideanSpace ℝ (Fin d)),
      (k : ℝ) - 1 < (dimH E).toReal ↔ ((k - 1 : ℕ) : ℝ≥0∞) < dimH E := by
    intro E
    rw [hofReal]
    have hnonneg : 0 ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    constructor
    · intro hlt
      rw [← ENNReal.ofReal_toReal (Real.dimH_ne_top E)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hnonneg hlt)).mpr hlt
    · intro hlt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mp
        (by simpa [ENNReal.ofReal_toReal (Real.dimH_ne_top E)] using hlt)
  simp only [liuOrponenConjectureAt_iff, hiff]

/-- **Supercritical Euclidean radial projection conjecture at `(d, s)`** (Lund–Pham–Thu 2025,
*Proc. Amer. Math. Soc.*): for any Borel set `E ⊆ ℝ^d` with `d - 1 < (dimH E).toReal` and real
threshold `s ≤ d - 1`, every nonempty exceptional locus
`{y ∈ ℝ^d | (dimH (radialProjSet y E)).toReal < s}` has Hausdorff dimension at most
`d - 1 + s - (dimH E).toReal` (and is empty whenever `d - 1 + s - (dimH E).toReal < 0`). -/
def SupercriticalRadialProjConjectureAt (d : ℕ) (s : ℝ) : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
    (d : ℝ) - 1 < (dimH E).toReal →
    {y : EuclideanSpace ℝ (Fin d) | (dimH (radialProjSet y E)).toReal < s}.Nonempty →
    (dimH {y : EuclideanSpace ℝ (Fin d) | (dimH (radialProjSet y E)).toReal < s}).toReal ≤
      (d : ℝ) - 1 + s - (dimH E).toReal

/-- **Supercritical Euclidean radial projection conjecture** (Lund–Pham–Thu 2025,
*Proc. Amer. Math. Soc.*): `SupercriticalRadialProjConjectureAt d s` holds for all dimensions
`d ≥ 1` and all real thresholds `s ≤ d - 1`. -/
def SupercriticalRadialProjConjecture : Prop :=
  ∀ (d : ℕ) (s : ℝ), 1 ≤ d → s ≤ (d : ℝ) - 1 → SupercriticalRadialProjConjectureAt d s

/-- Unfolding lemma for `EuclideanSpace.SupercriticalRadialProjConjectureAt`. -/
theorem supercriticalRadialProjConjectureAt_def (d : ℕ) (s : ℝ) :
    SupercriticalRadialProjConjectureAt d s =
      (∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
        (d : ℝ) - 1 < (dimH E).toReal →
        {y : EuclideanSpace ℝ (Fin d) | (dimH (radialProjSet y E)).toReal < s}.Nonempty →
        (dimH {y : EuclideanSpace ℝ (Fin d) | (dimH (radialProjSet y E)).toReal < s}).toReal ≤
          (d : ℝ) - 1 + s - (dimH E).toReal) := by
  unfold SupercriticalRadialProjConjectureAt
  rfl

/-- Unfolding lemma for `EuclideanSpace.SupercriticalRadialProjConjecture`. -/
theorem supercriticalRadialProjConjecture_def :
    SupercriticalRadialProjConjecture =
      (∀ (d : ℕ) (s : ℝ), 1 ≤ d → s ≤ (d : ℝ) - 1 →
        SupercriticalRadialProjConjectureAt d s) := by
  unfold SupercriticalRadialProjConjecture
  rfl

/-- Characterization of `EuclideanSpace.SupercriticalRadialProjConjectureAt`. -/
@[simp, grind =]
theorem supercriticalRadialProjConjectureAt_iff (d : ℕ) (s : ℝ) :
    SupercriticalRadialProjConjectureAt d s ↔
      ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
        (d : ℝ) - 1 < (dimH E).toReal →
        {y : EuclideanSpace ℝ (Fin d) | (dimH (radialProjSet y E)).toReal < s}.Nonempty →
        (dimH {y : EuclideanSpace ℝ (Fin d) | (dimH (radialProjSet y E)).toReal < s}).toReal ≤
          (d : ℝ) - 1 + s - (dimH E).toReal := by
  unfold SupercriticalRadialProjConjectureAt
  exact Iff.rfl

/-- Characterization of `EuclideanSpace.SupercriticalRadialProjConjecture`. -/
@[simp, grind =]
theorem supercriticalRadialProjConjecture_iff :
    SupercriticalRadialProjConjecture ↔
      ∀ (d : ℕ) (s : ℝ), 1 ≤ d → s ≤ (d : ℝ) - 1 →
        SupercriticalRadialProjConjectureAt d s := by
  unfold SupercriticalRadialProjConjecture
  exact Iff.rfl

end LiuOrponenConjecture

/-! ### 2. Unconditional Base Cases and Affine-Subspace Sharpness -/

section BaseCasesAndSharpness

/-- Unconditional $k = 0$ base case of the Liu–Orponen conjecture in every dimension `d`. -/
theorem liuOrponenConjectureAt_zero (d : ℕ) : LiuOrponenConjectureAt d 0 := by
  intro E _ _ hle
  have hdim0 : dimH E = 0 := nonpos_iff_eq_zero.mp (by simpa using hle)
  rw [MeasureTheory.dimH_radialProj_lt_self_eq_zero_of_dimH_eq_zero hdim0]
  exact bot_le

/-- Unconditional $d = 1$ case of the Liu–Orponen conjecture (`k < 1` forces `k = 0`). -/
theorem liuOrponenConjectureAt_of_dim_one {k : ℕ} (hk : k < 1) :
    LiuOrponenConjectureAt 1 k := by
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  exact liuOrponenConjectureAt_zero 1

/-- Unconditional nonpositive-threshold base case (`s ≤ 0`) of
`SupercriticalRadialProjConjectureAt`: since `(dimH _).toReal ≥ 0`, the strict sublevel locus
`{y | (dimH (radialProjSet y E)).toReal < s}` is empty. -/
theorem supercriticalRadialProjConjectureAt_of_nonpos (d : ℕ) {s : ℝ} (hs : s ≤ 0) :
    SupercriticalRadialProjConjectureAt d s := by
  intro E _ _ ⟨y, hy⟩
  exact absurd (hy.trans_le hs) (not_lt.mpr ENNReal.toReal_nonneg)

/-- Unconditional $d = 1$ case of `SupercriticalRadialProjConjectureAt`: `s ≤ 1 - 1` forces
`s ≤ 0`. -/
theorem supercriticalRadialProjConjectureAt_dim_one (s : ℝ) (hs : s ≤ (1 : ℝ) - 1) :
    SupercriticalRadialProjConjectureAt 1 s :=
  supercriticalRadialProjConjectureAt_of_nonpos 1 (by linarith)

/-- If `E` lies in an affine subspace `F` and `y ∈ F`, then the ambient image of
`radialProjSet y E` lies in `F.direction ∩ Metric.sphere 0 1`. -/
theorem radialProjSet_image_coe_subset_direction_inter_sphere {d : ℕ}
    {F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hEF : E ⊆ (F : Set (EuclideanSpace ℝ (Fin d)))) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ F) :
    Subtype.val '' radialProjSet y E ⊆
      (F.direction : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [image_coe_radialProjSet]
  rintro _ ⟨x, ⟨hxE, hxy⟩, rfl⟩
  refine ⟨?_, radialProj_mem_sphere_of_ne hxy⟩
  rw [radialProj_def]
  exact F.direction.smul_mem _ (AffineSubspace.vsub_mem_direction (hEF hxE) hy)

/-- If `E` is contained in a `k`-dimensional affine subspace `F` (`k ≥ 1`) and `y ∈ F`, then
`dimH (radialProjSet y E) ≤ k - 1`. -/
theorem dimH_radialProjSet_le_pred_of_subset_affineSubspace {d k : ℕ} (hk : 1 ≤ k)
    {F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ F.direction = k) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hEF : E ⊆ (F : Set (EuclideanSpace ℝ (Fin d)))) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ F) :
    dimH (radialProjSet y E) ≤ ((k - 1 : ℕ) : ℝ≥0∞) := by
  have himg : (F.direction : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =
      Subtype.val '' Metric.sphere (0 : F.direction) 1 := by
    ext u
    simp only [mem_inter_iff, SetLike.mem_coe, Metric.mem_sphere, dist_zero_right, mem_image,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  have : Nontrivial F.direction := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
  have : Module.Finite ℝ F.direction := Module.finite_of_finrank_pos (by rw [hdim]; omega)
  calc dimH (radialProjSet y E)
      = dimH (Subtype.val '' radialProjSet y E) :=
        (MeasureTheory.dimH_image_coe_radialProjSet y E).symm
    _ ≤ dimH ((F.direction : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        dimH_mono (radialProjSet_image_coe_subset_direction_inter_sphere hEF hy)
    _ = dimH (Subtype.val '' Metric.sphere (0 : F.direction) 1) := by rw [himg]
    _ = dimH (Metric.sphere (0 : F.direction) 1) := isometry_subtypeVal.dimH_image _
    _ = ((Module.finrank ℝ F.direction - 1 : ℕ) : ℝ≥0∞) :=
        MeasureTheory.dimH_sphere_eq (0 : F.direction) zero_lt_one
    _ = ((k - 1 : ℕ) : ℝ≥0∞) := by rw [hdim]

/-- Affine-subspace sharpness witness: every `k`-dimensional affine subspace `F ⊆ ℝ^d` (`k ≥ 1`)
is a Borel measurable set of Hausdorff dimension `k` such that every `y ∈ F` satisfies
`dimH (radialProjSet y F) < dimH F`, whence `(k : ℝ≥0∞) ≤ dimH {y | dimH (radialProjSet y F) <
dimH F}`. -/
theorem le_dimH_exceptionalSet_affineSubspace {d k : ℕ} (hk : 1 ≤ k)
    {F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ F.direction = k) :
    MeasurableSet (F : Set (EuclideanSpace ℝ (Fin d))) ∧
      dimH (F : Set (EuclideanSpace ℝ (Fin d))) = (k : ℝ≥0∞) ∧
      (k : ℝ≥0∞) ≤
        dimH {y : EuclideanSpace ℝ (Fin d) |
          dimH (radialProjSet y (F : Set (EuclideanSpace ℝ (Fin d)))) <
            dimH (F : Set (EuclideanSpace ℝ (Fin d)))} := by
  have hbot : F ≠ ⊥ := by
    intro h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hdim
    omega
  have hne : (F : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    (AffineSubspace.nonempty_iff_ne_bot F).mpr hbot
  obtain ⟨x₀, hx₀⟩ := hne
  have : Module.Finite ℝ F.direction := Module.finite_of_finrank_pos (by rw [hdim]; omega)
  have hdir_closed : IsClosed (F.direction : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.isClosed_of_finiteDimensional F.direction
  have hF_eq : (F : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ x - x₀) ⁻¹' (F.direction : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [SetLike.mem_coe, mem_preimage]
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x).symm
  have hmeas : MeasurableSet (F : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hF_eq]
    exact (hdir_closed.preimage (continuous_id.sub continuous_const)).measurableSet
  have hdimF : dimH (F : Set (EuclideanSpace ℝ (Fin d))) = (k : ℝ≥0∞) := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan F.convex ⟨x₀, hx₀⟩,
      ← _root_.direction_affineSpan (k := ℝ), AffineSubspace.affineSpan_coe F, hdim]
  have hsub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {y : EuclideanSpace ℝ (Fin d) |
        dimH (radialProjSet y (F : Set (EuclideanSpace ℝ (Fin d)))) <
          dimH (F : Set (EuclideanSpace ℝ (Fin d)))} := by
    intro y hy
    have hle := dimH_radialProjSet_le_pred_of_subset_affineSubspace hk hdim Subset.rfl hy
    have hklt : ((k - 1 : ℕ) : ℝ≥0∞) < (k : ℝ≥0∞) := by
      exact_mod_cast Nat.sub_lt hk zero_lt_one
    rw [hdimF]
    exact hle.trans_lt hklt
  refine ⟨hmeas, hdimF, ?_⟩
  calc (k : ℝ≥0∞)
      = dimH (F : Set (EuclideanSpace ℝ (Fin d))) := hdimF.symm
    _ ≤ dimH {y : EuclideanSpace ℝ (Fin d) |
          dimH (radialProjSet y (F : Set (EuclideanSpace ℝ (Fin d)))) <
            dimH (F : Set (EuclideanSpace ℝ (Fin d)))} := dimH_mono hsub

/-- Coordinate-subspace sharpness witness for `1 ≤ k < d`: wraps
`MeasureTheory.le_dimH_radialProj_exceptional_coordSubspace`. -/
theorem le_dimH_exceptionalSet_coordSubspace {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    let E : Set (EuclideanSpace ℝ (Fin d)) :=
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, k ≤ (i : ℕ) → x i = 0}
    MeasurableSet E ∧ dimH E = (k : ℝ≥0∞) ∧
      (k : ℝ≥0∞) ≤
        dimH {y : EuclideanSpace ℝ (Fin d) | dimH (radialProjSet y E) < dimH E} :=
  MeasureTheory.le_dimH_radialProj_exceptional_coordSubspace hk1 hkd

end BaseCasesAndSharpness

end EuclideanSpace
