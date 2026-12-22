module

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.FixedPoint.TailConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Metric Subregularity, Closed Affine Sets, and Geometric Rate Transfer

This module develops foundational metric-subregularity and Fejér-monotonicity tools for fixed-point
and proximal algorithms:

- `VariationalAnalysis.IsMetricallySubregularWithAt`,
  `VariationalAnalysis.IsMetricallySubregularAt`, and `VariationalAnalysis.subregModulus`:
  neighborhood and closed-ball characterizations guarding Mathlib's totalized
  `Metric.infDist · ∅ = 0` convention via explicit nonemptiness `(F x).Nonempty` or
  `Metric.infEDist`.
- `Optimization.IsAffineSet`: nonempty subsets closed under affine combinations
  `t • x + (1 - t) • y`, direction submodules, convexity, closedness of the direction when `C` is
  closed, affine projection additivity
  `nearestPointProj C (x + v) = nearestPointProj C x + direction.starProjection v`, and invariance
  of `nearestPointProj C` under Fejér steps (`[BC2017, Proposition 5.9(ii)]`).
- Geometric / R-linear convergence (`Metric.IsFejerMonotone.exists_mem_and_dist_le_two_mul_pow`):
  tail geometric contraction of `Metric.infDist (x k) C` for a Fejér monotone sequence wrt a
  nonempty closed set `C` in a complete metric space implies `x k → xHat ∈ C` with quantitative
  bound `dist (x k) xHat ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C` (`[BC2017, Theorem 5.12]`).
- Positive and negative witnesses on `ℝ` for metric subregularity.

## Main declarations

- `VariationalAnalysis.IsMetricallySubregularWithAt`,
  `VariationalAnalysis.isMetricallySubregularWithAt_def`,
  `VariationalAnalysis.isMetricallySubregularWithAt_iff`,
  `VariationalAnalysis.isMetricallySubregularWithAt_iff_closedBall`,
  `VariationalAnalysis.IsMetricallySubregularWithAt.mono_const`,
  `VariationalAnalysis.IsMetricallySubregularWithAt.infEDist_le_mul`,
  `VariationalAnalysis.IsMetricallySubregularAt`,
  `VariationalAnalysis.isMetricallySubregularAt_def`,
  `VariationalAnalysis.isMetricallySubregularAt_iff`,
  `VariationalAnalysis.isMetricallySubregularAt_iff_exists_pos_closedBall`,
  `VariationalAnalysis.subregModulus`, `VariationalAnalysis.subregModulus_def`,
  `VariationalAnalysis.subregModulus_le_ofReal`,
  `VariationalAnalysis.subregModulus_eq_top_iff`,
  `VariationalAnalysis.subregModulus_lt_top_iff`.
- `Optimization.IsAffineSet`, `Optimization.isAffineSet_def`, `Optimization.isAffineSet_iff`,
  `Optimization.IsAffineSet.nonempty`, `Optimization.IsAffineSet.convex`,
  `Optimization.IsAffineSet.direction`, `Optimization.IsAffineSet.mem_direction_iff`,
  `Optimization.IsAffineSet.isClosed_direction`,
  `Optimization.IsAffineSet.hasOrthogonalProjection_direction`,
  `Optimization.IsAffineSet.sub_nearestPointProj_mem_orthogonal`,
  `Optimization.IsAffineSet.nearestPointProj_add`,
  `Optimization.IsAffineSet.nearestPointProj_eq_of_dist_le`,
  `Optimization.IsAffineSet.nearestPointProj_const_of_isFejerMonotone`,
  `Optimization.IsAffineSet.eq_nearestPointProj_of_isFejerMonotone_of_tendsto_toWeakSpace`.
- `Metric.IsFejerMonotone.exists_mem_and_dist_le_two_mul_pow`,
  `Metric.IsFejerMonotone.limsup_dist_rpow_inv_le_of_tail_infDist`.
- Separation witnesses: `VariationalAnalysis.isMetricallySubregularAt_zero_fun`,
  `VariationalAnalysis.not_isMetricallySubregularAt_sq`.

## References

* Hui Ouyang, *On the Stability of Krasnosel'ski\v{\i}-Mann Iterations*, arXiv:2203.04527 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Metric Subregularity and Modulus -/

namespace VariationalAnalysis

section MetricSubregularity

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A set-valued mapping `F : X → Set Y` is *metrically subregular at `xBar` for `yBar` with
constant `κ`* if `yBar ∈ F xBar`, `0 ≤ κ`, and there is a neighborhood `U ∈ 𝓝 xBar` such that
`Metric.infDist x (SetValuedMap.inv F yBar) ≤ κ * Metric.infDist yBar (F x)` for every `x ∈ U`
with `(F x).Nonempty` (guarding against Mathlib's totalized `Metric.infDist yBar ∅ = 0`). -/
def IsMetricallySubregularWithAt (F : X → Set Y) (xBar : X) (yBar : Y) (κ : ℝ) : Prop :=
  yBar ∈ F xBar ∧ 0 ≤ κ ∧ ∃ U ∈ 𝓝 xBar, ∀ x ∈ U, (F x).Nonempty →
    Metric.infDist x (SetValuedMap.inv F yBar) ≤ κ * Metric.infDist yBar (F x)

/-- Definitional equality for `VariationalAnalysis.IsMetricallySubregularWithAt`. -/
theorem isMetricallySubregularWithAt_def (F : X → Set Y) (xBar : X) (yBar : Y) (κ : ℝ) :
    IsMetricallySubregularWithAt F xBar yBar κ =
      (yBar ∈ F xBar ∧ 0 ≤ κ ∧ ∃ U ∈ 𝓝 xBar, ∀ x ∈ U, (F x).Nonempty →
        Metric.infDist x (SetValuedMap.inv F yBar) ≤ κ * Metric.infDist yBar (F x)) :=
  rfl

/-- Characterization of `VariationalAnalysis.IsMetricallySubregularWithAt`. -/
@[simp, grind =]
theorem isMetricallySubregularWithAt_iff {F : X → Set Y} {xBar : X} {yBar : Y} {κ : ℝ} :
    IsMetricallySubregularWithAt F xBar yBar κ ↔
      yBar ∈ F xBar ∧ 0 ≤ κ ∧ ∃ U ∈ 𝓝 xBar, ∀ x ∈ U, (F x).Nonempty →
        Metric.infDist x (SetValuedMap.inv F yBar) ≤ κ * Metric.infDist yBar (F x) :=
  Iff.rfl

/-- Closed-ball characterization of `IsMetricallySubregularWithAt`. -/
theorem isMetricallySubregularWithAt_iff_closedBall {F : X → Set Y} {xBar : X} {yBar : Y}
    {κ : ℝ} :
    IsMetricallySubregularWithAt F xBar yBar κ ↔
      yBar ∈ F xBar ∧ 0 ≤ κ ∧ ∃ δ > 0, ∀ x ∈ Metric.closedBall xBar δ, (F x).Nonempty →
        Metric.infDist x (SetValuedMap.inv F yBar) ≤ κ * Metric.infDist yBar (F x) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU, hreg⟩
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r / 2, half_pos hr, fun x hx hFx ↦
      hreg x (hsub (Metric.closedBall_subset_ball (by linarith) hx)) hFx⟩
  · rintro ⟨δ, hδ, hreg⟩
    exact ⟨Metric.closedBall xBar δ, Metric.closedBall_mem_nhds xBar hδ, hreg⟩

/-- Monotonicity of `IsMetricallySubregularWithAt` in the constant `κ`. -/
theorem IsMetricallySubregularWithAt.mono_const {F : X → Set Y} {xBar : X} {yBar : Y}
    {κ₁ κ₂ : ℝ} (h : IsMetricallySubregularWithAt F xBar yBar κ₁) (hκ : κ₁ ≤ κ₂) :
    IsMetricallySubregularWithAt F xBar yBar κ₂ :=
  ⟨h.1, h.2.1.trans hκ, h.2.2.elim fun U ⟨hU, hreg⟩ ↦ ⟨U, hU, fun x hx hFx ↦
    (hreg x hx hFx).trans (mul_le_mul_of_nonneg_right hκ Metric.infDist_nonneg)⟩⟩

/-- Extended-distance form of `IsMetricallySubregularWithAt` when `0 < κ` (where `F x = ∅` holds
automatically via `Metric.infEDist yBar ∅ = ⊤`). -/
theorem IsMetricallySubregularWithAt.infEDist_le_mul {F : X → Set Y} {xBar : X} {yBar : Y}
    {κ : ℝ} (h : IsMetricallySubregularWithAt F xBar yBar κ) (hκ : 0 < κ) :
    ∃ U ∈ 𝓝 xBar, ∀ x ∈ U,
      Metric.infEDist x (SetValuedMap.inv F yBar) ≤
        ENNReal.ofReal κ * Metric.infEDist yBar (F x) := by
  obtain ⟨hy, _, U, hU, hreg⟩ := h
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  by_cases hFx : (F x).Nonempty
  · have hinv : (SetValuedMap.inv F yBar).Nonempty := ⟨xBar, hy⟩
    have hle := hreg x hx hFx
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hinv),
      ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hFx), ← Metric.infDist, ← Metric.infDist,
      ← ENNReal.ofReal_mul hκ.le]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hFx, Metric.infEDist_empty,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hκ).ne']
    exact le_top

/-- A set-valued mapping `F : X → Set Y` is *metrically subregular at `xBar` for `yBar`* if it
is metrically subregular at `xBar` for `yBar` with some constant `κ`. -/
def IsMetricallySubregularAt (F : X → Set Y) (xBar : X) (yBar : Y) : Prop :=
  ∃ κ : ℝ, IsMetricallySubregularWithAt F xBar yBar κ

/-- Definitional equality for `VariationalAnalysis.IsMetricallySubregularAt`. -/
theorem isMetricallySubregularAt_def (F : X → Set Y) (xBar : X) (yBar : Y) :
    IsMetricallySubregularAt F xBar yBar =
      ∃ κ : ℝ, IsMetricallySubregularWithAt F xBar yBar κ :=
  rfl

/-- Characterization of `VariationalAnalysis.IsMetricallySubregularAt`. -/
@[simp, grind =]
theorem isMetricallySubregularAt_iff {F : X → Set Y} {xBar : X} {yBar : Y} :
    IsMetricallySubregularAt F xBar yBar ↔
      ∃ κ : ℝ, IsMetricallySubregularWithAt F xBar yBar κ :=
  Iff.rfl

/-- Equivalence between `IsMetricallySubregularAt` and the standard positive-constant
closed-ball form. -/
theorem isMetricallySubregularAt_iff_exists_pos_closedBall {F : X → Set Y} {xBar : X}
    {yBar : Y} :
    IsMetricallySubregularAt F xBar yBar ↔
      yBar ∈ F xBar ∧ ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar δ, (F x).Nonempty →
          Metric.infDist x (SetValuedMap.inv F yBar) ≤ κ * Metric.infDist yBar (F x) := by
  constructor
  · rintro ⟨κ, hκ⟩
    obtain ⟨hy, _, δ, hδ, hreg⟩ :=
      isMetricallySubregularWithAt_iff_closedBall.mp (hκ.mono_const (le_max_left κ 1))
    exact ⟨hy, max κ 1, lt_of_lt_of_le zero_lt_one (le_max_right κ 1), δ, hδ, hreg⟩
  · rintro ⟨hy, κ, hκ, δ, hδ, hreg⟩
    exact ⟨κ, isMetricallySubregularWithAt_iff_closedBall.mpr ⟨hy, hκ.le, δ, hδ, hreg⟩⟩

/-- The *modulus of metric subregularity* `subreg(F; xBar | yBar) ∈ [0, ∞]`, defined as the
infimum of `ENNReal.ofReal κ` over all valid subregularity constants `κ`. -/
noncomputable def subregModulus (F : X → Set Y) (xBar : X) (yBar : Y) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ κ : ℝ, IsMetricallySubregularWithAt F xBar yBar κ ∧ q = ENNReal.ofReal κ}

/-- Definitional equality for `VariationalAnalysis.subregModulus`. -/
theorem subregModulus_def (F : X → Set Y) (xBar : X) (yBar : Y) :
    subregModulus F xBar yBar =
      sInf {q : ℝ≥0∞ |
        ∃ κ : ℝ, IsMetricallySubregularWithAt F xBar yBar κ ∧ q = ENNReal.ofReal κ} :=
  rfl

/-- Any valid subregularity constant bounds `subregModulus` from above. -/
theorem subregModulus_le_ofReal {F : X → Set Y} {xBar : X} {yBar : Y} {κ : ℝ}
    (h : IsMetricallySubregularWithAt F xBar yBar κ) :
    subregModulus F xBar yBar ≤ ENNReal.ofReal κ :=
  sInf_le ⟨κ, h, rfl⟩

/-- `subregModulus F xBar yBar = ⊤` if and only if `F` is not metrically subregular at `xBar`
for `yBar`. -/
theorem subregModulus_eq_top_iff {F : X → Set Y} {xBar : X} {yBar : Y} :
    subregModulus F xBar yBar = ⊤ ↔ ¬ IsMetricallySubregularAt F xBar yBar := by
  refine ⟨fun htop ⟨κ, hκ⟩ ↦ (htop ▸ subregModulus_le_ofReal hκ).not_gt ENNReal.ofReal_lt_top,
    fun hnot ↦ ?_⟩
  rw [subregModulus_def, show {q : ℝ≥0∞ |
      ∃ κ : ℝ, IsMetricallySubregularWithAt F xBar yBar κ ∧ q = ENNReal.ofReal κ} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨κ, hκ, _⟩ ↦ hnot ⟨κ, hκ⟩, sInf_empty]

/-- `subregModulus F xBar yBar < ⊤` if and only if `F` is metrically subregular at `xBar` for
`yBar`. -/
theorem subregModulus_lt_top_iff {F : X → Set Y} {xBar : X} {yBar : Y} :
    subregModulus F xBar yBar < ⊤ ↔ IsMetricallySubregularAt F xBar yBar :=
  lt_top_iff_ne_top.trans subregModulus_eq_top_iff.not_left

end MetricSubregularity

section SubregularityWitnesses

/-- The constant zero map `x ↦ {(0 : ℝ)}` is metrically subregular at `0` for `0` with modulus
`0`, giving a positive witness (distinct from strong metric subregularity). -/
theorem isMetricallySubregularAt_zero_fun :
    IsMetricallySubregularWithAt (fun _ : ℝ ↦ ({0} : Set ℝ)) 0 0 0 ∧
      subregModulus (fun _ : ℝ ↦ ({0} : Set ℝ)) 0 0 = 0 := by
  have h0 : IsMetricallySubregularWithAt (fun _ : ℝ ↦ ({0} : Set ℝ)) 0 0 0 := by
    refine ⟨rfl, le_rfl, Set.univ, Filter.univ_mem, fun x _ _ ↦ ?_⟩
    have hinv : SetValuedMap.inv (fun _ : ℝ ↦ ({0} : Set ℝ)) 0 = Set.univ := by
      ext y; simp
    rw [hinv, Metric.infDist_zero_of_mem (Set.mem_univ x)]
    simp
  exact ⟨h0, le_antisymm ((subregModulus_le_ofReal h0).trans_eq (by simp)) zero_le⟩

/-- The quadratic map `x ↦ {x ^ 2}` on `ℝ` is not metrically subregular at `0` for `0`. -/
theorem not_isMetricallySubregularAt_sq :
    ¬ IsMetricallySubregularAt (fun x : ℝ ↦ ({x ^ 2} : Set ℝ)) 0 0 := by
  intro ⟨κ, hκ⟩
  obtain ⟨_, hκ0, δ, hδ, hreg⟩ := isMetricallySubregularWithAt_iff_closedBall.mp hκ
  have hinv : SetValuedMap.inv (fun x : ℝ ↦ ({x ^ 2} : Set ℝ)) 0 = {0} := by
    ext x; simp [eq_comm]
  let t : ℝ := min δ (1 / (κ + 1)) / 2
  have ht_pos : 0 < t := by positivity
  have ht_le_δ : t ≤ δ := by
    dsimp only [t]
    linarith [min_le_left δ (1 / (κ + 1))]
  have ht_ball : t ∈ Metric.closedBall (0 : ℝ) δ := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos] using
      ht_le_δ
  have hineq := hreg t ht_ball (Set.singleton_nonempty _)
  rw [hinv, Metric.infDist_singleton, Metric.infDist_singleton, dist_zero_right, dist_zero_left,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos, abs_of_nonneg (sq_nonneg t)] at hineq
  have ht_lt : t < 1 / (κ + 1) := by
    dsimp only [t]
    have h1 : 0 < 1 / (κ + 1) := by positivity
    linarith [min_le_right δ (1 / (κ + 1))]
  have hmul : κ * t < 1 := by
    have h1 : κ * t ≤ κ * (1 / (κ + 1)) := by gcongr
    have h2 : κ * (1 / (κ + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    linarith
  nlinarith

end SubregularityWitnesses

end VariationalAnalysis

/-! ### Affine Sets, Direction Submodules, and Fejér Projection Invariance -/

namespace Optimization

section AffineSets

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `C : Set E` of a real vector space is *affine* if `C` is nonempty and closed under
all real affine combinations `t • x + (1 - t) • y` (`x, y ∈ C`, `t : ℝ`). -/
def IsAffineSet (C : Set E) : Prop :=
  C.Nonempty ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ t : ℝ, t • x + (1 - t) • y ∈ C

/-- Definitional equality for `Optimization.IsAffineSet`. -/
theorem isAffineSet_def (C : Set E) :
    IsAffineSet C =
      (C.Nonempty ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ t : ℝ, t • x + (1 - t) • y ∈ C) :=
  rfl

/-- Characterization of `Optimization.IsAffineSet`. -/
@[simp, grind =]
theorem isAffineSet_iff {C : Set E} :
    IsAffineSet C ↔
      C.Nonempty ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ t : ℝ, t • x + (1 - t) • y ∈ C :=
  Iff.rfl

theorem IsAffineSet.nonempty {C : Set E} (hC : IsAffineSet C) : C.Nonempty := hC.1

/-- Every affine subset of a real vector space is convex. -/
theorem IsAffineSet.convex {C : Set E} (hC : IsAffineSet C) : Convex ℝ C := by
  intro x hx y hy a b _ _ hab
  have hb : b = 1 - a := by linarith
  simpa [hb] using hC.2 hx hy a

/-- Every affine set is closed under translations `z + t • (y - x)` for `x, y, z ∈ C` and
`t : ℝ`. -/
theorem IsAffineSet.add_smul_sub_mem {C : Set E} (hC : IsAffineSet C)
    {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (t : ℝ) :
    z + t • (y - x) ∈ C := by
  have hmid : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • ((1 - t) • x + t • y) ∈ C := by
    have hxy : (1 - t) • x + t • y ∈ C := by
      simpa [sub_sub_cancel] using hC.2 hx hy (1 - t)
    have hz1 := hC.2 hz hxy (1 / 2 : ℝ)
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hz1
  have hfinal := hC.2 hmid hx (2 : ℝ)
  have hcalc : (2 : ℝ) • ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • ((1 - t) • x + t • y)) +
      (1 - (2 : ℝ)) • x = z + t • (y - x) := by
    module
  rwa [hcalc] at hfinal

/-- The linear direction subspace `V = {v | ∃ x ∈ C, x + v ∈ C}` of an affine set `C`. -/
def IsAffineSet.direction {C : Set E} (hC : IsAffineSet C) : Submodule ℝ E where
  carrier := {v : E | ∃ x ∈ C, x + v ∈ C}
  add_mem' := by
    rintro u v ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
    refine ⟨x, hx, ?_⟩
    have hmem := hC.add_smul_sub_mem hy hyv hxu 1
    simpa [add_assoc] using hmem
  zero_mem' := let ⟨x, hx⟩ := hC.nonempty; ⟨x, hx, by simpa using hx⟩
  smul_mem' := by
    rintro c v ⟨x, hx, hxv⟩
    refine ⟨x, hx, ?_⟩
    have hmem := hC.add_smul_sub_mem hx hxv hx c
    simpa [add_sub_cancel_left] using hmem

/-- Membership characterization of `IsAffineSet.direction`: `v ∈ hC.direction ↔ ∀ x ∈ C, x + v ∈ C`.
-/
theorem IsAffineSet.mem_direction_iff {C : Set E} (hC : IsAffineSet C) {v : E} :
    v ∈ hC.direction ↔ ∀ x ∈ C, x + v ∈ C := by
  constructor
  · rintro ⟨x₀, hx₀, hx₀v⟩ x hx
    have hmem := hC.add_smul_sub_mem hx₀ hx₀v hx 1
    simpa using hmem
  · intro h
    obtain ⟨x₀, hx₀⟩ := hC.nonempty
    exact ⟨x₀, hx₀, h x₀ hx₀⟩

/-- Any difference of two points in an affine set belongs to its direction subspace. -/
theorem IsAffineSet.sub_mem_direction {C : Set E} (hC : IsAffineSet C) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) : y - x ∈ hC.direction :=
  ⟨x, hx, by simpa using hy⟩

/-- When `C` is closed in a topological vector space with continuous addition, its direction
submodule `hC.direction` is closed. -/
theorem IsAffineSet.isClosed_direction {C : Set E} (hC : IsAffineSet C) [TopologicalSpace E]
    [ContinuousAdd E] (hC_closed : IsClosed C) : IsClosed (hC.direction : Set E) := by
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  have heq : (hC.direction : Set E) = (fun v : E ↦ x₀ + v) ⁻¹' C := by
    ext v
    change v ∈ hC.direction ↔ x₀ + v ∈ C
    exact ⟨fun hv ↦ hC.mem_direction_iff.mp hv x₀ hx₀, fun hmem ↦ ⟨x₀, hx₀, hmem⟩⟩
  rw [heq]
  exact hC_closed.preimage (continuous_const.add continuous_id)

end AffineSets

section AffineHilbertProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The direction subspace of a closed affine set in a real Hilbert space admits an orthogonal
projection. -/
theorem IsAffineSet.hasOrthogonalProjection_direction {C : Set H} (hC : IsAffineSet C)
    (hC_closed : IsClosed C) : hC.direction.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ H _ _ _ hC.direction
    (hC.isClosed_direction hC_closed).isComplete.completeSpace_coe

/-- For a closed affine set `C` in a real Hilbert space, `x - Metric.nearestPointProj C x` is
orthogonal to the direction subspace `hC.direction`. -/
theorem IsAffineSet.sub_nearestPointProj_mem_orthogonal {C : Set H} (hC : IsAffineSet C)
    (hC_closed : IsClosed C) (x : H) :
    x - Metric.nearestPointProj C x ∈ hC.directionᗮ := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC.nonempty hC_closed hC.convex]
    trivial
  have hproj := (Metric.mem_metricProjSet_iff_inner_le_zero hC.convex).mp
    (Metric.nearestPointProj_mem_metricProjSet (Metric.metricProjSet_nonempty_of_mem_unpSet hunp))
  rw [Submodule.mem_orthogonal']
  intro v hv
  have hpos : ⟪x - Metric.nearestPointProj C x, v⟫_ℝ ≤ 0 := by
    have h1 := hproj.2 (Metric.nearestPointProj C x + v)
      (hC.mem_direction_iff.mp hv _ hproj.1)
    simpa [add_sub_cancel_left] using h1
  have hneg : ⟪x - Metric.nearestPointProj C x, -v⟫_ℝ ≤ 0 := by
    have h2 := hproj.2 (Metric.nearestPointProj C x + (-v))
      (hC.mem_direction_iff.mp (hC.direction.neg_mem hv) _ hproj.1)
    simpa [add_sub_cancel_left] using h2
  rw [inner_neg_right] at hneg
  linarith

/-- For a closed affine set `C` in a real Hilbert space, `Metric.nearestPointProj C` is an affine
map:
`Metric.nearestPointProj C (x + v) = Metric.nearestPointProj C x + hC.direction.starProjection v`.
-/
theorem IsAffineSet.nearestPointProj_add {C : Set H} (hC : IsAffineSet C)
    (hC_closed : IsClosed C) [hC.direction.HasOrthogonalProjection] (x v : H) :
    Metric.nearestPointProj C (x + v) =
      Metric.nearestPointProj C x + hC.direction.starProjection v := by
  have hunp : ∀ z : H, z ∈ Metric.unpSet C := fun z ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC.nonempty hC_closed hC.convex]
    trivial
  set p := Metric.nearestPointProj C x
  set q := p + hC.direction.starProjection v
  have hp_mem : p ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet (hunp x)
  have hq_mem : q ∈ C := hC.mem_direction_iff.mp (hC.direction.starProjection_apply_mem v) p hp_mem
  have horth_x : x - p ∈ hC.directionᗮ := hC.sub_nearestPointProj_mem_orthogonal hC_closed x
  have horth_v : v - hC.direction.starProjection v ∈ hC.directionᗮ :=
    hC.direction.sub_starProjection_mem_orthogonal v
  have horth_sum : (x + v) - q ∈ hC.directionᗮ := by
    rw [show (x + v) - q = (x - p) + (v - hC.direction.starProjection v) by dsimp [q]; abel]
    exact hC.directionᗮ.add_mem horth_x horth_v
  symm
  refine Metric.eq_nearestPointProj_of_mem_unpSet (hunp (x + v)) ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hC.convex]
  refine ⟨hq_mem, fun w hw ↦ ?_⟩
  have hdiff : w - q ∈ hC.direction := hC.sub_mem_direction hq_mem hw
  rw [(Submodule.mem_orthogonal' _ _).mp horth_sum (w - q) hdiff]

/-- Single-step nearest-point projection invariance: if `C` is a closed affine set in a real
Hilbert space and `y` is no farther from every `w ∈ C` than `x`, then
`Metric.nearestPointProj C y = Metric.nearestPointProj C x`. -/
theorem IsAffineSet.nearestPointProj_eq_of_dist_le {C : Set H} (hC : IsAffineSet C)
    (hC_closed : IsClosed C) {x y : H} (hle : ∀ w ∈ C, ‖y - w‖ ≤ ‖x - w‖) :
    Metric.nearestPointProj C y = Metric.nearestPointProj C x := by
  have hunp : ∀ z : H, z ∈ Metric.unpSet C := fun z ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC.nonempty hC_closed hC.convex]
    trivial
  set p := Metric.nearestPointProj C x
  set q := Metric.nearestPointProj C y
  have hp_mem : p ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet (hunp x)
  have hq_mem : q ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet (hunp y)
  have hqp_dir : q - p ∈ hC.direction := hC.sub_mem_direction hp_mem hq_mem
  have horth_x : x - p ∈ hC.directionᗮ := hC.sub_nearestPointProj_mem_orthogonal hC_closed x
  have horth_y : y - q ∈ hC.directionᗮ := hC.sub_nearestPointProj_mem_orthogonal hC_closed y
  have hinner_x : ⟪x - p, q - p⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).mp horth_x _ hqp_dir
  have hinner_y : ⟪y - q, q - p⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).mp horth_y _ hqp_dir
  have hbound : ∀ t : ℝ, (1 - 2 * t) * ‖q - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 - ‖y - q‖ ^ 2 := fun t ↦ by
    set wt : H := p + t • (q - p)
    have hwt_mem : wt ∈ C :=
      hC.mem_direction_iff.mp (hC.direction.smul_mem t hqp_dir) p hp_mem
    have hsq_le : ‖y - wt‖ ^ 2 ≤ ‖x - wt‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hle wt hwt_mem) 2
    have hsq_x : ‖x - wt‖ ^ 2 = ‖x - p‖ ^ 2 + t ^ 2 * ‖q - p‖ ^ 2 := by
      have hx_sub : x - wt = (x - p) - t • (q - p) := by dsimp [wt]; abel
      rw [hx_sub, norm_sub_sq_real, real_inner_smul_right, hinner_x, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have hsq_y : ‖y - wt‖ ^ 2 = ‖y - q‖ ^ 2 + (1 - t) ^ 2 * ‖q - p‖ ^ 2 := by
      have hy_sub : y - wt = (y - q) + (1 - t) • (q - p) := by dsimp [wt]; module
      rw [hy_sub, norm_add_sq_real, real_inner_smul_right, hinner_y, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    rw [hsq_x, hsq_y] at hsq_le
    linarith
  have hqp0 : ‖q - p‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖q - p‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    set t₀ : ℝ := (1 - (‖x - p‖ ^ 2 - ‖y - q‖ ^ 2 + 1) / ‖q - p‖ ^ 2) / 2
    have hbad := hbound t₀
    have hlt : (1 - 2 * t₀) * ‖q - p‖ ^ 2 = ‖x - p‖ ^ 2 - ‖y - q‖ ^ 2 + 1 := by
      rw [show (1 - 2 * t₀) * ‖q - p‖ ^ 2 =
        (‖x - p‖ ^ 2 - ‖y - q‖ ^ 2 + 1) / ‖q - p‖ ^ 2 * ‖q - p‖ ^ 2 by dsimp only [t₀]; ring]
      exact div_mul_cancel₀ _ hpos.ne'
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hqp0))

/-- Along any Fejér monotone sequence with respect to a closed affine set `C`, the nearest-point
projections `Metric.nearestPointProj C (x k)` are constant. -/
theorem IsAffineSet.nearestPointProj_const_of_isFejerMonotone {C : Set H} (hC : IsAffineSet C)
    (hC_closed : IsClosed C) {x : ℕ → H} (hx : Metric.IsFejerMonotone C x) (k : ℕ) :
    Metric.nearestPointProj C (x k) = Metric.nearestPointProj C (x 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    exact hC.nearestPointProj_eq_of_dist_le hC_closed fun w hw ↦ by
      simpa [dist_eq_norm] using hx w hw k

/-- Weak-limit identification for Fejér monotone sequences with respect to a closed affine set `C`:
if `x_k ⇀ xHat ∈ C`, then `xHat = Metric.nearestPointProj C (x 0)`. -/
theorem IsAffineSet.eq_nearestPointProj_of_isFejerMonotone_of_tendsto_toWeakSpace {C : Set H}
    (hC : IsAffineSet C) (hC_closed : IsClosed C) {x : ℕ → H} (hx : Metric.IsFejerMonotone C x)
    {xHat : H} (hxHat_mem : xHat ∈ C)
    (hxHat_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xHat))) :
    xHat = Metric.nearestPointProj C (x 0) := by
  have hunp : x 0 ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC.nonempty hC_closed hC.convex]
    trivial
  set p := Metric.nearestPointProj C (x 0)
  have hp_mem : p ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hdiff : xHat - p ∈ hC.direction := hC.sub_mem_direction hp_mem hxHat_mem
  have horth_k : ∀ k : ℕ, ⟪x k - p, xHat - p⟫_ℝ = 0 := fun k ↦ by
    have hk_eq := hC.nearestPointProj_const_of_isFejerMonotone hC_closed hx k
    have horth := hC.sub_nearestPointProj_mem_orthogonal hC_closed (x k)
    rw [hk_eq] at horth
    exact (Submodule.mem_orthogonal' _ _).mp horth _ hdiff
  have hlim : Tendsto (fun k ↦ ⟪x k - p, xHat - p⟫_ℝ) atTop (𝓝 ⟪xHat - p, xHat - p⟫_ℝ) := by
    let f : StrongDual ℝ H := innerSL ℝ (xHat - p)
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxHat_lim) f
    have hsub : Tendsto (fun k ↦ f (x k) - f p) atTop (𝓝 (f xHat - f p)) :=
      hf.sub (tendsto_const_nhds (x := f p))
    have hlim_rhs : f xHat - f p = ⟪xHat - p, xHat - p⟫_ℝ := by
      change ⟪xHat - p, xHat⟫_ℝ - ⟪xHat - p, p⟫_ℝ = ⟪xHat - p, xHat - p⟫_ℝ
      rw [← inner_sub_right]
    rw [hlim_rhs] at hsub
    refine hsub.congr' (Eventually.of_forall fun k ↦ ?_)
    change ⟪xHat - p, x k⟫_ℝ - ⟪xHat - p, p⟫_ℝ = ⟪x k - p, xHat - p⟫_ℝ
    rw [← inner_sub_right, real_inner_comm]
  have hzero : ⟪xHat - p, xHat - p⟫_ℝ = 0 := by
    have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 ⟪xHat - p, xHat - p⟫_ℝ) := by
      simpa only [horth_k] using hlim
    exact (tendsto_nhds_unique tendsto_const_nhds hconst).symm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end AffineHilbertProjection

end Optimization

/-! ### Geometric Rate Transfer (`[BC2017, Theorem 5.12]`) -/

section GeometricRateTransfer

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- In a complete metric space, if `x` is Fejér monotone with respect to a nonempty closed set `C`
and satisfies `Metric.infDist (x (k + 1)) C ≤ μ * Metric.infDist (x k) C` for all `k ≥ K` with
`μ ∈ [0, 1)`, then there exists `xHat ∈ C` such that `Tendsto x atTop (𝓝 xHat)` and
`dist (x k) xHat ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C` for all `k ≥ K`. -/
theorem Metric.IsFejerMonotone.exists_mem_and_dist_le_two_mul_pow {C : Set X} {x : ℕ → X}
    (hC : C.Nonempty) (hC_closed : IsClosed C) (hx : Metric.IsFejerMonotone C x)
    {K : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ k ≥ K, Metric.infDist (x (k + 1)) C ≤ μ * Metric.infDist (x k) C) :
    ∃ xHat ∈ C, Tendsto x atTop (𝓝 xHat) ∧
      ∀ k ≥ K, dist (x k) xHat ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C := by
  have hinf_pow : ∀ k ≥ K, Metric.infDist (x k) C ≤ μ ^ (k - K) * Metric.infDist (x K) C := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      calc Metric.infDist (x (K + d + 1)) C
          ≤ μ * Metric.infDist (x (K + d)) C := hcontr (K + d) (Nat.le_add_right K d)
        _ ≤ μ * (μ ^ d * Metric.infDist (x K) C) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_add_right K d)) hμ0
        _ = μ ^ (d + 1) * Metric.infDist (x K) C := by rw [pow_succ']; ring
  have hpow_lim : Tendsto (fun k ↦ μ ^ (k - K) * Metric.infDist (x K) C) atTop (𝓝 0) := by
    have hidx : Tendsto (fun k : ℕ ↦ k - K) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + K, fun k hk ↦ Nat.le_sub_of_add_le hk⟩
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).comp hidx).mul_const
      (Metric.infDist (x K) C)
  have hinf_zero : Tendsto (fun k ↦ Metric.infDist (x k) C) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
      ((eventually_ge_atTop K).mono hinf_pow) hpow_lim
  obtain ⟨xHat, hxHat_mem, hxHat_lim⟩ :=
    (hx.exists_mem_and_tendsto_iff_tendsto_infDist_zero hC hC_closed).mpr hinf_zero
  refine ⟨xHat, hxHat_mem, hxHat_lim, fun k hk ↦ ?_⟩
  have hdist_two : dist (x k) xHat ≤ 2 * Metric.infDist (x k) C := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p, hpC, hxp⟩ := (Metric.infDist_lt_iff hC).mp (lt_add_of_pos_right _ (half_pos hε))
    have hlim_dist : Tendsto (fun n ↦ dist (x k) (x n)) atTop (𝓝 (dist (x k) xHat)) :=
      (tendsto_const_nhds (x := x k)).dist hxHat_lim
    have hev_le : ∀ᶠ n in atTop, dist (x k) (x n) ≤ 2 * Metric.infDist (x k) C + ε := by
      filter_upwards [eventually_ge_atTop k] with n hkn
      have hnp : dist (x n) p ≤ dist (x k) p := hx.dist_le_of_le hpC hkn
      calc dist (x k) (x n)
          ≤ dist (x k) p + dist p (x n) := dist_triangle _ _ _
        _ = dist (x k) p + dist (x n) p := by rw [dist_comm p (x n)]
        _ ≤ 2 * dist (x k) p := by linarith
        _ ≤ 2 * (Metric.infDist (x k) C + ε / 2) := mul_le_mul_of_nonneg_left hxp.le (by norm_num)
        _ = 2 * Metric.infDist (x k) C + ε := by ring
    exact le_of_tendsto hlim_dist hev_le
  exact hdist_two.trans (by
    calc 2 * Metric.infDist (x k) C
        ≤ 2 * (μ ^ (k - K) * Metric.infDist (x K) C) :=
          mul_le_mul_of_nonneg_left (hinf_pow k hk) (by norm_num)
      _ = 2 * μ ^ (k - K) * Metric.infDist (x K) C := by ring)

/-- $R$-linear root-rate bound for a Fejér monotone sequence satisfying tail geometric `infDist`
contraction with rate `μ ∈ [0, 1)`. -/
theorem Metric.IsFejerMonotone.limsup_dist_rpow_inv_le_of_tail_infDist {C : Set X} {x : ℕ → X}
    (hC : C.Nonempty) (hC_closed : IsClosed C) (hx : Metric.IsFejerMonotone C x)
    {K : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ k ≥ K, Metric.infDist (x (k + 1)) C ≤ μ * Metric.infDist (x k) C) :
    ∃ xHat ∈ C, Tendsto x atTop (𝓝 xHat) ∧
      limsup (fun k : ℕ ↦ dist (x k) xHat ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ μ := by
  obtain ⟨xHat, hxHat_mem, hxHat_lim, hbound⟩ :=
    hx.exists_mem_and_dist_le_two_mul_pow hC hC_closed hμ0 hμ1 hcontr
  refine ⟨xHat, hxHat_mem, hxHat_lim, ?_⟩
  refine limsup_rpow_inv_le_of_forall_tail_geom (N := K) (fun _ _ ↦ dist_nonneg) hμ0 hμ1
    fun r' hr'_gt _ ↦ ?_
  refine ⟨2 * Metric.infDist (x K) C + 1,
    by linarith [Metric.infDist_nonneg (x := x K) (s := C)], fun k hk ↦ ?_⟩
  have hpow : μ ^ (k - K) ≤ r' ^ (k - K) := pow_le_pow_left₀ hμ0 hr'_gt.le (k - K)
  calc dist (x k) xHat
      ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C := hbound k hk
    _ = 2 * Metric.infDist (x K) C * μ ^ (k - K) := by ring
    _ ≤ (2 * Metric.infDist (x K) C + 1) * r' ^ (k - K) := by
        nlinarith [Metric.infDist_nonneg (x := x K) (s := C),
          pow_nonneg (hμ0.trans hr'_gt.le) (k - K)]

end GeometricRateTransfer
