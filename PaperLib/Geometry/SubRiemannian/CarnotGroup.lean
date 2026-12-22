module

public import PaperLib.Analysis.HeisenbergHeat.Group
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Carnot Groups, Homogeneous Norms, Ball–Box and Conjugation Hölder Bounds, and Models

This module develops the metric and analytic foundations of Carnot groups (stratified Lie groups
equipped with left-invariant homogeneous metrics), proving two-sided quasi-norm equivalence,
properness, Ball–Box and conjugation `1 / step`-Hölder bounds on bounded sets, and concrete
`[Nontrivial]` Euclidean and Heisenberg Carnot group instances.

## Main declarations

- `CarnotGroup`, `CarnotGroup.homNorm`, `CarnotGroup.piOne`, `CarnotGroup.horizontalEmbed`:
  stratified Carnot groups extending `SmoothHomogeneousGroup`, left-invariant homogeneous metric and
  norm API, horizontal projection and isometric horizontal section, properness, completeness, and
  Polish space structure.
- `CarnotGroup.exists_biLipschitz_homNorm`, `CarnotGroup.instProperSpace`,
  `CarnotGroup.exists_ballBox_holder_on_closedBall`,
  `CarnotGroup.exists_conj_homNorm_holder_on_closedBall`,
  `CarnotGroup.exists_conj_dist_holder_on_closedBall`: bi-Lipschitz norm equivalence, properness,
  Ball–Box `1 / step`-Hölder comparison in global coordinates, and `1 / step`-Hölder conjugation
  bounds on bounded sets.
- `CarnotGroup.instSmoothHomogeneousGroupMultiplicativeEuclidean`,
  `CarnotGroup.instMultiplicativeEuclideanSpace`, `CarnotGroup.instHeisenbergGroupNOne`,
  `CarnotGroup.homDim_heisenbergGroupNOne`: abelian step-`1` Euclidean `ℝ^n` (`1 ≤ n`) and
  non-abelian step-`2` first Heisenberg group `HeisenbergGroupN 1` Carnot group instances.

## References

* Daniela Di Donato, *Intrinsic Lipschitz sections of no-linear quotient maps*, arXiv:2206.07792
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology commutatorElement

/-! ### 1. Stratified Carnot Groups and Homogeneous Norm API -/

/-- A **Carnot group** (stratified homogeneous metric group) of stratification step `step ≥ 1` and
horizontal rank `horDim ≥ 1`: a `SmoothHomogeneousGroup` equipped with a compatible left-invariant
`MetricSpace` structure homogeneous of degree `1` under positive dilations, integer dilation weights
in `{1, ..., step}`, a `1`-Lipschitz horizontal projection
`piOne : G → EuclideanSpace ℝ (Fin horDim)` satisfying `piOne (x * y) = piOne x + piOne y` and
`piOne (dilation r x) = r • piOne x`, and a canonical isometric horizontal embedding
`horizontalEmbed : EuclideanSpace ℝ (Fin horDim) → G` right inverse to `piOne` that commutes with
dilations and generates one-parameter subgroups along individual horizontal vectors. -/
class CarnotGroup (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] extends SmoothHomogeneousGroup G where
  /-- Nilpotency / stratification step `s ≥ 1`. -/
  step : ℕ
  /-- Positivity of the stratification step (`1 ≤ step`). -/
  step_pos : 1 ≤ step
  /-- Dimension `n₁ ≥ 1` of the first (horizontal) stratum. -/
  horDim : ℕ
  /-- Positivity of the horizontal dimension (`1 ≤ horDim`). -/
  horDim_pos : 1 ≤ horDim
  /-- Every coordinate dilation weight is an integer in `{1, ..., step}`. -/
  weights_mem_Icc : ∀ i : Fin dim, ∃ k : ℕ, 1 ≤ k ∧ k ≤ step ∧ weights i = k
  /-- Left-translation invariance of the Carnot distance. -/
  dist_mul_left : ∀ g x y : G, dist (g * x) (g * y) = dist x y
  /-- Degree-one homogeneity of the Carnot distance under nonnegative dilations. -/
  dist_dilation : ∀ {r : ℝ}, 0 ≤ r → ∀ x y : G,
    dist (HomogeneousGroup.dilation r x) (HomogeneousGroup.dilation r y) = r * dist x y
  /-- Horizontal abelianization projection onto `EuclideanSpace ℝ (Fin horDim)`. -/
  piOne : G → EuclideanSpace ℝ (Fin horDim)
  /-- `piOne` converts group multiplication into vector addition. -/
  piOne_mul : ∀ x y : G, piOne (x * y) = piOne x + piOne y
  /-- `piOne` intertwines nonnegative Carnot dilations with scalar multiplication. -/
  piOne_dilation : ∀ {r : ℝ}, 0 ≤ r → ∀ x : G,
    piOne (HomogeneousGroup.dilation r x) = r • piOne x
  /-- `piOne` is `1`-Lipschitz from `G` to `EuclideanSpace ℝ (Fin horDim)`. -/
  lipschitzWith_piOne : LipschitzWith 1 piOne
  /-- Canonical horizontal section embedding `EuclideanSpace ℝ (Fin horDim)` into the first layer of
  `G` (e.g. `exp` of the first stratum). -/
  horizontalEmbed : EuclideanSpace ℝ (Fin horDim) → G
  /-- Right-inverse law `piOne (horizontalEmbed v) = v` (hence `piOne` is surjective). -/
  piOne_horizontalEmbed : ∀ v : EuclideanSpace ℝ (Fin horDim), piOne (horizontalEmbed v) = v
  /-- Compatibility of `horizontalEmbed` with nonnegative dilations. -/
  horizontalEmbed_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ v : EuclideanSpace ℝ (Fin horDim),
    horizontalEmbed (r • v) = HomogeneousGroup.dilation r (horizontalEmbed v)
  /-- Oddness of `horizontalEmbed`: `horizontalEmbed (-v) = (horizontalEmbed v)⁻¹`. -/
  horizontalEmbed_neg : ∀ v : EuclideanSpace ℝ (Fin horDim),
    horizontalEmbed (-v) = (horizontalEmbed v)⁻¹
  /-- One-parameter subgroup law along any single horizontal vector:
  `horizontalEmbed ((a + b) • v) = horizontalEmbed (a • v) * horizontalEmbed (b • v)`. -/
  horizontalEmbed_add_smul : ∀ (a b : ℝ) (v : EuclideanSpace ℝ (Fin horDim)),
    horizontalEmbed ((a + b) • v) = horizontalEmbed (a • v) * horizontalEmbed (b • v)
  /-- Abelianization kernel law: `ker piOne` is contained in the commutator subgroup `⁅⊤, ⊤⁆`. -/
  ker_piOne_le_commutator : ∀ {x : G}, piOne x = 0 → x ∈ commutator G
  /-- Isometric normalization on horizontal rays: `dist 1 (horizontalEmbed v) = ‖v‖`. -/
  dist_one_horizontalEmbed : ∀ v : EuclideanSpace ℝ (Fin horDim),
    dist 1 (horizontalEmbed v) = ‖v‖
  /-- Smoothness of `horizontalEmbed` in global coordinates `coords`. -/
  contDiff_coords_horizontalEmbed : ContDiff ℝ ⊤ (coords ∘ horizontalEmbed)

namespace CarnotGroup

section MetricNormAPI

variable {G : Type*} [Group G] [MetricSpace G]

/-- The **homogeneous norm** `‖x‖_G := dist 1 x` induced by the left-invariant Carnot metric. -/
def homNorm (x : G) : ℝ := dist 1 x

/-- Definitional unfolding of `CarnotGroup.homNorm`. -/
theorem homNorm_def (x : G) : homNorm x = dist 1 x := rfl

/-- Nonnegativity of `homNorm`. -/
theorem homNorm_nonneg (x : G) : 0 ≤ homNorm x := dist_nonneg

/-- The homogeneous norm vanishes at the group identity `1`. -/
@[simp, grind =]
theorem homNorm_one : homNorm (1 : G) = 0 := dist_self 1

/-- Definiteness of `homNorm`: `homNorm x = 0 ↔ x = 1`. -/
@[simp, grind =]
theorem homNorm_eq_zero {x : G} : homNorm x = 0 ↔ x = 1 := by
  rw [homNorm_def, dist_eq_zero, eq_comm]

/-- Strictly positive homogeneous norm away from `1`. -/
theorem homNorm_pos_iff {x : G} : 0 < homNorm x ↔ x ≠ 1 := by
  rw [lt_iff_le_and_ne, and_iff_right (homNorm_nonneg x), ne_comm, Ne, homNorm_eq_zero]

/-- Reverse triangle inequality `|homNorm x - homNorm y| ≤ dist x y`. -/
theorem abs_homNorm_sub_le (x y : G) : |homNorm x - homNorm y| ≤ dist x y := by
  rw [homNorm_def, homNorm_def, dist_comm 1 x, dist_comm 1 y]
  exact abs_dist_sub_le x y 1

/-- Continuity of `homNorm : G → ℝ`. -/
theorem continuous_homNorm : Continuous (homNorm : G → ℝ) :=
  continuous_const.dist continuous_id

/-- `1`-Lipschitz continuity of `homNorm : G → ℝ`. -/
theorem lipschitzWith_homNorm : LipschitzWith 1 (homNorm : G → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_homNorm_sub_le x y

@[simp, grind =]
theorem dist_one_left (x : G) : dist 1 x = homNorm x := rfl

@[simp, grind =]
theorem dist_one_right (x : G) : dist x 1 = homNorm x := by
  rw [dist_comm, dist_one_left]

end MetricNormAPI

section BasicAPI

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Shorthand for the Carnot dilation `δ_r : G → G` inherited from `HomogeneousGroup.dilation`. -/
noncomputable abbrev dilation (r : ℝ) (x : G) : G := HomogeneousGroup.dilation r x

/-- Left-invariant distance expressed via `homNorm`: `dist x y = homNorm (x⁻¹ * y)`. -/
theorem dist_eq_homNorm (x y : G) : dist x y = homNorm (x⁻¹ * y) := by
  rw [homNorm_def, ← dist_mul_left x 1 (x⁻¹ * y), mul_one, mul_inv_cancel_left]

/-- Inversion symmetry `homNorm x⁻¹ = homNorm x`. -/
@[simp, grind =]
theorem homNorm_inv (x : G) : homNorm x⁻¹ = homNorm x := by
  rw [homNorm_def, ← dist_mul_left x 1 x⁻¹, mul_one, mul_inv_cancel, dist_comm, homNorm_def]

/-- Submultiplicativity (triangle inequality) `homNorm (x * y) ≤ homNorm x + homNorm y`. -/
theorem homNorm_mul_le (x y : G) : homNorm (x * y) ≤ homNorm x + homNorm y := by
  calc homNorm (x * y)
    _ = dist x⁻¹ y := by rw [dist_eq_homNorm, inv_inv]
    _ ≤ dist x⁻¹ 1 + dist 1 y := dist_triangle x⁻¹ 1 y
    _ = homNorm x + homNorm y := by rw [dist_one_right, homNorm_inv, dist_one_left]

/-- Degree-one homogeneity of `homNorm` under nonnegative dilations. -/
@[simp, grind =]
theorem homNorm_dilation {r : ℝ} (hr : 0 ≤ r) (x : G) :
    homNorm (HomogeneousGroup.dilation r x) = r * homNorm x := by
  rw [homNorm_def, ← HomogeneousGroup.dilation_apply_one (G := G) r, dist_dilation hr, homNorm_def]

/-- Left multiplication by any `g : G` is an isometry. -/
theorem isometry_mul_left (g : G) : Isometry (fun x : G ↦ g * x) :=
  Isometry.of_dist_eq fun x y ↦ dist_mul_left g x y

@[simp, grind =]
theorem piOne_one : piOne (1 : G) = 0 := by
  have h := piOne_dilation (G := G) le_rfl (1 : G)
  simpa using h

@[simp, grind =]
theorem piOne_inv (x : G) : piOne x⁻¹ = -piOne x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← piOne_mul, inv_mul_cancel, piOne_one]

/-- `piOne` packaged as a `MonoidHom` `G →* Multiplicative (EuclideanSpace ℝ (Fin (horDim G)))`. -/
def piOneMonoidHom : G →* Multiplicative (EuclideanSpace ℝ (Fin (horDim G))) where
  toFun x := Multiplicative.ofAdd (piOne x)
  map_one' := by rw [piOne_one, ofAdd_zero]
  map_mul' x y := by rw [piOne_mul, ofAdd_add]

@[simp, grind =]
theorem toAdd_piOneMonoidHom (x : G) :
    Multiplicative.toAdd (piOneMonoidHom x) = piOne x := rfl

/-- Continuity of the horizontal projection `piOne`. -/
theorem continuous_piOne : Continuous (piOne : G → EuclideanSpace ℝ (Fin (horDim G))) :=
  lipschitzWith_piOne.continuous

/-- Surjectivity of the horizontal projection `piOne`. -/
theorem surjective_piOne : Surjective (piOne : G → EuclideanSpace ℝ (Fin (horDim G))) :=
  fun v ↦ ⟨horizontalEmbed v, piOne_horizontalEmbed v⟩

/-- Norm bound `‖piOne x‖ ≤ homNorm x` from `1`-Lipschitz continuity of `piOne`. -/
theorem norm_piOne_le_homNorm (x : G) : ‖piOne x‖ ≤ homNorm x := by
  have h := lipschitzWith_piOne.dist_le_mul x 1
  rwa [piOne_one, dist_zero_right, NNReal.coe_one, one_mul, dist_comm, ← homNorm_def] at h

@[simp, grind =]
theorem horizontalEmbed_zero :
    horizontalEmbed (0 : EuclideanSpace ℝ (Fin (horDim G))) = (1 : G) := by
  have h := horizontalEmbed_smul (G := G) le_rfl (0 : EuclideanSpace ℝ (Fin (horDim G)))
  rwa [zero_smul, HomogeneousGroup.dilation_zero] at h

@[simp, grind =]
theorem homNorm_horizontalEmbed (v : EuclideanSpace ℝ (Fin (horDim G))) :
    homNorm (horizontalEmbed v) = ‖v‖ :=
  dist_one_horizontalEmbed v

/-- Continuity of `horizontalEmbed`. -/
theorem continuous_horizontalEmbed :
    Continuous (horizontalEmbed : EuclideanSpace ℝ (Fin (horDim G)) → G) := by
  have h : (horizontalEmbed : EuclideanSpace ℝ (Fin (horDim G)) → G) =
      HomogeneousGroup.coords.symm ∘ (HomogeneousGroup.coords ∘ horizontalEmbed) := by
    ext v; simp
  rw [h]
  exact HomogeneousGroup.coords.symm.continuous.comp contDiff_coords_horizontalEmbed.continuous

/-- Every Carnot group is nontrivial because `horDim ≥ 1`. -/
instance instNontrivial : Nontrivial G := by
  let i₀ : Fin (horDim G) := ⟨0, horDim_pos (G := G)⟩
  refine ⟨1, horizontalEmbed (EuclideanSpace.single i₀ 1), fun h ↦ ?_⟩
  have hn := congrArg (homNorm (G := G)) h
  rw [homNorm_one, homNorm_horizontalEmbed, PiLp.norm_single, Real.norm_eq_abs,
    abs_one] at hn
  exact zero_ne_one hn

/-- Every Carnot group has elements of every nonnegative homogeneous norm `r ≥ 0`. -/
theorem exists_homNorm_eq {r : ℝ} (hr : 0 ≤ r) : ∃ x : G, homNorm x = r := by
  let i₀ : Fin (horDim G) := ⟨0, horDim_pos (G := G)⟩
  refine ⟨horizontalEmbed (EuclideanSpace.single i₀ r), ?_⟩
  rw [homNorm_horizontalEmbed, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hr]

/-- Every Carnot group is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology G :=
  HomogeneousGroup.secondCountableTopology G

/-- Every Carnot group is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace G :=
  HomogeneousGroup.locallyCompactSpace G

end BasicAPI

/-! ### 2. Quasi-Norm Equivalence, Properness, Ball–Box `1 / step`-Hölder, and Conjugation Bounds -/

section PropernessAndHolder

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Two-sided equivalence between `CarnotGroup.homNorm` and `HomogeneousGroup.homNorm`. -/
theorem exists_biLipschitz_homNorm :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : G, c₁ * HomogeneousGroup.homNorm x ≤ homNorm x ∧
        homNorm x ≤ c₂ * HomogeneousGroup.homNorm x := by
  let S : Set G := {x : G | HomogeneousGroup.homNorm x = 1}
  have hS_comp : IsCompact S :=
    (HomogeneousGroup.isCompact_closedHomBall (G := G) 1).of_isClosed_subset
      (isClosed_eq HomogeneousGroup.continuous_homNorm continuous_const)
      fun _ hx ↦ le_of_eq hx
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
    obtain ⟨u, hu⟩ := exists_homNorm_eq (G := G) zero_le_one
    have hu1 : u ≠ 1 := homNorm_pos_iff.mp (hu ▸ zero_lt_one)
    have hq_pos : 0 < HomogeneousGroup.homNorm u :=
      lt_of_le_of_ne (HomogeneousGroup.homNorm_nonneg u)
        (Ne.symm (HomogeneousGroup.homNorm_eq_zero_iff.not.mpr hu1))
    refine ⟨HomogeneousGroup.dilation (HomogeneousGroup.homNorm u)⁻¹ u, ?_⟩
    change HomogeneousGroup.homNorm _ = 1
    rw [HomogeneousGroup.homNorm_dilation (inv_pos.mpr hq_pos).le, inv_mul_cancel₀ hq_pos.ne']
  obtain ⟨xmin, hxmin_S, hxmin⟩ := hS_comp.exists_isMinOn ⟨x₀, hx₀⟩ continuous_homNorm.continuousOn
  obtain ⟨xmax, hxmax_S, hxmax⟩ := hS_comp.exists_isMaxOn ⟨x₀, hx₀⟩ continuous_homNorm.continuousOn
  have hxmin_ne : xmin ≠ 1 := by
    intro h1
    have : HomogeneousGroup.homNorm xmin = 1 := hxmin_S
    rw [h1, HomogeneousGroup.homNorm_one] at this
    norm_num at this
  have hc₁ : 0 < homNorm xmin := homNorm_pos_iff.mpr hxmin_ne
  have hc₂ : 0 < homNorm xmax := hc₁.trans_le (hxmin hxmax_S)
  refine ⟨homNorm xmin, homNorm xmax, hc₁, hc₂, fun x ↦ ?_⟩
  by_cases hx : x = 1
  · simp [hx]
  · let r : ℝ := HomogeneousGroup.homNorm x
    have hr_pos : 0 < r :=
      lt_of_le_of_ne (HomogeneousGroup.homNorm_nonneg x)
        (Ne.symm (HomogeneousGroup.homNorm_eq_zero_iff.not.mpr hx))
    have hyS : HomogeneousGroup.dilation r⁻¹ x ∈ S := by
      change HomogeneousGroup.homNorm (HomogeneousGroup.dilation r⁻¹ x) = 1
      rw [HomogeneousGroup.homNorm_dilation (inv_pos.mpr hr_pos).le, inv_mul_cancel₀ hr_pos.ne']
    have hlo : homNorm xmin ≤ homNorm (HomogeneousGroup.dilation r⁻¹ x) := hxmin hyS
    have hhi : homNorm (HomogeneousGroup.dilation r⁻¹ x) ≤ homNorm xmax := hxmax hyS
    rw [homNorm_dilation (inv_pos.mpr hr_pos).le] at hlo hhi
    exact ⟨(le_inv_mul_iff₀' hr_pos).mp hlo, (inv_mul_le_iff₀' hr_pos).mp hhi⟩

/-- Every Carnot group is a `ProperSpace`: all metric closed balls are compact. -/
instance instProperSpace : ProperSpace G where
  isCompact_closedBall x₀ R := by
    obtain ⟨c₁, _, hc₁, _, hcomp⟩ := exists_biLipschitz_homNorm (G := G)
    let K : Set G := {y : G | HomogeneousGroup.homNorm y ≤ max 0 R / c₁}
    have hK : IsCompact ((fun y ↦ x₀ * y) '' K) :=
      (HomogeneousGroup.isCompact_closedHomBall (G := G) (max 0 R / c₁)).image
        (continuous_const_mul x₀)
    refine hK.of_isClosed_subset isClosed_closedBall fun x hx ↦ ?_
    refine ⟨x₀⁻¹ * x, ?_, mul_inv_cancel_left x₀ x⟩
    change HomogeneousGroup.homNorm (x₀⁻¹ * x) ≤ max 0 R / c₁
    rw [le_div_iff₀' hc₁]
    have hd : homNorm (x₀⁻¹ * x) ≤ max 0 R := by
      rw [← dist_eq_homNorm, dist_comm]
      exact (mem_closedBall.mp hx).trans (le_max_right 0 R)
    exact (hcomp (x₀⁻¹ * x)).1.trans hd

private lemma rawHomNorm_le_of_norm_coords_le_one {u : G}
    (hu : ‖HomogeneousGroup.coords u‖ ≤ 1) :
    HomogeneousGroup.rawHomNorm u ≤
      (HomogeneousGroup.dim G : ℝ) * ‖HomogeneousGroup.coords u‖ ^ (1 / (step G : ℝ)) := by
  have hs_pos : (0 : ℝ) < step G := by exact_mod_cast step_pos (G := G)
  rw [HomogeneousGroup.rawHomNorm_def, show (HomogeneousGroup.dim G : ℝ) *
      ‖HomogeneousGroup.coords u‖ ^ (1 / (step G : ℝ)) =
      ∑ _i : Fin (HomogeneousGroup.dim G), ‖HomogeneousGroup.coords u‖ ^ (1 / (step G : ℝ)) by
    simp]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi_le : |HomogeneousGroup.coords u i| ≤ ‖HomogeneousGroup.coords u‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (HomogeneousGroup.coords u) i
  obtain ⟨k, hk1, hks, hwi⟩ := weights_mem_Icc (G := G) i
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hexp : 1 / (step G : ℝ) ≤ (HomogeneousGroup.weights (G := G) i)⁻¹ := by
    rw [hwi, one_div]
    exact inv_anti₀ hk_pos (by exact_mod_cast hks)
  by_cases hn0 : ‖HomogeneousGroup.coords u‖ = 0
  · have hci0 : |HomogeneousGroup.coords u i| = 0 :=
      le_antisymm (hi_le.trans_eq hn0) (abs_nonneg _)
    rw [hci0, hn0, Real.zero_rpow (inv_pos.mpr (HomogeneousGroup.weights_pos i)).ne',
      Real.zero_rpow (one_div_pos.mpr hs_pos).ne']
  · have hn_pos : 0 < ‖HomogeneousGroup.coords u‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn0)
    calc |HomogeneousGroup.coords u i| ^ (HomogeneousGroup.weights (G := G) i)⁻¹
      _ ≤ ‖HomogeneousGroup.coords u‖ ^ (HomogeneousGroup.weights (G := G) i)⁻¹ :=
          Real.rpow_le_rpow (abs_nonneg _) hi_le (inv_pos.mpr (HomogeneousGroup.weights_pos i)).le
      _ ≤ ‖HomogeneousGroup.coords u‖ ^ (1 / (step G : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hn_pos hu hexp

/-- **Ball–Box `1 / step`-Hölder comparison** in global coordinates: on every closed metric ball
`closedBall 1 R`, there exists a constant `C > 0` such that
`dist x y ≤ C * ‖coords x - coords y‖ ^ (1 / step)`. -/
theorem exists_ballBox_holder_on_closedBall (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (1 : G) R, ∀ y ∈ closedBall (1 : G) R,
      dist x y ≤ C * ‖HomogeneousGroup.coords x - HomogeneousGroup.coords y‖ ^
        (1 / (step G : ℝ)) := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (1 : G) (max R 0)).image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let M' : ℝ := max M 1
  let boxSet : Set (Fin (HomogeneousGroup.dim G) → ℝ) := closedBall 0 M'
  let relMap : ((Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ)) →
      (Fin (HomogeneousGroup.dim G) → ℝ) := fun p ↦ HomogeneousGroup.coords
        ((HomogeneousGroup.coords.symm p.1)⁻¹ * HomogeneousGroup.coords.symm p.2)
  have hrel_smooth : ContDiff ℝ ⊤ relMap := by
    let fMul := fun q : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
      HomogeneousGroup.coords (HomogeneousGroup.coords.symm q.1 * HomogeneousGroup.coords.symm q.2)
    let fInv := fun u : Fin (HomogeneousGroup.dim G) → ℝ ↦
      HomogeneousGroup.coords (HomogeneousGroup.coords.symm u)⁻¹
    rw [show relMap = fun p ↦ fMul (fInv p.1, p.2) by ext p i; simp [relMap, fMul, fInv]]
    exact SmoothHomogeneousGroup.contDiff_mul_coords.comp
      ((SmoothHomogeneousGroup.contDiff_inv_coords.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨L, hLip⟩ := hrel_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_closedBall 0 M').prod (convex_closedBall 0 M'))
    ((isCompact_closedBall 0 M').prod (isCompact_closedBall 0 M'))
  obtain ⟨_, c₂, _, hc₂, hbi⟩ := exists_biLipschitz_homNorm (G := G)
  let L' : ℝ := max (L : ℝ) 1
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right (L : ℝ) 1)
  have hs_pos : (0 : ℝ) < step G := by exact_mod_cast step_pos (G := G)
  let C : ℝ := max (c₂ * (HomogeneousGroup.dim G + 1) * L' ^ (1 / (step G : ℝ)))
    (2 * max R 1 * L' ^ (1 / (step G : ℝ)))
  refine ⟨C, lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hL'_pos _))
    (le_max_right _ _), fun x hx y hy ↦ ?_⟩
  have hmem : ∀ z : G, z ∈ closedBall (1 : G) R → HomogeneousGroup.coords z ∈ boxSet :=
    fun z hz ↦ closedBall_subset_closedBall (le_max_left M 1)
      (hM ⟨z, mem_closedBall.mpr ((mem_closedBall.mp hz).trans (le_max_left R 0)), rfl⟩)
  have hrel_le : ∀ a b : G, HomogeneousGroup.coords a ∈ boxSet →
      HomogeneousGroup.coords b ∈ boxSet →
      ‖HomogeneousGroup.coords (a⁻¹ * b)‖ ≤
        L' * ‖HomogeneousGroup.coords a - HomogeneousGroup.coords b‖ := by
    intro a b ha hb
    have hd := hLip.dist_le_mul (x := (HomogeneousGroup.coords a, HomogeneousGroup.coords b))
      ⟨ha, hb⟩ (y := (HomogeneousGroup.coords b, HomogeneousGroup.coords b)) ⟨hb, hb⟩
    have h1 : relMap (HomogeneousGroup.coords a, HomogeneousGroup.coords b) =
        HomogeneousGroup.coords (a⁻¹ * b) := by simp [relMap]
    have h2 : relMap (HomogeneousGroup.coords b, HomogeneousGroup.coords b) = 0 := by simp [relMap]
    have h3 : dist (HomogeneousGroup.coords a, HomogeneousGroup.coords b)
        (HomogeneousGroup.coords b, HomogeneousGroup.coords b) =
        ‖HomogeneousGroup.coords a - HomogeneousGroup.coords b‖ := by simp [dist_eq_norm]
    rw [h1, h2, dist_zero_right, h3] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left (L : ℝ) 1) (norm_nonneg _))
  let δ : ℝ := ‖HomogeneousGroup.coords x - HomogeneousGroup.coords y‖
  have hδ_nn : 0 ≤ δ := norm_nonneg _
  by_cases hsmall : L' * δ ≤ 1
  · have hrel1 : ‖HomogeneousGroup.coords (x⁻¹ * y)‖ ≤ L' * δ :=
      hrel_le x y (hmem x hx) (hmem y hy)
    have hrel2 : ‖HomogeneousGroup.coords (y⁻¹ * x)‖ ≤ L' * δ := by
      simpa [norm_sub_rev, δ] using hrel_le y x (hmem y hy) (hmem x hx)
    have hraw1 : HomogeneousGroup.rawHomNorm (x⁻¹ * y) ≤
        (HomogeneousGroup.dim G : ℝ) * (L' * δ) ^ (1 / (step G : ℝ)) :=
      (rawHomNorm_le_of_norm_coords_le_one (hrel1.trans hsmall)).trans <|
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hrel1 (one_div_pos.mpr hs_pos).le) (Nat.cast_nonneg _)
    have hraw2 : HomogeneousGroup.rawHomNorm (x⁻¹ * y)⁻¹ ≤
        (HomogeneousGroup.dim G : ℝ) * (L' * δ) ^ (1 / (step G : ℝ)) := by
      rw [mul_inv_rev, inv_inv]
      exact (rawHomNorm_le_of_norm_coords_le_one (hrel2.trans hsmall)).trans <|
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hrel2 (one_div_pos.mpr hs_pos).le) (Nat.cast_nonneg _)
    have hhom_le : HomogeneousGroup.homNorm (x⁻¹ * y) ≤
        (HomogeneousGroup.dim G + 1 : ℝ) * (L' * δ) ^ (1 / (step G : ℝ)) := by
      rw [HomogeneousGroup.homNorm_def]
      linarith [Real.rpow_nonneg (mul_nonneg hL'_pos.le hδ_nn) (1 / (step G : ℝ))]
    calc dist x y
      _ = homNorm (x⁻¹ * y) := dist_eq_homNorm x y
      _ ≤ c₂ * ((HomogeneousGroup.dim G + 1 : ℝ) * (L' * δ) ^ (1 / (step G : ℝ))) :=
          ((hbi (x⁻¹ * y)).2).trans (mul_le_mul_of_nonneg_left hhom_le hc₂.le)
      _ = (c₂ * (HomogeneousGroup.dim G + 1) * L' ^ (1 / (step G : ℝ))) *
            δ ^ (1 / (step G : ℝ)) := by rw [Real.mul_rpow hL'_pos.le hδ_nn]; ring
      _ ≤ C * δ ^ (1 / (step G : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_nn _)
  · push Not at hsmall
    have h1_le : 1 ≤ (L' * δ) ^ (1 / (step G : ℝ)) :=
      Real.one_le_rpow hsmall.le (one_div_pos.mpr hs_pos).le
    have hd_bound : dist x y ≤ 2 * max R 1 := by
      have hx' : dist x 1 ≤ max R 1 := (mem_closedBall.mp hx).trans (le_max_left R 1)
      have hy' : dist 1 y ≤ max R 1 := by
        rw [dist_comm]; exact (mem_closedBall.mp hy).trans (le_max_left R 1)
      linarith [dist_triangle x 1 y]
    calc dist x y
      _ ≤ (2 * max R 1) * (L' * δ) ^ (1 / (step G : ℝ)) := by
          calc dist x y ≤ (2 * max R 1) * 1 := by rw [mul_one]; exact hd_bound
            _ ≤ _ := mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (2 * max R 1 * L' ^ (1 / (step G : ℝ))) * δ ^ (1 / (step G : ℝ)) := by
          rw [Real.mul_rpow hL'_pos.le hδ_nn]; ring
      _ ≤ C * δ ^ (1 / (step G : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ_nn _)

/-- **Conjugation `1 / step`-Hölder bound on homogeneous norms**: on every closed ball
`closedBall 1 R`, there exists `C > 0` such that
`homNorm (y⁻¹ * x * y) ≤ C * homNorm x ^ (1 / step)` for all `x, y ∈ closedBall 1 R`. -/
theorem exists_conj_homNorm_holder_on_closedBall (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (1 : G) R, ∀ y ∈ closedBall (1 : G) R,
      homNorm (y⁻¹ * x * y) ≤ C * homNorm x ^ (1 / (step G : ℝ)) := by
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let B : Set G := closedBall (1 : G) R'
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (1 : G) R').image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let M' : ℝ := max M 1
  let conjCoords : ((Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ)) →
      (Fin (HomogeneousGroup.dim G) → ℝ) := fun p ↦ HomogeneousGroup.coords
        ((HomogeneousGroup.coords.symm p.2)⁻¹ * HomogeneousGroup.coords.symm p.1 *
          HomogeneousGroup.coords.symm p.2)
  have hconj_smooth : ContDiff ℝ ⊤ conjCoords := by
    let fMul := fun q : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
      HomogeneousGroup.coords (HomogeneousGroup.coords.symm q.1 * HomogeneousGroup.coords.symm q.2)
    let fInv := fun u : Fin (HomogeneousGroup.dim G) → ℝ ↦
      HomogeneousGroup.coords (HomogeneousGroup.coords.symm u)⁻¹
    rw [show conjCoords = fun p ↦ fMul (fMul (fInv p.2, p.1), p.2) by
      ext p i; simp [conjCoords, fMul, fInv]]
    exact SmoothHomogeneousGroup.contDiff_mul_coords.comp
      ((SmoothHomogeneousGroup.contDiff_mul_coords.comp
        ((SmoothHomogeneousGroup.contDiff_inv_coords.comp contDiff_snd).prodMk
          contDiff_fst)).prodMk contDiff_snd)
  obtain ⟨L₁, hLip₁⟩ := hconj_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_closedBall 0 M').prod (convex_closedBall 0 M'))
    ((isCompact_closedBall 0 M').prod (isCompact_closedBall 0 M'))
  obtain ⟨C_bb, hC_bb, hbb⟩ := exists_ballBox_holder_on_closedBall (G := G) (3 * R')
  obtain ⟨K_s, hK_s⟩ := ((isCompact_sphere (1 : G) 1).image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let K' : ℝ := max K_s 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K_s 1)
  have hs_pos : (0 : ℝ) < step G := by exact_mod_cast step_pos (G := G)
  let C : ℝ := max (C_bb * ((L₁ : ℝ) + 1) ^ (1 / (step G : ℝ)) * K' ^ (1 / (step G : ℝ)))
    (3 * R')
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun x hx y hy ↦ ?_⟩
  have hxB : x ∈ B := mem_closedBall.mpr ((mem_closedBall.mp hx).trans (le_max_left R 1))
  have hyB : y ∈ B := mem_closedBall.mpr ((mem_closedBall.mp hy).trans (le_max_left R 1))
  have hconj_3R : homNorm (y⁻¹ * x * y) ≤ 3 * R' := by
    have hx' : homNorm x ≤ R' := by rw [← dist_one_right]; exact mem_closedBall.mp hxB
    have hy' : homNorm y ≤ R' := by rw [← dist_one_right]; exact mem_closedBall.mp hyB
    calc homNorm (y⁻¹ * x * y)
      _ ≤ homNorm (y⁻¹ * x) + homNorm y := homNorm_mul_le _ _
      _ ≤ homNorm y⁻¹ + homNorm x + homNorm y := add_le_add_left (homNorm_mul_le _ _) _
      _ ≤ 3 * R' := by rw [homNorm_inv]; linarith
  by_cases hx1 : x = 1
  · rw [hx1, mul_one, inv_mul_cancel, homNorm_one, Real.zero_rpow (one_div_pos.mpr hs_pos).ne',
      mul_zero]
  · by_cases hle1 : homNorm x ≤ 1
    · have hnx_pos : 0 < homNorm x := homNorm_pos_iff.mpr hx1
      let x₀ : G := HomogeneousGroup.dilation (homNorm x)⁻¹ x
      have hcx₀ : ‖HomogeneousGroup.coords x₀‖ ≤ K' := by
        have hx₀_S : x₀ ∈ sphere (1 : G) 1 := by
          rw [mem_sphere, dist_one_right, homNorm_dilation (inv_pos.mpr hnx_pos).le,
            inv_mul_cancel₀ hnx_pos.ne']
        have hm := hK_s ⟨x₀, hx₀_S, rfl⟩
        rw [mem_closedBall, dist_zero_right] at hm
        exact hm.trans (le_max_left K_s 1)
      have hcx_norm : ‖HomogeneousGroup.coords x‖ ≤ K' * homNorm x := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK'_pos.le hnx_pos.le)]; intro i
        obtain ⟨k, hk1, _, hwi⟩ := weights_mem_Icc (G := G) i
        have hpow_le : homNorm x ^ HomogeneousGroup.weights (G := G) i ≤ homNorm x := by
          rw [hwi, Real.rpow_natCast]; exact pow_le_of_le_one hnx_pos.le hle1 (by omega)
        calc ‖HomogeneousGroup.coords x i‖
          _ = ‖HomogeneousGroup.coords (HomogeneousGroup.dilation (homNorm x) x₀) i‖ := by
              rw [HomogeneousGroup.dilation_dilation_inv hnx_pos x]
          _ = homNorm x ^ HomogeneousGroup.weights (G := G) i * ‖HomogeneousGroup.coords x₀ i‖ := by
              rw [HomogeneousGroup.coords_dilation, norm_mul,
                Real.norm_of_nonneg (Real.rpow_nonneg hnx_pos.le _)]
          _ ≤ K' * homNorm x := by
              rw [mul_comm K']; exact mul_le_mul hpow_le ((norm_le_pi_norm _ i).trans hcx₀)
                (norm_nonneg _) hnx_pos.le
      have hconj_lip : ‖HomogeneousGroup.coords (y⁻¹ * x * y)‖ ≤
          ((L₁ : ℝ) + 1) * K' * homNorm x := by
        have hd := hLip₁.dist_le_mul (x := (HomogeneousGroup.coords x, HomogeneousGroup.coords y))
          ⟨closedBall_subset_closedBall (le_max_left M 1) (hM ⟨x, hxB, rfl⟩),
           closedBall_subset_closedBall (le_max_left M 1) (hM ⟨y, hyB, rfl⟩)⟩
          (y := (0, HomogeneousGroup.coords y))
          ⟨by rw [mem_closedBall, dist_self]; positivity,
           closedBall_subset_closedBall (le_max_left M 1) (hM ⟨y, hyB, rfl⟩)⟩
        have h1 : conjCoords (HomogeneousGroup.coords x, HomogeneousGroup.coords y) =
            HomogeneousGroup.coords (y⁻¹ * x * y) := by simp [conjCoords]
        have h2 : conjCoords (0, HomogeneousGroup.coords y) = 0 := by simp [conjCoords]
        have h3 : dist (HomogeneousGroup.coords x, HomogeneousGroup.coords y)
            (0, HomogeneousGroup.coords y) = ‖HomogeneousGroup.coords x‖ := by
          simp [Prod.dist_eq, dist_zero_right]
        rw [h1, h2, dist_zero_right, h3] at hd
        calc ‖HomogeneousGroup.coords (y⁻¹ * x * y)‖
          _ ≤ (L₁ : ℝ) * ‖HomogeneousGroup.coords x‖ := hd
          _ ≤ ((L₁ : ℝ) + 1) * (K' * homNorm x) :=
              mul_le_mul (by linarith [L₁.coe_nonneg]) hcx_norm (norm_nonneg _) (by positivity)
          _ = ((L₁ : ℝ) + 1) * K' * homNorm x := by ring
      have hbb_app := hbb 1 (by rw [mem_closedBall, dist_self]; positivity) (y⁻¹ * x * y)
        (by rwa [mem_closedBall, dist_one_right])
      rw [dist_one_left, HomogeneousGroup.coords_one, zero_sub, norm_neg] at hbb_app
      calc homNorm (y⁻¹ * x * y)
        _ ≤ C_bb * (((L₁ : ℝ) + 1) * K' * homNorm x) ^ (1 / (step G : ℝ)) :=
            hbb_app.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hconj_lip (one_div_pos.mpr hs_pos).le) hC_bb.le)
        _ = (C_bb * ((L₁ : ℝ) + 1) ^ (1 / (step G : ℝ)) * K' ^ (1 / (step G : ℝ))) *
              homNorm x ^ (1 / (step G : ℝ)) := by
            rw [Real.mul_rpow (by positivity) hnx_pos.le,
              Real.mul_rpow (by positivity) hK'_pos.le]; ring
        _ ≤ C * homNorm x ^ (1 / (step G : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hnx_pos.le _)
    · push Not at hle1
      calc homNorm (y⁻¹ * x * y)
        _ ≤ (3 * R') * homNorm x ^ (1 / (step G : ℝ)) := by
            calc homNorm (y⁻¹ * x * y) ≤ (3 * R') * 1 := by rw [mul_one]; exact hconj_3R
              _ ≤ _ := mul_le_mul_of_nonneg_left
                (Real.one_le_rpow hle1.le (one_div_pos.mpr hs_pos).le) (by positivity)
        _ ≤ C * homNorm x ^ (1 / (step G : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (homNorm_nonneg x) _)

/-- **Conjugation / right-translation `1 / step`-Hölder distance bound** on bounded sets: on every
closed ball `closedBall 1 R`, there exists `C > 0` such that
`dist (g * x * g⁻¹) (g * y * g⁻¹) ≤ C * dist x y ^ (1 / step)` for `g, x, y ∈ closedBall 1 R`. -/
theorem exists_conj_dist_holder_on_closedBall (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ closedBall (1 : G) R, ∀ x ∈ closedBall (1 : G) R,
      ∀ y ∈ closedBall (1 : G) R,
        dist (g * x * g⁻¹) (g * y * g⁻¹) ≤ C * dist x y ^ (1 / (step G : ℝ)) := by
  let R₂ : ℝ := 2 * max R 0
  obtain ⟨C, hC, hconj⟩ := exists_conj_homNorm_holder_on_closedBall (G := G) R₂
  refine ⟨C, hC, fun g hg x hx y hy ↦ ?_⟩
  have hxy_ball : x⁻¹ * y ∈ closedBall (1 : G) R₂ := by
    rw [mem_closedBall, dist_one_right, ← dist_eq_homNorm]
    have hx' : dist x 1 ≤ max R 0 := (mem_closedBall.mp hx).trans (le_max_left R 0)
    have hy' : dist 1 y ≤ max R 0 := by
      rw [dist_comm]; exact (mem_closedBall.mp hy).trans (le_max_left R 0)
    linarith [dist_triangle x 1 y]
  have hginv_ball : g⁻¹ ∈ closedBall (1 : G) R₂ := by
    rw [mem_closedBall, dist_one_right, homNorm_inv, ← dist_one_right]
    have hg' : dist g 1 ≤ max R 0 := (mem_closedBall.mp hg).trans (le_max_left R 0)
    linarith [le_max_right R 0]
  have hrew : (g * x * g⁻¹)⁻¹ * (g * y * g⁻¹) = (g⁻¹)⁻¹ * (x⁻¹ * y) * g⁻¹ := by group
  rw [dist_eq_homNorm (g * x * g⁻¹) (g * y * g⁻¹), dist_eq_homNorm x y, hrew]
  exact hconj (x⁻¹ * y) hxy_ball g⁻¹ hginv_ball

end PropernessAndHolder

/-! ### 3. Euclidean and Heisenberg Carnot Group Models -/

/-- Coordinate homeomorphism `Multiplicative (EuclideanSpace ℝ (Fin n)) ≃ₜ (Fin n → ℝ)`. -/
def euclideanCoords (n : ℕ) : Multiplicative (EuclideanSpace ℝ (Fin n)) ≃ₜ (Fin n → ℝ) where
  toFun x := (Multiplicative.toAdd x).ofLp
  invFun u := Multiplicative.ofAdd (WithLp.toLp 2 u)
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)
  continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)

private theorem map_euclideanCoords_symm_volume (n : ℕ) :
    Measure.map (euclideanCoords n).symm (volume : Measure (Fin n → ℝ)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (PiLp.volume_preserving_toLp (Fin n)).map_eq

/-- Euclidean space `Multiplicative (EuclideanSpace ℝ (Fin n))` is a smooth homogeneous group of
dimension `n`, unit weights `1`, and homogeneous dimension `n`. -/
noncomputable instance instSmoothHomogeneousGroupMultiplicativeEuclidean (n : ℕ) :
    SmoothHomogeneousGroup (Multiplicative (EuclideanSpace ℝ (Fin n))) where
  dim := n
  coords := euclideanCoords n
  coords_one := rfl
  weights := fun _ ↦ 1
  weights_pos _ := zero_lt_one
  dilation_mul_raw {r} _ x y := by
    apply Multiplicative.toAdd.injective
    ext i
    change r ^ (1 : ℝ) * (Multiplicative.toAdd x).ofLp i +
        r ^ (1 : ℝ) * (Multiplicative.toAdd y).ofLp i =
      r ^ (1 : ℝ) * ((Multiplicative.toAdd x).ofLp i + (Multiplicative.toAdd y).ofLp i)
    ring
  isLeftInvariant_haarMeasure := by
    change Measure.IsMulLeftInvariant (G := Multiplicative (EuclideanSpace ℝ (Fin n)))
      (Measure.map (euclideanCoords n).symm volume)
    rw [map_euclideanCoords_symm_volume]
    exact TauCeti.instIsMulLeftInvariantMultiplicative
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
  isRightInvariant_haarMeasure := by
    change Measure.IsMulRightInvariant (G := Multiplicative (EuclideanSpace ℝ (Fin n)))
      (Measure.map (euclideanCoords n).symm volume)
    rw [map_euclideanCoords_symm_volume]
    exact ⟨fun g ↦ (Measure.IsAddRightInvariant.map_add_right_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Multiplicative.toAdd g))⟩
  contDiff_mul_coords := contDiff_fst.add contDiff_snd
  contDiff_inv_coords := contDiff_id.neg

@[simp, grind =]
theorem toAdd_dilation_euclidean {n : ℕ} (r : ℝ)
    (x : Multiplicative (EuclideanSpace ℝ (Fin n))) :
    Multiplicative.toAdd (HomogeneousGroup.dilation r x) = r • Multiplicative.toAdd x := by
  ext i
  change r ^ (1 : ℝ) * (Multiplicative.toAdd x).ofLp i = r * (Multiplicative.toAdd x).ofLp i
  rw [Real.rpow_one]

/-- Euclidean space `Multiplicative (EuclideanSpace ℝ (Fin n))` (`1 ≤ n`) is an abelian step-`1`
Carnot group with `step = 1`, `horDim = n`, and `homDim = n`. -/
noncomputable instance instMultiplicativeEuclideanSpace (n : ℕ) [hpos : Fact (1 ≤ n)] :
    CarnotGroup (Multiplicative (EuclideanSpace ℝ (Fin n))) where
  step := 1
  step_pos := le_rfl
  horDim := n
  horDim_pos := hpos.out
  weights_mem_Icc _ := ⟨1, le_rfl, le_rfl, by simp [HomogeneousGroup.weights]⟩
  dist_mul_left g x y := dist_add_left (Multiplicative.toAdd g) (Multiplicative.toAdd x)
    (Multiplicative.toAdd y)
  dist_dilation {r} hr x y := by
    change dist (Multiplicative.toAdd (HomogeneousGroup.dilation r x))
      (Multiplicative.toAdd (HomogeneousGroup.dilation r y)) =
      r * dist (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    rw [toAdd_dilation_euclidean, toAdd_dilation_euclidean, dist_eq_norm, dist_eq_norm,
      ← smul_sub, norm_smul, Real.norm_of_nonneg hr]
  piOne x := Multiplicative.toAdd x
  piOne_mul _ _ := rfl
  piOne_dilation {_} _ x := toAdd_dilation_euclidean _ x
  lipschitzWith_piOne := (Isometry.of_dist_eq fun _ _ ↦ rfl).lipschitzWith
  horizontalEmbed v := Multiplicative.ofAdd v
  piOne_horizontalEmbed _ := rfl
  horizontalEmbed_smul {_} _ v := (toAdd_dilation_euclidean _ (Multiplicative.ofAdd v)).symm
  horizontalEmbed_neg _ := rfl
  horizontalEmbed_add_smul a b v := by
    apply Multiplicative.toAdd.injective
    exact add_smul a b v
  ker_piOne_le_commutator {x} hx := by
    have hx1 : x = 1 := Multiplicative.toAdd.injective hx
    rw [hx1]
    exact Subgroup.one_mem _
  dist_one_horizontalEmbed v := by
    change dist (0 : EuclideanSpace ℝ (Fin n)) v = ‖v‖
    exact dist_zero_left v
  contDiff_coords_horizontalEmbed :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).contDiff

/-- The first Heisenberg group `HeisenbergGroupN 1` is a non-abelian step-`2` Carnot group with
`step = 2`, `horDim = 2`, topological dimension `3`, and homogeneous dimension `4`. -/
noncomputable instance instHeisenbergGroupNOne : CarnotGroup (HeisenbergGroupN 1) where
  step := 2
  step_pos := by omega
  horDim := 2
  horDim_pos := by omega
  weights_mem_Icc i := by
    change ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ (if i.val < 2 * 1 then (1 : ℝ) else 2) = k
    split_ifs
    · exact ⟨1, le_rfl, by omega, by norm_num⟩
    · exact ⟨2, by omega, le_rfl, by norm_num⟩
  dist_mul_left g x y := (HeisenbergGroupN.isometry_mul_left g).dist_eq x y
  dist_dilation {r} hr x y := by
    rw [HeisenbergGroupN.homogeneousGroup_dilation_eq,
      HeisenbergGroupN.homogeneousGroup_dilation_eq, HeisenbergGroupN.dist_dilation,
      abs_of_nonneg hr]
  piOne η := WithLp.toLp 2 ![η.x 0, η.y 0]
  piOne_mul η ζ := by
    ext i
    fin_cases i <;> simp
  piOne_dilation {_} _ η := by
    rw [HeisenbergGroupN.homogeneousGroup_dilation_eq]
    ext i
    fin_cases i <;> simp
  lipschitzWith_piOne := LipschitzWith.of_dist_le_mul fun η ζ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![η.x 0, η.y 0] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![ζ.x 0, ζ.y 0]‖ ^ 2 ≤ dist η ζ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hxy : ‖(ζ⁻¹ * η).x‖ ^ 2 + ‖(ζ⁻¹ * η).y‖ ^ 2 ≤
          HeisenbergGroupN.koranyiNorm (ζ⁻¹ * η) ^ 2 :=
        HeisenbergGroupN.norm_sq_add_norm_sq_le_koranyiNorm_sq (ζ⁻¹ * η)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Fin.sum_univ_one] at hxy
      rw [HeisenbergGroupN.dist_eq η ζ]
      simpa [Real.norm_eq_abs, sq_abs, sub_eq_add_neg, add_comm] using hxy
    exact le_of_sq_le_sq hsq dist_nonneg
  horizontalEmbed v := ⟨EuclideanSpace.single 0 (v 0), EuclideanSpace.single 0 (v 1), 0⟩
  piOne_horizontalEmbed v := by
    ext i
    fin_cases i <;> simp
  horizontalEmbed_smul {_} _ v := by
    rw [HeisenbergGroupN.homogeneousGroup_dilation_eq]
    ext j
    · fin_cases j; simp
    · fin_cases j; simp
    · simp
  horizontalEmbed_neg v := by
    ext j
    · fin_cases j; simp
    · fin_cases j; simp
    · simp
  horizontalEmbed_add_smul a b v := by
    ext j
    · fin_cases j; simp [add_mul]
    · fin_cases j; simp [add_mul]
    · simp only [HeisenbergGroupN.mul_τ, EuclideanSpace.inner_single_left, PiLp.single_apply,
        ↓reduceIte, starRingEnd_apply, star_trivial, add_zero, zero_add, PiLp.smul_apply,
        smul_eq_mul]
      ring
  ker_piOne_le_commutator {η} hη := by
    have hx0 : η.x 0 = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hη) 0; simpa using h
    have hy0 : η.y 0 = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hη) 1; simpa using h
    let a : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 (η.τ / 4), 0, 0⟩
    let b : HeisenbergGroupN 1 := ⟨0, EuclideanSpace.single 0 1, 0⟩
    have hcomm : ⁅a, b⁆ = η := by
      rw [commutatorElement_def]
      ext j
      · fin_cases j; simp [a, b, hx0]
      · fin_cases j; simp [a, b, hy0]
      · simp only [a, b, HeisenbergGroupN.mul_τ, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y,
          HeisenbergGroupN.inv_x, HeisenbergGroupN.inv_y, HeisenbergGroupN.inv_τ,
          inner_zero_left, inner_zero_right, inner_add_left, inner_add_right, inner_neg_left,
          inner_neg_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
          ↓reduceIte, starRingEnd_apply, star_trivial]
        ring
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  dist_one_horizontalEmbed v := by
    rw [dist_comm, HeisenbergGroupN.dist_one_right, HeisenbergGroupN.koranyiNorm_def]
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 1) (v 0) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
        ‖(EuclideanSpace.single (0 : Fin 1) (v 1) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
      Real.sqrt_sq (sq_nonneg ‖v‖), Real.sqrt_sq (norm_nonneg v)]
  contDiff_coords_horizontalEmbed := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hproj : ∀ k : Fin 2, ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) := fun k ↦
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) k).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).contDiff
    fin_cases i
    · exact hproj 0
    · exact hproj 1
    · exact contDiff_const

/-- Homogeneous dimension of `HeisenbergGroupN 1` equals `4`. -/
@[grind =]
theorem homDim_heisenbergGroupNOne : HomogeneousGroup.homDim (HeisenbergGroupN 1) = 4 := by
  rw [HeisenbergGroupN.homDim_eq]
  norm_num

end CarnotGroup
