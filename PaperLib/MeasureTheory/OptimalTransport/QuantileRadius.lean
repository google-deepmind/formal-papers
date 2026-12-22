/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.MeasureTheory.Measure.BallDirectionalWidth

/-!
# Pointwise Quantile Ball Radius and Euclidean Shell-Cap Stability

This module develops, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), the pointwise $\eta$-quantile ball radius $R_{\nu, \eta}(x)$ of a measure $\nu$
around a center $x$ on a pseudometric space, its universal $1$-Lipschitz regularity and annulus
symmetric-difference inclusion, its unconditional open-ball upper bound and exact mass attainment
under zero sphere mass, and quantitative Euclidean spherical shell-cap volume and moving-ball
integral Lipschitz estimates on `EuclideanSpace ℝ (Fin d)`.

## Main definitions

- `MeasureTheory.admissibleQuantileRadii`: the set of positive open-ball radii around `x`
  capturing at least `ENNReal.ofReal η` mass of `ν`.
- `MeasureTheory.quantileBallRadius`: the pointwise $\eta$-quantile ball radius
  `sInf (admissibleQuantileRadii ν η x)`.
- `MeasureTheory.shellCapConst`: the explicit dimensional constant
  $C_{d, \sigma} = d\,(4 \max(\sigma, 0))^{d - 1}\,\omega_d$ governing Euclidean spherical shell-cap
  volume bounds.

## Main results

- `MeasureTheory.bddBelow_admissibleQuantileRadii`,
  `MeasureTheory.nonempty_admissibleQuantileRadii`,
  `MeasureTheory.quantileBallRadius_nonneg`, `MeasureTheory.quantileBallRadius_mono`,
  `MeasureTheory.quantileBallRadius_anti_measure`, `MeasureTheory.quantileBallRadius_le_dist_add`:
  domain guards, monotonicity in threshold and measure, and ball-containment bounds.
- `MeasureTheory.abs_quantileBallRadius_sub_le_dist`,
  `MeasureTheory.lipschitzWith_one_quantileBallRadius`,
  `MeasureTheory.continuous_quantileBallRadius`,
  `MeasureTheory.symmDiff_ball_quantileBallRadius_subset_annulus`: universal $1$-Lipschitz
  regularity and annulus containment of the symmetric difference of two quantile balls.
- `MeasureTheory.measure_ball_quantileBallRadius_le`,
  `MeasureTheory.le_measure_closedBall_quantileBallRadius`,
  `MeasureTheory.quantileBallRadius_pos`, `MeasureTheory.measure_ball_quantileBallRadius_eq`,
  `MeasureTheory.measure_ball_quantileBallRadius_eq_of_absolutelyContinuous`: left-continuity upper
  bound, closed-ball lower bound, strict positivity, and exact mass attainment under zero sphere
  mass and Euclidean absolute continuity.
- `MeasureTheory.volume_annulus_inter_ball_le`, `MeasureTheory.volume_real_annulus_inter_ball_le`,
  `MeasureTheory.abs_setIntegral_ball_sub_le_dist_center`,
  `MeasureTheory.abs_setIntegral_ball_quantileBallRadius_sub_le_dist`,
  `MeasureTheory.abs_setIntegral_ball_quantileBallRadius_sub_le`: Euclidean spherical shell-cap
  volume bound and Lipschitz continuity of moving-ball and quantile-ball integrals of bounded
  compactly supported functions.
- `MeasureTheory.quantileBallRadius_restrict_ball_fin_one_witness`,
  `MeasureTheory.quantileBallRadius_dirac_zero_fin_one_witness`,
  `MeasureTheory.quantileBallRadius_dirac_single_fin_one_witness`,
  `MeasureTheory.volume_annulus_inter_ball_fin_zero_sharpness`: concrete evaluation and sharpness
  witnesses on `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 0)`.

## References

- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-71050-9.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, 1995, doi:10.1017/cbo9780511623813.
- H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer-Verlag, Berlin, 1996,
  doi:10.1007/978-3-642-62010-2.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5.
* Piotr B. Mucha, Jan Peszek, *A fuzzy $q$-closest alignment model*, arXiv:2210.05319 (2022)
  (source licensed under CC BY 4.0).

## Tags

quantile ball radius, Lipschitz regularity, shell-cap volume, optimal transport, measure theory
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Part 1: Pointwise $\eta$-Quantile Ball Radius on Pseudometric Spaces -/

section PseudoMetricBasics

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The set of positive open-ball radii around `x` capturing at least `ENNReal.ofReal η` mass of
`ν`. -/
def admissibleQuantileRadii (ν : Measure X) (η : ℝ) (x : X) : Set ℝ :=
  {r : ℝ | 0 < r ∧ ENNReal.ofReal η ≤ ν (Metric.ball x r)}

/-- Definitional unfolding of `admissibleQuantileRadii`. -/
theorem admissibleQuantileRadii_def (ν : Measure X) (η : ℝ) (x : X) :
    admissibleQuantileRadii ν η x =
      {r : ℝ | 0 < r ∧ ENNReal.ofReal η ≤ ν (Metric.ball x r)} := by rfl

/-- Membership characterization for `admissibleQuantileRadii`. -/
@[simp, grind =]
theorem mem_admissibleQuantileRadii {ν : Measure X} {η : ℝ} {x : X} {r : ℝ} :
    r ∈ admissibleQuantileRadii ν η x ↔ 0 < r ∧ ENNReal.ofReal η ≤ ν (Metric.ball x r) := by rfl

/-- The pointwise $\eta$-quantile ball radius of `ν` at `x`: the infimum of positive radii `r` such
that `ENNReal.ofReal η ≤ ν (Metric.ball x r)`. -/
def quantileBallRadius (ν : Measure X) (η : ℝ) (x : X) : ℝ :=
  sInf (admissibleQuantileRadii ν η x)

/-- Definitional unfolding of `quantileBallRadius`. -/
theorem quantileBallRadius_def (ν : Measure X) (η : ℝ) (x : X) :
    quantileBallRadius ν η x = sInf (admissibleQuantileRadii ν η x) := by rfl

/-- The set `admissibleQuantileRadii ν η x` is bounded below by `0`. -/
theorem bddBelow_admissibleQuantileRadii (ν : Measure X) (η : ℝ) (x : X) :
    BddBelow (admissibleQuantileRadii ν η x) :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

/-- Whenever `ENNReal.ofReal η < ν Set.univ`, `admissibleQuantileRadii ν η x` is nonempty at every
center `x`. -/
theorem nonempty_admissibleQuantileRadii {ν : Measure X} {η : ℝ}
    (hη : ENNReal.ofReal η < ν Set.univ) (x : X) :
    (admissibleQuantileRadii ν η x).Nonempty := by
  have hunion : (⋃ n : ℕ, Metric.ball x ((n : ℝ) + 1)) = Set.univ := by
    ext y
    simp only [mem_iUnion, Metric.mem_ball, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist y x)
    exact ⟨n, by linarith⟩
  have hmono : Monotone fun n : ℕ ↦ Metric.ball x ((n : ℝ) + 1) := fun _ _ hmn ↦
    Metric.ball_subset_ball (by gcongr)
  have htend : Tendsto (fun n : ℕ ↦ ν (Metric.ball x ((n : ℝ) + 1))) atTop (𝓝 (ν Set.univ)) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hη)).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn.le⟩

/-- Sharpness of the total-mass guard: if `ν Set.univ < ENNReal.ofReal η`, then no open ball can
capture mass `ENNReal.ofReal η`, so `admissibleQuantileRadii ν η x = ∅`. -/
theorem admissibleQuantileRadii_eq_empty_of_measure_univ_lt {ν : Measure X} {η : ℝ}
    (h : ν Set.univ < ENNReal.ofReal η) (x : X) :
    admissibleQuantileRadii ν η x = ∅ := by
  ext r; simp only [mem_admissibleQuantileRadii, mem_empty_iff_false, iff_false]
  exact fun ⟨_, hr⟩ ↦ not_lt_of_ge (hr.trans (measure_mono (Set.subset_univ _))) h

/-- When `ν Set.univ < ENNReal.ofReal η`, `quantileBallRadius ν η x` defaults to `0`. -/
theorem quantileBallRadius_eq_zero_of_measure_univ_lt {ν : Measure X} {η : ℝ}
    (h : ν Set.univ < ENNReal.ofReal η) (x : X) : quantileBallRadius ν η x = 0 := by
  rw [quantileBallRadius_def, admissibleQuantileRadii_eq_empty_of_measure_univ_lt h x,
    Real.sInf_empty]

/-- For nonpositive thresholds `η ≤ 0`, every positive radius is admissible. -/
theorem admissibleQuantileRadii_of_nonpos {η : ℝ} (hη : η ≤ 0) (ν : Measure X) (x : X) :
    admissibleQuantileRadii ν η x = Set.Ioi 0 := by
  ext r; simp [ENNReal.ofReal_eq_zero.mpr hη]

/-- The pointwise quantile ball radius is always nonnegative. -/
theorem quantileBallRadius_nonneg (ν : Measure X) (η : ℝ) (x : X) :
    0 ≤ quantileBallRadius ν η x := Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- For nonpositive thresholds `η ≤ 0`, `quantileBallRadius ν η x = 0`. -/
theorem quantileBallRadius_eq_zero_of_nonpos {η : ℝ} (hη : η ≤ 0) (ν : Measure X) (x : X) :
    quantileBallRadius ν η x = 0 := by
  rw [quantileBallRadius_def, admissibleQuantileRadii_of_nonpos hη ν x, csInf_Ioi]

/-- Any positive radius `r` whose open ball around `x` has `ν`-mass at least `ENNReal.ofReal η`
bounds `quantileBallRadius ν η x` from above. -/
theorem quantileBallRadius_le_of_mem {ν : Measure X} {η : ℝ} {x : X} {r : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal η ≤ ν (Metric.ball x r)) :
    quantileBallRadius ν η x ≤ r :=
  csInf_le (bddBelow_admissibleQuantileRadii ν η x) ⟨hr, h⟩

/-- Under `ENNReal.ofReal η < ν Set.univ`, any uniform lower bound across all admissible radii at
`x` bounds `quantileBallRadius ν η x` from below. -/
theorem le_quantileBallRadius_of_forall {ν : Measure X} {η : ℝ} {x : X} {b : ℝ}
    (hη : ENNReal.ofReal η < ν Set.univ)
    (hb : ∀ r > 0, ENNReal.ofReal η ≤ ν (Metric.ball x r) → b ≤ r) :
    b ≤ quantileBallRadius ν η x :=
  le_csInf (nonempty_admissibleQuantileRadii hη x) fun r hr ↦ hb r hr.1 hr.2

/-- Monotonicity of `quantileBallRadius` in the mass threshold `η` whenever the upper threshold is
strictly below `ν Set.univ`. -/
theorem quantileBallRadius_mono {ν : Measure X} {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (hν : ENNReal.ofReal η₂ < ν Set.univ) (x : X) :
    quantileBallRadius ν η₁ x ≤ quantileBallRadius ν η₂ x :=
  le_quantileBallRadius_of_forall hν fun _ hr hmem ↦
    quantileBallRadius_le_of_mem hr ((ENNReal.ofReal_le_ofReal hη).trans hmem)

/-- Anti-monotonicity of `quantileBallRadius` with respect to setwise dominance `ν₁ ≤ ν₂`. -/
theorem quantileBallRadius_anti_measure {ν₁ ν₂ : Measure X} (hν : ν₁ ≤ ν₂) {η : ℝ}
    (hη : ENNReal.ofReal η < ν₁ Set.univ) (x : X) :
    quantileBallRadius ν₂ η x ≤ quantileBallRadius ν₁ η x :=
  le_quantileBallRadius_of_forall hη fun r hr hmem ↦
    quantileBallRadius_le_of_mem hr (hmem.trans (hν (Metric.ball x r)))

/-- Ball-containment upper bound: if `Metric.ball x₀ R` (`0 < R`) already captures at least
`ENNReal.ofReal η` mass of `ν`, then `quantileBallRadius ν η x ≤ dist x x₀ + R` for every `x`. -/
theorem quantileBallRadius_le_dist_add {ν : Measure X} {η : ℝ} {x₀ : X} {R : ℝ} (hR : 0 < R)
    (h : ENNReal.ofReal η ≤ ν (Metric.ball x₀ R)) (x : X) :
    quantileBallRadius ν η x ≤ dist x x₀ + R := by
  refine quantileBallRadius_le_of_mem (add_pos_of_nonneg_of_pos dist_nonneg hR)
    (h.trans (measure_mono fun z hz ↦ ?_))
  rw [Metric.mem_ball] at hz ⊢
  calc dist z x ≤ dist z x₀ + dist x₀ x := dist_triangle z x₀ x
    _ < R + dist x₀ x := by gcongr
    _ = dist x x₀ + R := by rw [dist_comm x₀ x, add_comm]

/-! ### Part 2: Universal $1$-Lipschitz Continuity and Annulus Symmetric Difference -/

/-- One-sided triangle inequality for `quantileBallRadius` under `ENNReal.ofReal η < ν Set.univ`. -/
theorem quantileBallRadius_le_add_dist {ν : Measure X} {η : ℝ}
    (hη : ENNReal.ofReal η < ν Set.univ) (x x' : X) :
    quantileBallRadius ν η x ≤ quantileBallRadius ν η x' + dist x x' := by
  rw [← sub_le_iff_le_add]
  refine le_quantileBallRadius_of_forall hη fun r hr hmem ↦ ?_
  linarith [quantileBallRadius_le_dist_add hr hmem x]

/-- Pointwise $1$-Lipschitz bound `|quantileBallRadius ν η x - quantileBallRadius ν η x'| ≤
dist x x'` on any pseudometric space whenever `ENNReal.ofReal η < ν Set.univ`. -/
theorem abs_quantileBallRadius_sub_le_dist {ν : Measure X} {η : ℝ}
    (hη : ENNReal.ofReal η < ν Set.univ) (x x' : X) :
    |quantileBallRadius ν η x - quantileBallRadius ν η x'| ≤ dist x x' := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [quantileBallRadius_le_add_dist hη x x'],
    by linarith [quantileBallRadius_le_add_dist hη x' x, dist_comm x x']⟩

/-- For `ENNReal.ofReal η < ν Set.univ`, `x ↦ quantileBallRadius ν η x` is $1$-Lipschitz. -/
theorem lipschitzWith_one_quantileBallRadius {ν : Measure X} {η : ℝ}
    (hη : ENNReal.ofReal η < ν Set.univ) : LipschitzWith 1 (quantileBallRadius ν η) :=
  LipschitzWith.of_dist_le_mul fun x x' ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_quantileBallRadius_sub_le_dist hη x x'

/-- Continuity of `x ↦ quantileBallRadius ν η x` when `ENNReal.ofReal η < ν Set.univ`. -/
theorem continuous_quantileBallRadius {ν : Measure X} {η : ℝ}
    (hη : ENNReal.ofReal η < ν Set.univ) : Continuous (quantileBallRadius ν η) :=
  (lipschitzWith_one_quantileBallRadius hη).continuous

/-- Enlargement inclusion `B(x, R(x)) ⊆ B(x', R(x') + 2 * dist x x')` for quantile balls. -/
theorem ball_quantileBallRadius_subset_add_two_mul_dist {ν : Measure X} {η : ℝ}
    (hη : ENNReal.ofReal η < ν Set.univ) (x x' : X) :
    Metric.ball x (quantileBallRadius ν η x) ⊆
      Metric.ball x' (quantileBallRadius ν η x' + 2 * dist x x') := fun z hz ↦ by
  rw [Metric.mem_ball] at hz ⊢
  linarith [quantileBallRadius_le_add_dist hη x x', dist_triangle z x x']

/-- The symmetric difference of two $\eta$-quantile balls around `x` and `x'` lies inside the
spherical shell around `x'` of inner radius `R(x') - 2 * dist x x'` and outer radius
`R(x') + 2 * dist x x'`. -/
theorem symmDiff_ball_quantileBallRadius_subset_annulus {ν : Measure X} {η : ℝ}
    (hη : ENNReal.ofReal η < ν Set.univ) (x x' : X) :
    symmDiff (Metric.ball x (quantileBallRadius ν η x))
        (Metric.ball x' (quantileBallRadius ν η x')) ⊆
      {z : X | quantileBallRadius ν η x' - 2 * dist x x' ≤ dist z x' ∧
        dist z x' < quantileBallRadius ν η x' + 2 * dist x x'} := by
  rintro z (⟨hzx, hzx'⟩ | ⟨hzx', hzx⟩)
  · have hout := ball_quantileBallRadius_subset_add_two_mul_dist hη x x' hzx
    rw [Metric.mem_ball, not_lt] at hzx'; rw [Metric.mem_ball] at hout
    exact ⟨by linarith [dist_nonneg (x := x) (y := x')], hout⟩
  · rw [Metric.mem_ball, not_lt] at hzx; rw [Metric.mem_ball] at hzx'
    have hlip := quantileBallRadius_le_add_dist hη x' x
    have htri := dist_triangle z x' x
    rw [dist_comm x' x] at hlip htri
    exact ⟨by linarith, by linarith [dist_nonneg (x := x) (y := x')]⟩

/-- Unconditional left-continuity upper bound: the open ball of radius `quantileBallRadius ν η x`
always has `ν`-measure at most `ENNReal.ofReal η`. -/
theorem measure_ball_quantileBallRadius_le (ν : Measure X) (η : ℝ) (x : X) :
    ν (Metric.ball x (quantileBallRadius ν η x)) ≤ ENNReal.ofReal η := by
  set R := quantileBallRadius ν η x
  rcases eq_or_lt_of_le (quantileBallRadius_nonneg ν η x) with hR0 | hRpos
  · rw [show R = 0 from hR0.symm, Metric.ball_zero, measure_empty]; exact zero_le
  · let seq : ℕ → ℝ := fun n ↦ R * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have hpos : ∀ n, 0 < seq n := fun n ↦ by dsimp only [seq]; positivity
    have hlt : ∀ n, seq n < R := fun n ↦ by
      dsimp only [seq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; nlinarith
    have hmono : Monotone fun n ↦ Metric.ball x (seq n) := fun m n hmn ↦
      Metric.ball_subset_ball <| by
        dsimp only [seq]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn; nlinarith
    have hunion : (⋃ n : ℕ, Metric.ball x (seq n)) = Metric.ball x R := by
      ext z; simp only [mem_iUnion, Metric.mem_ball]
      refine ⟨fun ⟨n, hn⟩ ↦ hn.trans (hlt n), fun hz ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (R / (R - dist z x))
      refine ⟨n, ?_⟩; dsimp only [seq]
      have hmul : R < (n : ℝ) * (R - dist z x) := (div_lt_iff₀ (sub_pos.2 hz)).1 hn
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; nlinarith
    rw [← hunion, hmono.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    by_contra hge; push Not at hge
    exact not_lt_of_ge (quantileBallRadius_le_of_mem (hpos n) hge.le) (hlt n)

end PseudoMetricBasics

/-! ### Part 3: Closed-Ball Lower Bound, Positivity, and Exact Attainment -/

section OpensMeasurablePseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Downward-continuity closed-ball lower bound: for a finite measure `ν` with
`ENNReal.ofReal η < ν Set.univ`, the closed ball of radius `quantileBallRadius ν η x` has `ν`-mass
at least `ENNReal.ofReal η`. -/
theorem le_measure_closedBall_quantileBallRadius {ν : Measure X} [IsFiniteMeasure ν] {η : ℝ}
    (hη : ENNReal.ofReal η < ν Set.univ) (x : X) :
    ENNReal.ofReal η ≤ ν (Metric.closedBall x (quantileBallRadius ν η x)) := by
  set R := quantileBallRadius ν η x
  let B : ℕ → Set X := fun n ↦ Metric.ball x (R + 1 / ((n : ℝ) + 1))
  have hB_inter : (⋂ n : ℕ, B n) = Metric.closedBall x R := by
    ext z; simp only [mem_iInter, B, Metric.mem_ball, Metric.mem_closedBall]
    refine ⟨fun hz ↦ ?_, fun hz n ↦ lt_add_of_le_of_pos hz (by positivity)⟩
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
    linarith [hz n]
  have htend : Tendsto (fun n ↦ ν (B n)) atTop (𝓝 (ν (Metric.closedBall x R))) := by
    rw [← hB_inter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
      (fun _ _ hmn ↦ Metric.ball_subset_ball (by gcongr)) ⟨0, measure_ne_top ν _⟩
  refine ge_of_tendsto' htend fun n ↦ ?_
  obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt (nonempty_admissibleQuantileRadii hη x)
    (lt_add_of_pos_right R (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  exact hr_mem.2.trans (measure_mono (Metric.ball_subset_ball hr_lt.le))

end OpensMeasurablePseudoMetric

section ExactAttainment

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Strict positivity of `quantileBallRadius ν η x` at any atom-free point `ν {x} = 0` of a locally
finite measure `ν` when `0 < η` and `ENNReal.ofReal η < ν Set.univ`. -/
theorem quantileBallRadius_pos {ν : Measure X} [IsLocallyFiniteMeasure ν] {η : ℝ} {x : X}
    (hη₀ : 0 < η) (hη : ENNReal.ofReal η < ν Set.univ) (hx : ν {x} = 0) :
    0 < quantileBallRadius ν η x := by
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := (ν.finiteAt_nhds x).exists_mem_basis Metric.nhds_basis_ball
  let U : ℕ → Set X := fun n ↦ Metric.ball x (r₀ / ((n : ℝ) + 1))
  have hU_inter : (⋂ n : ℕ, U n) = {x} := by
    ext z; simp only [mem_iInter, mem_singleton_iff, U, Metric.mem_ball]
    refine ⟨fun hz ↦ dist_le_zero.1 ?_, fun h n ↦ by rw [h, dist_self]; positivity⟩
    by_contra hpos; push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (r₀ / dist z x)
    have hmul : r₀ < (n : ℝ) * dist z x := (div_lt_iff₀ hpos).1 hn
    have hzn := hz n
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hzn
    nlinarith
  have hU0 : U 0 = Metric.ball x r₀ := by simp [U]
  have htend : Tendsto (fun n ↦ ν (U n)) atTop (𝓝 (ν {x})) := by
    rw [← hU_inter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
      (fun _ _ hmn ↦ Metric.ball_subset_ball (div_le_div_of_nonneg_left hr₀_pos.le (by positivity)
        (by gcongr))) ⟨0, hU0 ▸ hr₀_lt.ne⟩
  have h0lt : ν {x} < ENNReal.ofReal η := hx ▸ ENNReal.ofReal_pos.2 hη₀
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds h0lt)).exists
  refine (by positivity : (0 : ℝ) < r₀ / ((n : ℝ) + 1)).trans_le
    (le_quantileBallRadius_of_forall hη fun r _ hr_mem ↦ ?_)
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge (hr_mem.trans (measure_mono (Metric.ball_subset_ball hlt.le))) hn

/-- Exact mass attainment: for a finite measure `ν` on a metric space with open sets measurable, if
`0 < η`, `ENNReal.ofReal η < ν Set.univ`, `ν {x} = 0`, and every positive-radius sphere centered at
`x` is `ν`-null, then `ν (Metric.ball x (quantileBallRadius ν η x)) = ENNReal.ofReal η`. -/
theorem measure_ball_quantileBallRadius_eq {ν : Measure X} [IsFiniteMeasure ν] {η : ℝ} {x : X}
    (hη₀ : 0 < η) (hη : ENNReal.ofReal η < ν Set.univ) (hx : ν {x} = 0)
    (hsphere : ∀ r > 0, ν (Metric.sphere x r) = 0) :
    ν (Metric.ball x (quantileBallRadius ν η x)) = ENNReal.ofReal η := by
  have hpos : 0 < quantileBallRadius ν η x := quantileBallRadius_pos hη₀ hη hx
  refine le_antisymm (measure_ball_quantileBallRadius_le ν η x) ?_
  calc ENNReal.ofReal η
      ≤ ν (Metric.closedBall x (quantileBallRadius ν η x)) :=
        le_measure_closedBall_quantileBallRadius hη x
    _ = ν (Metric.ball x (quantileBallRadius ν η x) ∪
          Metric.sphere x (quantileBallRadius ν η x)) := by rw [Metric.ball_union_sphere]
    _ ≤ ν (Metric.ball x (quantileBallRadius ν η x)) +
          ν (Metric.sphere x (quantileBallRadius ν η x)) := measure_union_le _ _
    _ = ν (Metric.ball x (quantileBallRadius ν η x)) := by rw [hsphere _ hpos, add_zero]

/-- Real-valued exact mass attainment `ν.real (Metric.ball x (quantileBallRadius ν η x)) = η` under
zero sphere mass. -/
theorem measureReal_ball_quantileBallRadius_eq {ν : Measure X} [IsFiniteMeasure ν] {η : ℝ} {x : X}
    (hη₀ : 0 < η) (hη : ENNReal.ofReal η < ν Set.univ) (hx : ν {x} = 0)
    (hsphere : ∀ r > 0, ν (Metric.sphere x r) = 0) :
    ν.real (Metric.ball x (quantileBallRadius ν η x)) = η := by
  rw [measureReal_def, measure_ball_quantileBallRadius_eq hη₀ hη hx hsphere,
    ENNReal.toReal_ofReal hη₀.le]

end ExactAttainment

section EuclideanAttainment

private lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h
  simp at h0

private lemma volume_singleton_euclideanSpace {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) :
    volume ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  rw [← Metric.sphere_zero]
  exact Measure.addHaar_sphere volume x 0

/-- On `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), any finite measure `ν ≪ volume` has strictly
positive `quantileBallRadius ν η x` whenever `0 < η` and `ENNReal.ofReal η < ν Set.univ`. -/
theorem quantileBallRadius_pos_of_absolutelyContinuous {d : ℕ} [NeZero d]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] (hν : ν ≪ volume) {η : ℝ}
    (hη₀ : 0 < η) (hη : ENNReal.ofReal η < ν Set.univ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < quantileBallRadius ν η x :=
  quantileBallRadius_pos hη₀ hη (hν (volume_singleton_euclideanSpace x))

/-- On `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), any finite measure `ν ≪ volume` attains exact
ball mass `ν (Metric.ball x (quantileBallRadius ν η x)) = ENNReal.ofReal η` whenever `0 < η` and
`ENNReal.ofReal η < ν Set.univ`. -/
theorem measure_ball_quantileBallRadius_eq_of_absolutelyContinuous {d : ℕ} [NeZero d]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] (hν : ν ≪ volume) {η : ℝ}
    (hη₀ : 0 < η) (hη : ENNReal.ofReal η < ν Set.univ) (x : EuclideanSpace ℝ (Fin d)) :
    ν (Metric.ball x (quantileBallRadius ν η x)) = ENNReal.ofReal η := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  exact measure_ball_quantileBallRadius_eq hη₀ hη (hν (volume_singleton_euclideanSpace x))
    fun r _ ↦ hν (Measure.addHaar_sphere volume x r)

/-- Real-valued Euclidean absolute-continuity corollary
`ν.real (Metric.ball x (quantileBallRadius ν η x)) = η`. -/
theorem measureReal_ball_quantileBallRadius_eq_of_absolutelyContinuous {d : ℕ} [NeZero d]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] (hν : ν ≪ volume) {η : ℝ}
    (hη₀ : 0 < η) (hη : ENNReal.ofReal η < ν Set.univ) (x : EuclideanSpace ℝ (Fin d)) :
    ν.real (Metric.ball x (quantileBallRadius ν η x)) = η := by
  rw [measureReal_def,
    measure_ball_quantileBallRadius_eq_of_absolutelyContinuous hν hη₀ hη x,
    ENNReal.toReal_ofReal hη₀.le]

end EuclideanAttainment

/-! ### Part 4: Euclidean Spherical Shell-Cap Volume and Moving-Ball Integral Lipschitz Bounds -/

section ShellCapVolume

/-- Explicit dimensional constant $C_{d, \sigma} = d\,(4 \max(\sigma, 0))^{d - 1}\,\omega_d$
bounding the Lebesgue volume of the intersection of any ball $B(y, \sigma)$ in
`EuclideanSpace ℝ (Fin d)` with any spherical shell $\{z \mid R_1 \le \mathrm{dist}\,z\,x' < R_2\}$.
-/
def shellCapConst (d : ℕ) (σ : ℝ) : ℝ :=
  (d : ℝ) * (4 * max σ 0) ^ (d - 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Definitional unfolding of `shellCapConst`. -/
theorem shellCapConst_def (d : ℕ) (σ : ℝ) :
    shellCapConst d σ =
      (d : ℝ) * (4 * max σ 0) ^ (d - 1) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by rfl

/-- `shellCapConst d σ` is nonnegative for all `d : ℕ` and `σ : ℝ`. -/
theorem shellCapConst_nonneg (d : ℕ) (σ : ℝ) : 0 ≤ shellCapConst d σ := by
  rw [shellCapConst_def]
  positivity

private lemma volume_real_ball_eq_pow_mul_unit {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [zero_pow (NeZero.ne d)]
  · rw [measureReal_def, measureReal_def, EuclideanSpace.volume_ball, EuclideanSpace.volume_ball,
      Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le]

private lemma shell_directional_width {d : ℕ} {x' y : EuclideanSpace ℝ (Fin d)} {σ R₁ R₂ : ℝ}
    (hσ : 0 < σ) (hD : 2 * σ < dist y x') :
    let e := (dist y x')⁻¹ • (y - x')
    let S := {z : EuclideanSpace ℝ (Fin d) | z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂}
    ‖e‖ = 1 ∧ ∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ t : ℝ, z₂ - z₁ = t • e → |t| ≤ Real.sqrt 2 * (R₂ - R₁) := by
  set D := dist y x'
  have hD_pos : 0 < D := by linarith
  set e : EuclideanSpace ℝ (Fin d) := D⁻¹ • (y - x')
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), ← dist_eq_norm,
      inv_mul_cancel₀ hD_pos.ne']
  have he_self : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hDe : D • e = y - x' := by
    dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul]
  have hcone : ∀ z : EuclideanSpace ℝ (Fin d), z ∈ Metric.ball y σ →
      σ < inner ℝ e (z - x') ∧ ‖z - x'‖ ≤ Real.sqrt 2 * inner ℝ e (z - x') := by
    intro z hz
    have hv : ‖z - y‖ < σ := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have hu_eq : z - x' = (z - y) + D • e := by rw [hDe, sub_add_sub_cancel]
    set s := inner ℝ e (z - y)
    have hs_abs : |s| ≤ ‖z - y‖ := by
      calc |inner ℝ e (z - y)| ≤ ‖e‖ * ‖z - y‖ := abs_real_inner_le_norm e (z - y)
        _ = ‖z - y‖ := by rw [he_norm, one_mul]
    have ha_eq : inner ℝ e (z - x') = s + D := by
      rw [hu_eq, inner_add_right, inner_smul_right, he_self, mul_one]
    have ha_gt : σ < inner ℝ e (z - x') := by
      linarith [(abs_le.mp hs_abs).1]
    have hu_sq : ‖z - x'‖ ^ 2 = ‖z - y‖ ^ 2 + 2 * D * s + D ^ 2 := by
      rw [hu_eq, norm_add_sq_real, inner_smul_right, real_inner_comm e (z - y), norm_smul,
        Real.norm_of_nonneg hD_pos.le, he_norm, mul_one]
      ring
    have hsq_le : ‖z - x'‖ ^ 2 ≤ (Real.sqrt 2 * inner ℝ e (z - x')) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ha_eq, hu_sq]
      nlinarith [sq_nonneg s, norm_nonneg (z - y)]
    exact ⟨ha_gt, le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg 2) (hσ.trans ha_gt).le)⟩
  refine ⟨he_norm, fun z₁ ⟨hz₁_ball, hz₁_lo, hz₁_hi⟩ z₂ ⟨hz₂_ball, hz₂_lo, hz₂_hi⟩ t ht ↦ ?_⟩
  obtain ⟨ha₁_gt, hu₁_le⟩ := hcone z₁ hz₁_ball
  obtain ⟨ha₂_gt, hu₂_le⟩ := hcone z₂ hz₂_ball
  set u₁ := z₁ - x'
  set u₂ := z₂ - x'
  set a₁ := inner ℝ e u₁
  set a₂ := inner ℝ e u₂
  have hu₂_eq : u₂ = u₁ + t • e := by
    dsimp only [u₁, u₂]; rw [← ht]; abel
  have ha₂_eq : a₂ = a₁ + t := by
    dsimp only [a₂, a₁]; rw [hu₂_eq, inner_add_right, inner_smul_right, he_self, mul_one]
  have hdiff_sq : t * (a₁ + a₂) = (‖u₂‖ - ‖u₁‖) * (‖u₁‖ + ‖u₂‖) := by
    have hnsq : ‖u₂‖ ^ 2 = ‖u₁‖ ^ 2 + 2 * t * a₁ + t ^ 2 := by
      rw [hu₂_eq, norm_add_sq_real, inner_smul_right, real_inner_comm e u₁, norm_smul, he_norm,
        mul_one, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [ha₂_eq, hnsq]
  have ha_pos : 0 < a₁ + a₂ := by linarith
  have habs_eq : |t| * (a₁ + a₂) = |‖u₂‖ - ‖u₁‖| * (‖u₁‖ + ‖u₂‖) := by
    have hsum_nonneg : 0 ≤ ‖u₁‖ + ‖u₂‖ := by positivity
    calc |t| * (a₁ + a₂) = |t * (a₁ + a₂)| := by rw [abs_mul, abs_of_pos ha_pos]
      _ = |(‖u₂‖ - ‖u₁‖) * (‖u₁‖ + ‖u₂‖)| := by rw [hdiff_sq]
      _ = |‖u₂‖ - ‖u₁‖| * (‖u₁‖ + ‖u₂‖) := by rw [abs_mul, abs_of_nonneg hsum_nonneg]
  rw [dist_eq_norm] at hz₁_lo hz₁_hi hz₂_lo hz₂_hi
  have hrad_diff : |‖u₂‖ - ‖u₁‖| ≤ R₂ - R₁ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod_le : |‖u₂‖ - ‖u₁‖| * (‖u₁‖ + ‖u₂‖) ≤
      (R₂ - R₁) * (Real.sqrt 2 * (a₁ + a₂)) := by
    refine mul_le_mul hrad_diff (by linarith) (by positivity) (by linarith)
  nlinarith

private lemma measurableSet_ball_inter_annulus {d : ℕ}
    (y x' : EuclideanSpace ℝ (Fin d)) (σ R₁ R₂ : ℝ) :
    MeasurableSet {z : EuclideanSpace ℝ (Fin d) |
      z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂} :=
  measurableSet_ball.inter
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet.inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet)

private lemma volume_real_annulus_inter_ball_le_near {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ)
    {x' y : EuclideanSpace ℝ (Fin d)} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (hwide : R₂ - R₁ < σ)
    (hnear : dist y x' ≤ 2 * σ) :
    volume.real {z : EuclideanSpace ℝ (Fin d) |
      z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂} ≤
      shellCapConst d σ * (R₂ - R₁) := by
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂}
  set ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_nonneg : 0 ≤ ω := measureReal_nonneg
  have hC_eq : shellCapConst d σ = (d : ℝ) * (4 * σ) ^ (d - 1) * ω := by
    rw [shellCapConst_def, max_eq_left hσ.le]
  by_cases hR₁_big : 3 * σ ≤ R₁
  · have hempty : S = ∅ := by
      ext z
      simp only [S, mem_ofPred_eq, Metric.mem_ball, mem_empty_iff_false, iff_false]
      rintro ⟨hzy, hzx', -⟩
      linarith [dist_triangle z y x']
    rw [hempty, measureReal_empty]
    exact mul_nonneg (shellCapConst_nonneg d σ) (sub_nonneg.mpr hR)
  · push Not at hR₁_big
    by_cases hR₂_nonpos : R₂ ≤ 0
    · have hempty : S = ∅ := by
        ext z
        simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, -, hzx'⟩
        linarith [dist_nonneg (x := z) (y := x')]
      rw [hempty, measureReal_empty]
      exact mul_nonneg (shellCapConst_nonneg d σ) (sub_nonneg.mpr hR)
    · push Not at hR₂_nonpos
      set r₀ := max R₁ 0
      have hr₀_nonneg : 0 ≤ r₀ := le_max_right R₁ 0
      have hr₀_le_R₂ : r₀ ≤ R₂ := max_le hR hR₂_nonpos.le
      have hR₂_lt : R₂ < 4 * σ := by linarith
      have hS_sub : S ⊆ Metric.ball x' R₂ \ Metric.ball x' r₀ := fun z ⟨_, hlo, hhi⟩ ↦
        ⟨Metric.mem_ball.mpr hhi, fun hmem ↦
          not_lt_of_ge (max_le hlo dist_nonneg) (Metric.mem_ball.mp hmem)⟩
      have hsdiff : volume.real (Metric.ball x' R₂ \ Metric.ball x' r₀) =
          (R₂ ^ d - r₀ ^ d) * ω := by
        rw [measureReal_def, measure_sdiff (Metric.ball_subset_ball hr₀_le_R₂)
          measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
          ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball hr₀_le_R₂))
            measure_ball_lt_top.ne, ← measureReal_def, ← measureReal_def,
          volume_real_ball_eq_pow_mul_unit x' hR₂_nonpos.le,
          volume_real_ball_eq_pow_mul_unit x' hr₀_nonneg, sub_mul]
      have hgeom : R₂ ^ d - r₀ ^ d ≤ (d : ℝ) * (4 * σ) ^ (d - 1) * (R₂ - R₁) := by
        rw [← geom_sum₂_mul R₂ r₀ d]
        have hsum_le : ∑ i ∈ Finset.range d, R₂ ^ i * r₀ ^ (d - 1 - i) ≤
            (d : ℝ) * (4 * σ) ^ (d - 1) := by
          calc ∑ i ∈ Finset.range d, R₂ ^ i * r₀ ^ (d - 1 - i)
              ≤ ∑ _i ∈ Finset.range d, (4 * σ) ^ (d - 1) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi_lt : i < d := Finset.mem_range.mp hi
                calc R₂ ^ i * r₀ ^ (d - 1 - i)
                    ≤ (4 * σ) ^ i * (4 * σ) ^ (d - 1 - i) :=
                      mul_le_mul (pow_le_pow_left₀ hR₂_nonpos.le hR₂_lt.le i)
                        (pow_le_pow_left₀ hr₀_nonneg (hr₀_le_R₂.trans hR₂_lt.le) _)
                        (pow_nonneg hr₀_nonneg _) (by positivity)
                  _ = (4 * σ) ^ (d - 1) := by
                      rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt hi_lt)]
            _ = (d : ℝ) * (4 * σ) ^ (d - 1) := by simp
        exact mul_le_mul hsum_le (by grind) (sub_nonneg.mpr hr₀_le_R₂) (by positivity)
      calc volume.real S
          ≤ volume.real (Metric.ball x' R₂ \ Metric.ball x' r₀) :=
            measureReal_mono hS_sub
              ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
        _ = (R₂ ^ d - r₀ ^ d) * ω := hsdiff
        _ ≤ ((d : ℝ) * (4 * σ) ^ (d - 1) * (R₂ - R₁)) * ω :=
            mul_le_mul_of_nonneg_right hgeom hω_nonneg
        _ = shellCapConst d σ * (R₂ - R₁) := by rw [hC_eq]; ring

private lemma volume_real_annulus_inter_ball_le_far {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ)
    {x' y : EuclideanSpace ℝ (Fin d)} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (hfar : 2 * σ < dist y x') :
    volume.real {z : EuclideanSpace ℝ (Fin d) |
      z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂} ≤
      shellCapConst d σ * (R₂ - R₁) := by
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂}
  set ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_nonneg : 0 ≤ ω := measureReal_nonneg
  have hC_eq : shellCapConst d σ = (d : ℝ) * (4 * σ) ^ (d - 1) * ω := by
    rw [shellCapConst_def, max_eq_left hσ.le]
  have hpow_le : σ ^ (d - 1) ≤ (4 * σ) ^ (d - 1) := by gcongr; linarith
  obtain ⟨he_norm, hw_diam⟩ := shell_directional_width (R₁ := R₁) (R₂ := R₂) hσ hfar
  have hS_meas : MeasurableSet S := measurableSet_ball_inter_annulus y x' σ R₁ R₂
  have hw_nonneg : 0 ≤ Real.sqrt 2 * (R₂ - R₁) :=
    mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr hR)
  have hdir := volume_real_le_mul_volume_real_ball_of_directional_width he_norm
    hS_meas.nullMeasurableSet hw_diam hσ hw_nonneg (fun _ hz ↦ hz.1)
  rw [finrank_euclideanSpace_fin, volume_real_ball_eq_pow_mul_unit y hσ.le] at hdir
  have hsqrt2_le_pi : Real.sqrt 2 ≤ Real.sqrt Real.pi :=
    Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hsqrtd_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [sq]
    exact_mod_cast Nat.le_mul_self d
  have hratio_le : Real.sqrt 2 * Real.sqrt (d : ℝ) / Real.sqrt Real.pi ≤ (d : ℝ) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    calc Real.sqrt 2 * Real.sqrt (d : ℝ)
        ≤ Real.sqrt Real.pi * (d : ℝ) :=
          mul_le_mul hsqrt2_le_pi hsqrtd_le_d (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (d : ℝ) * Real.sqrt Real.pi := mul_comm _ _
  have hsimp :
      (Real.sqrt 2 * (R₂ - R₁) * Real.sqrt (d : ℝ) / (σ * Real.sqrt Real.pi)) * (σ ^ d * ω) =
        (Real.sqrt 2 * Real.sqrt (d : ℝ) / Real.sqrt Real.pi) * σ ^ (d - 1) * ω *
          (R₂ - R₁) := by
    rw [← mul_pow_sub_one (NeZero.ne d) σ]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  calc volume.real S
      ≤ (Real.sqrt 2 * Real.sqrt (d : ℝ) / Real.sqrt Real.pi) * σ ^ (d - 1) * ω *
          (R₂ - R₁) := hsimp ▸ hdir
    _ ≤ shellCapConst d σ * (R₂ - R₁) := by
        rw [hC_eq]
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hR)
        refine mul_le_mul_of_nonneg_right ?_ hω_nonneg
        exact mul_le_mul hratio_le hpow_le (by positivity) (by positivity)

/-- Euclidean spherical shell-cap volume bound: for $d \ge 1$, $\sigma > 0$, all centers
`x' y : EuclideanSpace ℝ (Fin d)`, and all radii `R₁ ≤ R₂`, the Lebesgue volume of
`{z ∈ B(y, σ) | R₁ ≤ dist z x' < R₂}` is at most `shellCapConst d σ * (R₂ - R₁)`. -/
theorem volume_annulus_inter_ball_le {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ)
    (x' y : EuclideanSpace ℝ (Fin d)) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    (volume {z : EuclideanSpace ℝ (Fin d) |
      z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂}).toReal ≤
      shellCapConst d σ * (R₂ - R₁) := by
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂}
  rw [← measureReal_def]
  -- Case 1: wide shell (`σ ≤ R₂ - R₁`), bounded directly by the full ball `B(y, σ)`.
  by_cases hwide : σ ≤ R₂ - R₁
  · set ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
    have hC_eq : shellCapConst d σ = (d : ℝ) * (4 * σ) ^ (d - 1) * ω := by
      rw [shellCapConst_def, max_eq_left hσ.le]
    have hpow_le : σ ^ (d - 1) ≤ (4 * σ) ^ (d - 1) := by gcongr; linarith
    have hsub : volume.real S ≤ volume.real (Metric.ball y σ) :=
      measureReal_mono (fun _ hz ↦ hz.1) measure_ball_lt_top.ne
    have hball : volume.real (Metric.ball y σ) = σ * (σ ^ (d - 1) * ω) := by
      rw [volume_real_ball_eq_pow_mul_unit y hσ.le, ← mul_pow_sub_one (NeZero.ne d) σ, mul_assoc]
    have hcoef : σ ^ (d - 1) * ω ≤ shellCapConst d σ := by
      rw [hC_eq]
      calc σ ^ (d - 1) * ω ≤ 1 * (4 * σ) ^ (d - 1) * ω := by rw [one_mul]; gcongr
        _ ≤ (d : ℝ) * (4 * σ) ^ (d - 1) * ω := by gcongr
    calc volume.real S ≤ σ * (σ ^ (d - 1) * ω) := hball ▸ hsub
      _ ≤ (R₂ - R₁) * shellCapConst d σ :=
          mul_le_mul hwide hcoef (by positivity) (by linarith)
      _ = shellCapConst d σ * (R₂ - R₁) := mul_comm _ _
  · push Not at hwide
    -- Case 2 (near center) vs Case 3 (far center, directional Cavalieri slicing).
    by_cases hnear : dist y x' ≤ 2 * σ
    · exact volume_real_annulus_inter_ball_le_near hσ hR hwide hnear
    · exact volume_real_annulus_inter_ball_le_far hσ hR (not_le.mp hnear)

/-- `Measure.real` form of `volume_annulus_inter_ball_le`. -/
theorem volume_real_annulus_inter_ball_le {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ)
    (x' y : EuclideanSpace ℝ (Fin d)) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    volume.real {z : EuclideanSpace ℝ (Fin d) |
      z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂} ≤
      shellCapConst d σ * (R₂ - R₁) := by
  rw [measureReal_def]
  exact volume_annulus_inter_ball_le hσ x' y hR

private lemma integrable_of_support_subset_ball {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ M : ℝ} (hφ : AEStronglyMeasurable φ volume) (hsupp : Function.support φ ⊆ Metric.ball 0 σ)
    (hM : ∀ u, |φ u| ≤ M) :
    Integrable φ volume := by
  have hdom : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ).indicator fun _ ↦ M)
      volume :=
    (integrableOn_const (C := M) (hs := measure_ball_lt_top.ne)).integrable_indicator
      measurableSet_ball
  refine Integrable.mono' hdom hφ (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) σ
  · rw [Set.indicator_of_mem hu, Real.norm_eq_abs]
    exact hM u
  · have hzero : φ u = 0 := Function.notMem_support.mp fun hmem ↦ hu (hsupp hmem)
    rw [Set.indicator_of_notMem hu, hzero, norm_zero]

private lemma abs_setIntegral_ball_diff_le_of_annulus {d : ℕ} [NeZero d]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {y x' : EuclideanSpace ℝ (Fin d)} {σ M R₁ R₂ : ℝ}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hg_int : Integrable g volume) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hσ : 0 < σ) (hsupp : Function.support g ⊆ Metric.ball y σ) (hM : ∀ z, |g z| ≤ M)
    (hR : R₁ ≤ R₂)
    (hann : symmDiff B₁ B₂ ⊆ {z | R₁ ≤ dist z x' ∧ dist z x' < R₂}) :
    |(∫ z in B₁, g z) - (∫ z in B₂, g z)| ≤ M * (shellCapConst d σ * (R₂ - R₁)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | z ∈ Metric.ball y σ ∧ R₁ ≤ dist z x' ∧ dist z x' < R₂}
  have hA_meas : MeasurableSet A := measurableSet_ball_inter_annulus y x' σ R₁ R₂
  have hA_lt : volume A < ⊤ :=
    (measure_mono (fun _ hz ↦ hz.1 : A ⊆ Metric.ball y σ)).trans_lt measure_ball_lt_top
  have hA_int : Integrable (A.indicator fun _ ↦ M) volume :=
    (integrableOn_const (C := M) (hs := hA_lt.ne)).integrable_indicator hA_meas
  have hpt : ∀ z, |B₁.indicator g z - B₂.indicator g z| ≤ A.indicator (fun _ ↦ M) z := by
    intro z
    by_cases hz_ball : z ∈ Metric.ball y σ
    · by_cases h1 : z ∈ B₁ <;> by_cases h2 : z ∈ B₂
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, sub_self, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hM0) z
      · have hzA : z ∈ A := ⟨hz_ball, hann (Or.inl ⟨h1, h2⟩)⟩
        simpa [h1, h2, hzA] using hM z
      · have hzA : z ∈ A := ⟨hz_ball, hann (Or.inr ⟨h2, h1⟩)⟩
        simpa [h1, h2, hzA] using hM z
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hM0) z
    · have hzero : g z = 0 := Function.notMem_support.mp fun hmem ↦ hz_ball (hsupp hmem)
      have hzA : z ∉ A := fun hz ↦ hz_ball hz.1
      have hi1 : B₁.indicator g z = 0 := Set.indicator_apply_eq_zero.mpr fun _ ↦ hzero
      have hi2 : B₂.indicator g z = 0 := Set.indicator_apply_eq_zero.mpr fun _ ↦ hzero
      rw [hi1, hi2, Set.indicator_of_notMem hzA, sub_zero, abs_zero]
  rw [← integral_indicator hB₁, ← integral_indicator hB₂,
    ← integral_sub (hg_int.indicator hB₁) (hg_int.indicator hB₂)]
  calc |∫ z, (B₁.indicator g z - B₂.indicator g z)|
      ≤ ∫ z, |B₁.indicator g z - B₂.indicator g z| := abs_integral_le_integral_abs
    _ ≤ ∫ z, A.indicator (fun _ ↦ M) z :=
        integral_mono ((hg_int.indicator hB₁).sub (hg_int.indicator hB₂)).abs hA_int hpt
    _ = M * (volume A).toReal := by
        rw [integral_indicator_const _ hA_meas, measureReal_def, smul_eq_mul, mul_comm]
    _ ≤ M * (shellCapConst d σ * (R₂ - R₁)) :=
        mul_le_mul_of_nonneg_left (volume_annulus_inter_ball_le hσ x' y hR) hM0

/-- Moving-center integral Lipschitz estimate: for a bounded measurable function `φ` supported in
`Metric.ball 0 σ` (`0 < σ`) on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), the integral of
`z ↦ φ (z - y)` over any fixed ball `Metric.ball x r` is Lipschitz in `y` with constant
`2 * M * shellCapConst d σ`, uniformly over all `x` and `r`. -/
theorem abs_setIntegral_ball_sub_le_dist_center {d : ℕ} [NeZero d]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {σ M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hσ : 0 < σ)
    (hsupp : Function.support φ ⊆ Metric.ball 0 σ) (hM : ∀ u, |φ u| ≤ M)
    (x y y' : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    |(∫ z in Metric.ball x r, φ (z - y)) - (∫ z in Metric.ball x r, φ (z - y'))| ≤
      2 * M * shellCapConst d σ * dist y y' := by
  have hφ_int : Integrable φ volume := integrable_of_support_subset_ball hφ hsupp hM
  have hshift : ∀ w : EuclideanSpace ℝ (Fin d),
      ∫ z in Metric.ball x r, φ (z - w) = ∫ u in Metric.ball (x - w) r, φ u := by
    intro w
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_sub_right_eq_self (fun u ↦ (Metric.ball (x - w) r).indicator φ u) w]
    congr 1 with z
    have hmem : z - w ∈ Metric.ball (x - w) r ↔ z ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Metric.mem_ball, dist_sub_right]
    by_cases hz : z ∈ Metric.ball x r
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (hmem.not.mpr hz)]
  rw [hshift y, hshift y']
  have hann : symmDiff (Metric.ball (x - y) r) (Metric.ball (x - y') r) ⊆
      {u | r - dist y y' ≤ dist u (x - y') ∧ dist u (x - y') < r + dist y y'} := by
    have hcc' : dist (x - y) (x - y') = dist y y' := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    rintro u (⟨hu₁, hu₂⟩ | ⟨hu₂, hu₁⟩)
    · rw [Metric.mem_ball] at hu₁
      rw [Metric.mem_ball, not_lt] at hu₂
      have htri := dist_triangle u (x - y) (x - y')
      exact ⟨by linarith [dist_nonneg (x := y) (y := y')], by linarith⟩
    · rw [Metric.mem_ball, not_lt] at hu₁
      rw [Metric.mem_ball] at hu₂
      have htri := dist_triangle u (x - y') (x - y)
      rw [dist_comm (x - y') (x - y), hcc'] at htri
      exact ⟨by linarith, by linarith [dist_nonneg (x := y) (y := y')]⟩
  have hbound := abs_setIntegral_ball_diff_le_of_annulus hφ_int measurableSet_ball
    measurableSet_ball hσ hsupp hM (by linarith [dist_nonneg (x := y) (y := y')]) hann
  linarith

/-- Quantile-ball integral Lipschitz estimate: for any measure `ν` on `EuclideanSpace ℝ (Fin d)`
(`[NeZero d]`) with `ENNReal.ofReal η < ν Set.univ`, the integral of `z ↦ φ (z - y)` over
`Metric.ball x (quantileBallRadius ν η x)` is Lipschitz in `x` with constant
`4 * M * shellCapConst d σ`, uniformly over all `y`. -/
theorem abs_setIntegral_ball_quantileBallRadius_sub_le_dist {d : ℕ} [NeZero d]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {σ M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hσ : 0 < σ)
    (hsupp : Function.support φ ⊆ Metric.ball 0 σ) (hM : ∀ u, |φ u| ≤ M)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {η : ℝ} (hη : ENNReal.ofReal η < ν Set.univ)
    (x x' y : EuclideanSpace ℝ (Fin d)) :
    |(∫ z in Metric.ball x (quantileBallRadius ν η x), φ (z - y)) -
        (∫ z in Metric.ball x' (quantileBallRadius ν η x'), φ (z - y))| ≤
      4 * M * shellCapConst d σ * dist x x' := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ (z - y)
  have hg_supp : Function.support g ⊆ Metric.ball y σ := fun z hz ↦ by
    have hmem := hsupp (Function.mem_support.mpr (Function.mem_support.mp hz))
    rwa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at hmem
  have hg_int : Integrable g volume :=
    (measurePreserving_sub_right volume y).integrable_comp_of_integrable
      (integrable_of_support_subset_ball hφ hsupp hM)
  have hbound := abs_setIntegral_ball_diff_le_of_annulus hg_int measurableSet_ball
    measurableSet_ball hσ hg_supp (fun z ↦ hM (z - y))
    (by linarith [dist_nonneg (x := x) (y := x')])
    (symmDiff_ball_quantileBallRadius_subset_annulus hη x x')
  linarith

/-- Joint Lipschitz estimate in both `(x, y)` for `∫ z in B(x, quantileBallRadius ν η x), φ (z - y)`
on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`). -/
theorem abs_setIntegral_ball_quantileBallRadius_sub_le {d : ℕ} [NeZero d]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {σ M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hσ : 0 < σ)
    (hsupp : Function.support φ ⊆ Metric.ball 0 σ) (hM : ∀ u, |φ u| ≤ M)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {η : ℝ} (hη : ENNReal.ofReal η < ν Set.univ)
    (x x' y y' : EuclideanSpace ℝ (Fin d)) :
    |(∫ z in Metric.ball x (quantileBallRadius ν η x), φ (z - y)) -
        (∫ z in Metric.ball x' (quantileBallRadius ν η x'), φ (z - y'))| ≤
      4 * M * shellCapConst d σ * dist x x' + 2 * M * shellCapConst d σ * dist y y' := by
  calc |(∫ z in Metric.ball x (quantileBallRadius ν η x), φ (z - y)) -
          (∫ z in Metric.ball x' (quantileBallRadius ν η x'), φ (z - y'))|
      ≤ |(∫ z in Metric.ball x (quantileBallRadius ν η x), φ (z - y)) -
            (∫ z in Metric.ball x' (quantileBallRadius ν η x'), φ (z - y))| +
          |(∫ z in Metric.ball x' (quantileBallRadius ν η x'), φ (z - y)) -
            (∫ z in Metric.ball x' (quantileBallRadius ν η x'), φ (z - y'))| :=
        abs_sub_le _ _ _
    _ ≤ 4 * M * shellCapConst d σ * dist x x' + 2 * M * shellCapConst d σ * dist y y' :=
        add_le_add
          (abs_setIntegral_ball_quantileBallRadius_sub_le_dist hφ hσ hsupp hM hη x x' y)
          (abs_setIntegral_ball_sub_le_dist_center hφ hσ hsupp hM x' y y' _)

end ShellCapVolume

/-! ### Part 5: Concrete Evaluation and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma volume_ball_fin_one (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hpi : Real.sqrt Real.pi / (1 / 2 * Real.sqrt Real.pi) = 2 := by
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, Nat.cast_one, pow_one, pow_one,
      show (1 : ℝ) / 2 + 1 = 1 / 2 + 1 from rfl, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, hpi, ← ENNReal.ofReal_mul hr_pos.le, mul_comm]

/-- Positive concrete witness on the `[Nontrivial]` space `EuclideanSpace ℝ (Fin 1)`: restricting
`volume` to `Metric.ball 0 1` yields a finite measure of total mass `2` absolutely continuous with
respect to `volume` whose `1`-quantile ball radius at `0` equals `1 / 2` and attains exact open-ball
mass `1`. -/
theorem quantileBallRadius_restrict_ball_fin_one_witness :
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧ ν ≪ volume ∧ ν Set.univ = 2 ∧
      quantileBallRadius ν 1 0 = 1 / 2 ∧ ν (Metric.ball 0 (quantileBallRadius ν 1 0)) = 1 := by
  dsimp only
  set ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
  have hν_univ : ν Set.univ = 2 := by
    rw [Measure.restrict_apply_univ, volume_ball_fin_one 0 zero_le_one]; norm_num
  have hhalf_mem : ENNReal.ofReal 1 ≤ ν (Metric.ball 0 (1 / 2)) := by
    rw [Measure.restrict_apply measurableSet_ball,
      Set.inter_eq_left.mpr (Metric.ball_subset_ball (by norm_num)),
      volume_ball_fin_one 0 (by norm_num)]; norm_num
  have hR_ge : 1 / 2 ≤ quantileBallRadius ν 1 0 := by
    refine le_quantileBallRadius_of_forall (by rw [hν_univ]; norm_num) fun r hr hmem ↦ ?_
    by_contra hlt; push Not at hlt
    have h1le : ENNReal.ofReal 1 ≤ ENNReal.ofReal (2 * r) :=
      hmem.trans ((Measure.restrict_le_self _).trans (volume_ball_fin_one 0 hr.le).le)
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1le]
  have hR_eq : quantileBallRadius ν 1 0 = 1 / 2 :=
    le_antisymm (quantileBallRadius_le_of_mem (by norm_num) hhalf_mem) hR_ge
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; norm_num⟩
  have hatt := measure_ball_quantileBallRadius_eq_of_absolutelyContinuous
    Measure.restrict_le_self.absolutelyContinuous one_pos (by rw [hν_univ]; norm_num) 0
  exact ⟨nontrivial_euclideanSpace_of_neZero 1, Measure.restrict_le_self.absolutelyContinuous,
    hν_univ, hR_eq, by simpa using hatt⟩

/-- Atom-sharpness witness on `EuclideanSpace ℝ (Fin 1)`: for the Dirac mass `Measure.dirac 0` at
`x = 0` and `η = 1 / 2`, `quantileBallRadius (Measure.dirac 0) (1 / 2) 0 = 0` and the open ball at
`quantileBallRadius` has mass `0 ≠ ENNReal.ofReal (1 / 2)`, showing that `ν {x} = 0` cannot be
dropped in `quantileBallRadius_pos` or `measure_ball_quantileBallRadius_eq`. -/
theorem quantileBallRadius_dirac_zero_fin_one_witness :
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧ ENNReal.ofReal (1 / 2) < ν Set.univ ∧
      quantileBallRadius ν (1 / 2) 0 = 0 ∧
      ν (Metric.ball 0 (quantileBallRadius ν (1 / 2) 0)) = 0 ∧
      ν (Metric.ball 0 (quantileBallRadius ν (1 / 2) 0)) ≠ ENNReal.ofReal (1 / 2) := by
  dsimp only
  set ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  have huniv : ENNReal.ofReal (1 / 2) < ν Set.univ := by
    rw [measure_univ]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hR : quantileBallRadius ν (1 / 2) 0 = 0 := by
    refine le_antisymm ?_ (quantileBallRadius_nonneg ν (1 / 2) 0)
    by_contra hpos; push Not at hpos
    have hle := quantileBallRadius_le_of_mem (ν := ν) (η := 1 / 2) (x := 0)
      (r := quantileBallRadius ν (1 / 2) 0 / 2) (half_pos hpos) <| by
        rw [Measure.dirac_apply' 0 measurableSet_ball,
          Set.indicator_of_mem (Metric.mem_ball_self (half_pos hpos)), Pi.one_apply]
        exact ENNReal.ofReal_le_one.mpr (by norm_num)
    linarith
  exact ⟨nontrivial_euclideanSpace_of_neZero 1, huniv, hR,
    by rw [hR, Metric.ball_zero, measure_empty],
    by rw [hR, Metric.ball_zero, measure_empty]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne⟩

/-- Sphere-mass sharpness witness on `EuclideanSpace ℝ (Fin 1)`: for
`ν = Measure.dirac (EuclideanSpace.single 0 1)` at `x = 0` and `η = 1 / 2`, `ν {0} = 0` and
`quantileBallRadius ν (1 / 2) 0 = 1 > 0`, yet `ν (Metric.sphere 0 1) = 1` causes
`ν (Metric.ball 0 1) = 0 ≠ ENNReal.ofReal (1 / 2)`. -/
theorem quantileBallRadius_dirac_single_fin_one_witness :
    let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac y₀
    ν {0} = 0 ∧ quantileBallRadius ν (1 / 2) 0 = 1 ∧ ν (Metric.sphere 0 1) = 1 ∧
      ν (Metric.ball 0 (quantileBallRadius ν (1 / 2) 0)) = 0 ∧
      ν (Metric.ball 0 (quantileBallRadius ν (1 / 2) 0)) ≠ ENNReal.ofReal (1 / 2) := by
  dsimp only
  set y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac y₀
  have hdist : dist y₀ 0 = 1 := by simp [y₀, dist_zero_right]
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ by simp [h] at hdist
  have hx0 : ν {0} = 0 := by
    rw [Measure.dirac_apply' y₀ (measurableSet_singleton 0),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy₀_ne)]
  have huniv : ENNReal.ofReal (1 / 2) < ν Set.univ := by
    rw [measure_univ]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hge : 1 ≤ quantileBallRadius ν (1 / 2) 0 := by
    refine le_quantileBallRadius_of_forall huniv fun r _ hr_mem ↦ ?_
    by_contra hlt; push Not at hlt
    have hnot : y₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r := by
      rw [Metric.mem_ball, hdist]; exact not_lt.mpr hlt.le
    rw [Measure.dirac_apply' y₀ measurableSet_ball, Set.indicator_of_notMem hnot] at hr_mem
    exact not_lt_of_ge hr_mem (ENNReal.ofReal_pos.mpr (by norm_num))
  have hle : quantileBallRadius ν (1 / 2) 0 ≤ 1 := by
    by_contra hgt; push Not at hgt
    set r' := (1 + quantileBallRadius ν (1 / 2) 0) / 2
    have hr'_mem : y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r' := by
      rw [Metric.mem_ball, hdist]; dsimp only [r']; linarith
    have hr'_le := quantileBallRadius_le_of_mem (ν := ν) (η := 1 / 2) (x := 0)
      (r := r') (by dsimp only [r']; linarith) <| by
        rw [Measure.dirac_apply' y₀ measurableSet_ball, Set.indicator_of_mem hr'_mem, Pi.one_apply]
        exact ENNReal.ofReal_le_one.mpr (by norm_num)
    dsimp only [r'] at hr'_le; linarith
  have hR : quantileBallRadius ν (1 / 2) 0 = 1 := le_antisymm hle hge
  have hsph : ν (Metric.sphere 0 1) = 1 := by
    rw [Measure.dirac_apply' y₀ Metric.isClosed_sphere.measurableSet,
      Set.indicator_of_mem (by rw [Metric.mem_sphere, hdist]), Pi.one_apply]
  have hball0 : ν (Metric.ball 0 1) = 0 := by
    rw [Measure.dirac_apply' y₀ measurableSet_ball,
      Set.indicator_of_notMem (by rw [Metric.mem_ball, hdist]; exact lt_irrefl 1)]
  exact ⟨hx0, hR, hsph, by rw [hR, hball0],
    by rw [hR, hball0]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne⟩

/-- Dimension-guard sharpness witness: on `EuclideanSpace ℝ (Fin 0)`, no constant `C ≥ 0` satisfies
the shell-cap bound `(volume {...}).toReal ≤ C * (R₂ - R₁)` across all `R₁ ≤ R₂`, showing
`[NeZero d]` cannot be omitted in `volume_annulus_inter_ball_le`. -/
theorem volume_annulus_inter_ball_fin_zero_sharpness (C : ℝ) (hC : 0 ≤ C) :
    ∃ R₂ > (0 : ℝ),
      C * (R₂ - 0) <
        (volume {z : EuclideanSpace ℝ (Fin 0) |
          z ∈ Metric.ball 0 1 ∧ (0 : ℝ) ≤ dist z 0 ∧ dist z 0 < R₂}).toReal := by
  refine ⟨1 / (2 * (C + 1)), by positivity, ?_⟩
  have hset : {z : EuclideanSpace ℝ (Fin 0) |
      z ∈ Metric.ball 0 1 ∧ (0 : ℝ) ≤ dist z 0 ∧ dist z 0 < 1 / (2 * (C + 1))} = Set.univ := by
    ext z
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    simp only [mem_ofPred_eq, Metric.mem_ball, dist_self, zero_lt_one, le_refl, true_and, mem_univ,
      iff_true]
    positivity
  have huniv : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))).toReal = 1 := by
    have hmp := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at hmp
    rw [hmp, Measure.volume_pi_eq_dirac ![], measure_univ, ENNReal.toReal_one]
  rw [hset, huniv, sub_zero, mul_one_div, div_lt_iff₀ (by positivity)]
  linarith

end Witnesses

end MeasureTheory
