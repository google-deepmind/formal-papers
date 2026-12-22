module

public import PaperLib.Geometry.Metric.PUniformlyConvex.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Asymptotic Centers, $\Delta$-Convergence, Gauge Monotonicity, and Metric Subregularity

Foundational theory of asymptotic radii and asymptotic centers relative to subsets in pseudometric
and complete $p$-uniformly convex metric spaces, $\Delta$-convergence in the sense of Edelstein and
Lim, gauge functions and gauge contraction rates, gauge-monotone and linearly monotone sequences,
and relative metric regularity and subregularity with gauges.

## Main declarations

- `Metric.asympRadius`, `Metric.asympCenter`, `Metric.DeltaConvergesTo`: asymptotic radius,
  asymptotic center set, and $\Delta$-convergence relative to a subset $D \subseteq X$, with
  boundedness helpers, Lipschitz continuity of $y \mapsto \limsup_k d(y, x_k)$
  (`Metric.lipschitzWith_one_limsup_dist`), and subsequence monotonicity
  (`Metric.asympRadius_subseq_le`).
- `Metric.existsUnique_mem_asympCenter`, `Metric.asympCenter_eq_singleton`,
  `Metric.asympCenter_subsingleton`, `Metric.DeltaConvergesTo.unique`: uniqueness and existence of
  asymptotic centers on nonempty closed geodesically convex subsets of complete $p$-uniformly
  convex metric spaces, and uniqueness of $\Delta$-limits.
- `Metric.asympCenter_eq_singleton_of_tendsto`, `Metric.deltaConvergesTo_of_tendsto`,
  `Metric.tendsto_of_subseq_tendsto_of_tendsto_dist`,
  `Metric.tendsto_of_subseq_tendsto_of_antitone_dist`: compatibility with strong convergence and
  upgrade from convergent subsequences with convergent or nonincreasing distances.
- `Metric.IsGauge`, `Metric.IsGaugeRate`, `Metric.gaugeTailSum`, `Metric.IsGaugeMonotone`,
  `Metric.IsLinearlyMonotone`, `Metric.GaugeConvergesTo`: scalar gauges, contraction rates, tail
  series rates, gauge/linear monotonicity, and gauge-monotone convergence
  (`Metric.GaugeConvergesTo.tendsto`).
- `Metric.IsMetricallyRegularOn`, `Metric.IsMetricallySubregularAt`,
  `Metric.isMetricallySubregularAt_iff_infDist`: relative metric regularity and metric
  subregularity guarded via `Metric.infEDist`.
- Concrete positive and negative witnesses on $\mathbb{R}$ (`Metric.deltaConvergesTo_const`,
  `Metric.deltaConvergesTo_inv_succ_real`, `Metric.asympCenter_neg_one_pow_real`,
  `Metric.not_deltaConvergesTo_neg_one_pow_real`, `Metric.gaugeConvergesTo_half_pow_real`,
  `Metric.not_isGaugeRate_zero`, `Metric.isMetricallyRegularOn_id_linear`,
  `Metric.not_isMetricallySubregularAt_sq_neg_one`).

## References

* Arian Bërdëllima, Florian Lauster, D. Russell Luke, *$\alpha$-Firmly Nonexpansive Operators on
  Metric Spaces*, arXiv:2104.11302 (2021) (source licensed under CC BY 4.0).
-/

open Filter Set
open scoped Topology ENNReal

namespace Metric

@[expose] public section

/-! ### Private analytic helpers -/

private lemma isCoboundedUnder_dist {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (y : X) :
    atTop.IsCoboundedUnder (· ≤ ·) (fun k ↦ dist y (x k)) := by
  refine ⟨0, fun a ha ↦ ?_⟩
  rw [eventually_map] at ha
  obtain ⟨k, hk⟩ := ha.exists
  exact dist_nonneg.trans hk

private lemma isCoboundedUnder_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    atTop.IsCoboundedUnder (· ≤ ·) f := by
  refine ⟨0, fun a ha ↦ ?_⟩
  rw [eventually_map] at ha
  obtain ⟨k, hk⟩ := ha.exists
  exact (hf k).trans hk

private lemma limsup_dist_rpow_eq {p : ℝ} {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range x)) (hp : 0 ≤ p) (y : X) :
    limsup (fun k ↦ dist y (x k) ^ p) atTop = (limsup (fun k ↦ dist y (x k)) atTop) ^ p := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall y
  have hbu : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ dist y (x k)) :=
    ⟨R, eventually_map.2 (Eventually.of_forall fun k ↦ mem_closedBall'.1 (hR (mem_range_self k)))⟩
  have hcu : atTop.IsCoboundedUnder (· ≤ ·) (fun k ↦ dist y (x k)) :=
    isCoboundedUnder_dist x y
  let g : ℝ → ℝ := fun t ↦ (max t 0) ^ p
  have hg_mono : Monotone g := fun a b hab ↦
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max hab le_rfl) hp
  have hg_cont : Continuous g :=
    (Real.continuous_rpow_const hp).comp (continuous_id.max continuous_const)
  have hmap := hg_mono.map_limsup_of_continuousAt (fun k ↦ dist y (x k)) hg_cont.continuousAt
    hbu hcu
  have hnonneg : 0 ≤ limsup (fun k ↦ dist y (x k)) atTop := by
    rw [Filter.limsup_eq]
    refine Real.sInf_nonneg fun a ha ↦ ?_
    obtain ⟨k, hk⟩ := ha.exists
    exact dist_nonneg.trans hk
  have hcomp : g ∘ (fun k ↦ dist y (x k)) = fun k ↦ dist y (x k) ^ p := by
    ext k
    simp only [Function.comp_apply, g, max_eq_left (dist_nonneg (x := y) (y := x k))]
  rw [hcomp] at hmap
  simpa only [g, max_eq_left hnonneg] using hmap.symm

private lemma limsup_dist_midpoint_rpow_le {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x))
    (y₁ y₂ : X) :
    (limsup (fun k ↦ dist (pUniformGeodesic y₁ y₂ (1 / 2)) (x k)) atTop) ^ p ≤
      (1 / 2 : ℝ) * (limsup (fun k ↦ dist y₁ (x k)) atTop) ^ p +
        (1 / 2 : ℝ) * (limsup (fun k ↦ dist y₂ (x k)) atTop) ^ p -
        (c / 8) * dist y₁ y₂ ^ p := by
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  set m := pUniformGeodesic y₁ y₂ (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpw (k : ℕ) :
      dist m (x k) ^ p ≤
        (1 / 2 : ℝ) * dist y₁ (x k) ^ p + (1 / 2 : ℝ) * dist y₂ (x k) ^ p -
          (c / 8) * dist y₁ y₂ ^ p := by
    have h := dist_pUniformGeodesic_rpow_le (p := p) (c := c) y₁ y₂ (x k) hhalf
    rw [dist_comm (x k) m, dist_comm (x k) y₁, dist_comm (x k) y₂] at h
    linarith
  have hbdd_rpow (z : X) : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ dist z (x k) ^ p) := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall z
    refine ⟨(max R 0) ^ p, eventually_map.2 (Eventually.of_forall fun k ↦ ?_)⟩
    have hk : dist z (x k) ≤ max R 0 :=
      (mem_closedBall'.1 (hR (mem_range_self k))).trans (le_max_left _ _)
    exact Real.rpow_le_rpow dist_nonneg hk hp0
  have hcobdd_rpow (z : X) : atTop.IsCoboundedUnder (· ≤ ·) (fun k ↦ dist z (x k) ^ p) :=
    isCoboundedUnder_nonneg fun k ↦ Real.rpow_nonneg dist_nonneg p
  let u₁ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * dist y₁ (x k) ^ p
  let u₂ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * dist y₂ (x k) ^ p
  let d : ℝ := (c / 8) * dist y₁ y₂ ^ p
  have hbu₁ : atTop.IsBoundedUnder (· ≤ ·) u₁ := by
    obtain ⟨B₁, hB₁⟩ := hbdd_rpow y₁
    rw [eventually_map] at hB₁
    exact ⟨(1 / 2 : ℝ) * B₁, eventually_map.2 (hB₁.mono fun k hk ↦ by simp only [u₁]; linarith)⟩
  have hbu₂ : atTop.IsBoundedUnder (· ≤ ·) u₂ := by
    obtain ⟨B₂, hB₂⟩ := hbdd_rpow y₂
    rw [eventually_map] at hB₂
    exact ⟨(1 / 2 : ℝ) * B₂, eventually_map.2 (hB₂.mono fun k hk ↦ by simp only [u₂]; linarith)⟩
  have hbu₁_ge : atTop.IsBoundedUnder (· ≥ ·) u₁ :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun k ↦
      mul_nonneg (by norm_num) (Real.rpow_nonneg dist_nonneg p))⟩
  have hcu₂ : atTop.IsCoboundedUnder (· ≤ ·) u₂ :=
    isCoboundedUnder_nonneg fun k ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg dist_nonneg p)
  have hbu_sum : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ u₁ k + u₂ k) := by
    obtain ⟨B₁, hB₁⟩ := hbu₁
    obtain ⟨B₂, hB₂⟩ := hbu₂
    rw [eventually_map] at hB₁ hB₂
    exact ⟨B₁ + B₂, eventually_map.2 ((hB₁.and hB₂).mono fun k ⟨hk₁, hk₂⟩ ↦ add_le_add hk₁ hk₂)⟩
  have hcu_sum : atTop.IsCoboundedUnder (· ≤ ·) (fun k ↦ u₁ k + u₂ k) :=
    isCoboundedUnder_nonneg fun k ↦ add_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg dist_nonneg p))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg dist_nonneg p))
  have hbu_rhs : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ u₁ k + u₂ k + (-d)) := by
    obtain ⟨B, hB⟩ := hbu_sum
    rw [eventually_map] at hB
    exact ⟨B + (-d), eventually_map.2 (hB.mono fun k hk ↦ by linarith)⟩
  have hm_le :
      limsup (fun k ↦ dist m (x k) ^ p) atTop ≤
        limsup (fun k ↦ u₁ k + u₂ k + (-d)) atTop := by
    refine limsup_le_limsup (Eventually.of_forall fun k ↦ ?_) (hcobdd_rpow m) hbu_rhs
    simpa only [sub_eq_add_neg] using hpw k
  have hrhs_shift :
      limsup (fun k ↦ u₁ k + u₂ k + (-d)) atTop =
        limsup (fun k ↦ u₁ k + u₂ k) atTop + (-d) :=
    limsup_add_const atTop (fun k ↦ u₁ k + u₂ k) (-d) hbu_sum hcu_sum
  have hrhs_add :
      limsup (fun k ↦ u₁ k + u₂ k) atTop ≤ limsup u₁ atTop + limsup u₂ atTop :=
    limsup_add_le hbu₁_ge hbu₁ hcu₂ hbu₂
  have hhalf_mono : Monotone (fun t : ℝ ↦ (1 / 2 : ℝ) * t) := fun a b hab ↦ by linarith
  have hhalf_cont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t) := continuous_const.mul continuous_id
  have hu₁_eq : limsup u₁ atTop = (1 / 2 : ℝ) * limsup (fun k ↦ dist y₁ (x k) ^ p) atTop :=
    (hhalf_mono.map_limsup_of_continuousAt (fun k ↦ dist y₁ (x k) ^ p) hhalf_cont.continuousAt
      (hbdd_rpow y₁) (hcobdd_rpow y₁)).symm
  have hu₂_eq : limsup u₂ atTop = (1 / 2 : ℝ) * limsup (fun k ↦ dist y₂ (x k) ^ p) atTop :=
    (hhalf_mono.map_limsup_of_continuousAt (fun k ↦ dist y₂ (x k) ^ p) hhalf_cont.continuousAt
      (hbdd_rpow y₂) (hcobdd_rpow y₂)).symm
  rw [← limsup_dist_rpow_eq hbdd hp0 m, ← limsup_dist_rpow_eq hbdd hp0 y₁,
    ← limsup_dist_rpow_eq hbdd hp0 y₂]
  dsimp only [d] at hrhs_shift
  linarith

/-! ### Asymptotic Radius, Asymptotic Center, and $\Delta$-Convergence -/

section AsymptoticCenterDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- The asymptotic radius of a sequence $(x_k)_{k \in \mathbb{N}}$ relative to $D \subseteq X$,
defined by $r_D((x_k)) = \inf_{y \in D} \limsup_{k \to \infty} d(y, x_k)$. -/
noncomputable def asympRadius (D : Set X) (x : ℕ → X) : ℝ :=
  sInf ((fun y : X ↦ limsup (fun k ↦ dist y (x k)) atTop) '' D)

/-- Definitional equality for `Metric.asympRadius`. -/
theorem asympRadius_def (D : Set X) (x : ℕ → X) :
    asympRadius D x = sInf ((fun y : X ↦ limsup (fun k ↦ dist y (x k)) atTop) '' D) :=
  (rfl)

/-- The asymptotic radius relative to the empty set defaults to $0$. -/
@[simp, grind =]
theorem asympRadius_empty (x : ℕ → X) : asympRadius (∅ : Set X) x = 0 := by
  simp [asympRadius_def]

/-- The asymptotic center set of a sequence $(x_k)_{k \in \mathbb{N}}$ relative to $D \subseteq X$:
$A_D((x_k)) = \{ y \in D \mid \limsup_{k \to \infty} d(y, x_k) = r_D((x_k)) \}$. -/
noncomputable def asympCenter (D : Set X) (x : ℕ → X) : Set X :=
  {y ∈ D | limsup (fun k ↦ dist y (x k)) atTop = asympRadius D x}

/-- Definitional equality for `Metric.asympCenter`. -/
theorem asympCenter_def (D : Set X) (x : ℕ → X) :
    asympCenter D x = {y ∈ D | limsup (fun k ↦ dist y (x k)) atTop = asympRadius D x} :=
  (rfl)

/-- Membership characterization for `Metric.asympCenter`. -/
@[simp, grind =]
theorem mem_asympCenter_iff {D : Set X} {x : ℕ → X} {y : X} :
    y ∈ asympCenter D x ↔ y ∈ D ∧ limsup (fun k ↦ dist y (x k)) atTop = asympRadius D x :=
  Iff.rfl

/-- The asymptotic center set relative to the empty set is empty. -/
@[simp, grind =]
theorem asympCenter_empty (x : ℕ → X) : asympCenter (∅ : Set X) x = ∅ := by
  simp [asympCenter_def]

/-- A sequence $(x_k)_{k \in \mathbb{N}}$ $\Delta$-converges to $\overline{x} \in D$ relative to
$D \subseteq X$ if $A_D((x_{\varphi(j)})) = \{ \overline{x} \}$ for every strictly increasing
subsequence $\varphi : \mathbb{N} \to \mathbb{N}$. -/
def DeltaConvergesTo (D : Set X) (x : ℕ → X) (xbar : X) : Prop :=
  xbar ∈ D ∧ ∀ φ : ℕ → ℕ, StrictMono φ → asympCenter D (x ∘ φ) = {xbar}

/-- Definitional equality for `Metric.DeltaConvergesTo`. -/
theorem deltaConvergesTo_def (D : Set X) (x : ℕ → X) (xbar : X) :
    DeltaConvergesTo D x xbar =
      (xbar ∈ D ∧ ∀ φ : ℕ → ℕ, StrictMono φ → asympCenter D (x ∘ φ) = {xbar}) :=
  (rfl)

/-- Logical characterization of `Metric.DeltaConvergesTo`. -/
@[simp, grind =]
theorem deltaConvergesTo_iff {D : Set X} {x : ℕ → X} {xbar : X} :
    DeltaConvergesTo D x xbar ↔
      xbar ∈ D ∧ ∀ φ : ℕ → ℕ, StrictMono φ → asympCenter D (x ∘ φ) = {xbar} :=
  Iff.rfl

/-- For a bounded sequence $(x_k)$ and any $y \in X$, $k \mapsto d(y, x_k)$ is eventually bounded
above along `Filter.atTop`. -/
theorem isBoundedUnder_dist_of_isBounded {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x))
    (y : X) : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ dist y (x k)) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall y
  exact ⟨R, eventually_map.2
    (Eventually.of_forall fun k ↦ mem_closedBall'.1 (hR (mem_range_self k)))⟩

/-- The upper limit $\limsup_{k \to \infty} d(y, x_k)$ is nonnegative. -/
theorem limsup_dist_nonneg (x : ℕ → X) (y : X) :
    0 ≤ limsup (fun k ↦ dist y (x k)) atTop := by
  rw [Filter.limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  obtain ⟨k, hk⟩ := ha.exists
  exact dist_nonneg.trans hk

/-- The asymptotic radius of any sequence relative to any set $D \subseteq X$ is nonnegative. -/
theorem asympRadius_nonneg (D : Set X) (x : ℕ → X) : 0 ≤ asympRadius D x := by
  rw [asympRadius_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨y, _, rfl⟩
  exact limsup_dist_nonneg x y

/-- For every $y \in D$, `Metric.asympRadius D x ≤ limsup (fun k ↦ dist y (x k)) atTop`. -/
theorem asympRadius_le_limsup {D : Set X} {x : ℕ → X} {y : X} (hy : y ∈ D) :
    asympRadius D x ≤ limsup (fun k ↦ dist y (x k)) atTop := by
  rw [asympRadius_def]
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hy)
  rintro _ ⟨z, _, rfl⟩
  exact limsup_dist_nonneg x z

/-- Every point $y \in A_D((x_k))$ attains the asymptotic radius $r_D((x_k))$. -/
theorem limsup_eq_asympRadius_of_mem_asympCenter {D : Set X} {x : ℕ → X} {y : X}
    (hy : y ∈ asympCenter D x) :
    limsup (fun k ↦ dist y (x k)) atTop = asympRadius D x :=
  hy.2

/-- Passing to a strictly increasing subsequence does not increase
$\limsup_{k \to \infty} d(y, x_k)$ when $(x_k)$ is bounded. -/
theorem limsup_dist_subseq_le {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (y : X) :
    limsup (fun j ↦ dist y (x (φ j))) atTop ≤ limsup (fun k ↦ dist y (x k)) atTop := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  refine csInf_le_csInf ⟨0, fun a ha ↦ ?_⟩ ?_ fun a ha ↦ ?_
  · obtain ⟨j, hj⟩ := ha.exists
    exact dist_nonneg.trans hj
  · obtain ⟨R, hR⟩ := isBoundedUnder_dist_of_isBounded hbdd y
    exact ⟨R, hR⟩
  · exact hφ.tendsto_atTop.eventually ha

/-- Passing to a strictly increasing subsequence does not increase the asymptotic radius relative to
a nonempty subset $D \subseteq X$ when $(x_k)$ is bounded. -/
theorem asympRadius_subseq_le {D : Set X} (hD_ne : D.Nonempty) {x : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range x)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    asympRadius D (x ∘ φ) ≤ asympRadius D x := by
  rw [asympRadius_def, asympRadius_def]
  refine le_csInf (hD_ne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine (csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hy)).trans (limsup_dist_subseq_le hbdd hφ y)
  rintro _ ⟨z, _, rfl⟩
  exact limsup_dist_nonneg (x ∘ φ) z

/-- For a bounded sequence $(x_k)$, the functional $y \mapsto \limsup_{k \to \infty} d(y, x_k)$ is
$1$-Lipschitz. -/
theorem lipschitzWith_one_limsup_dist {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) :
    LipschitzWith 1 (fun y : X ↦ limsup (fun k ↦ dist y (x k)) atTop) := by
  refine LipschitzWith.of_le_add fun y z ↦ ?_
  have hbz := isBoundedUnder_dist_of_isBounded hbdd z
  have hcz := isCoboundedUnder_dist x z
  have hbrhs : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ dist y z + dist z (x k)) := by
    obtain ⟨R, hR⟩ := hbz
    rw [eventually_map] at hR
    exact ⟨dist y z + R, eventually_map.2 (hR.mono fun k hk ↦ by linarith)⟩
  calc limsup (fun k ↦ dist y (x k)) atTop
      ≤ limsup (fun k ↦ dist y z + dist z (x k)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun k ↦ dist_triangle y z (x k))
          (isCoboundedUnder_dist x y) hbrhs
    _ = dist y z + limsup (fun k ↦ dist z (x k)) atTop :=
        limsup_const_add atTop (fun k ↦ dist z (x k)) (dist y z) hbz hcz
    _ = limsup (fun k ↦ dist z (x k)) atTop + dist y z := add_comm _ _

/-- A $\Delta$-limit belongs to the reference set $D$. -/
theorem DeltaConvergesTo.mem {D : Set X} {x : ℕ → X} {xbar : X}
    (h : DeltaConvergesTo D x xbar) : xbar ∈ D :=
  h.1

/-- If $(x_k)$ $\Delta$-converges to $\overline{x}$ relative to $D$, then
$A_D((x_k)) = \{\overline{x}\}$. -/
theorem DeltaConvergesTo.asympCenter_eq {D : Set X} {x : ℕ → X} {xbar : X}
    (h : DeltaConvergesTo D x xbar) : asympCenter D x = {xbar} :=
  h.2 id strictMono_id

/-- If $(x_k)$ $\Delta$-converges to $\overline{x}$ relative to $D$, then
$\overline{x} \in A_D((x_k))$. -/
theorem DeltaConvergesTo.mem_asympCenter {D : Set X} {x : ℕ → X} {xbar : X}
    (h : DeltaConvergesTo D x xbar) : xbar ∈ asympCenter D x := by
  rw [h.asympCenter_eq]
  exact mem_singleton xbar

/-- $\Delta$-convergence is preserved under passing to any strictly increasing subsequence. -/
theorem DeltaConvergesTo.subseq {D : Set X} {x : ℕ → X} {xbar : X}
    (h : DeltaConvergesTo D x xbar) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    DeltaConvergesTo D (x ∘ φ) xbar :=
  ⟨h.1, fun ψ hψ ↦ h.2 (φ ∘ ψ) (hφ.comp hψ)⟩

/-- $\Delta$-limits relative to any subset $D \subseteq X$ are unique. -/
theorem DeltaConvergesTo.unique {D : Set X} {x : ℕ → X} {x₁ x₂ : X}
    (h₁ : DeltaConvergesTo D x x₁) (h₂ : DeltaConvergesTo D x x₂) : x₁ = x₂ := by
  have hsing : ({x₁} : Set X) = {x₂} := h₁.asympCenter_eq.symm.trans h₂.asympCenter_eq
  exact singleton_eq_singleton_iff.1 hsing

end AsymptoticCenterDefs

/-! ### Existence and Uniqueness of Asymptotic Centers in $p$-Uniformly Convex Spaces -/

section AsymptoticCenterUnique

/-- On a geodesically convex subset $D$ of a $p$-uniformly convex metric space, the asymptotic
center set of any bounded sequence has at most one element. -/
theorem asympCenter_subsingleton {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] {D : Set X} (hD_conv : IsGeodesicallyConvex D)
    {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) :
    (asympCenter D x).Subsingleton := by
  intro y₁ hy₁ y₂ hy₂
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have hc0 : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set m := pUniformGeodesic y₁ y₂ (1 / 2)
  have hm_mem : m ∈ D :=
    isGeodesicallyConvex_iff.1 hD_conv (isGeodesicSegment_pUniformGeodesic y₁ y₂) hy₁.1 hy₂.1
      (1 / 2) hhalf
  have hrm : asympRadius D x ≤ limsup (fun k ↦ dist m (x k)) atTop :=
    asympRadius_le_limsup hm_mem
  have hrm_pow :
      asympRadius D x ^ p ≤ (limsup (fun k ↦ dist m (x k)) atTop) ^ p :=
    Real.rpow_le_rpow (asympRadius_nonneg D x) hrm hp0.le
  have hmid := limsup_dist_midpoint_rpow_le (p := p) (c := c) hbdd y₁ y₂
  rw [hy₁.2, hy₂.2] at hmid
  have hpow0 : (c / 8) * dist y₁ y₂ ^ p ≤ 0 := by linarith
  have hd_pow_le : dist y₁ y₂ ^ p ≤ 0 :=
    nonpos_of_mul_nonpos_right hpow0 (by positivity)
  have hd_pow0 : dist y₁ y₂ ^ p = 0 :=
    le_antisymm hd_pow_le (Real.rpow_nonneg dist_nonneg p)
  exact dist_eq_zero.1 ((Real.rpow_eq_zero dist_nonneg hp0.ne').1 hd_pow0)

/-- If $y$ belongs to the asymptotic center set of a bounded sequence on a geodesically convex
subset of a $p$-uniformly convex metric space, then $A_D((x_k)) = \{y\}$. -/
theorem asympCenter_eq_singleton_of_mem {p c : ℝ} {X : Type*} [MetricSpace X]
    [IsPUniformlyConvexSpace p c X] {D : Set X} (hD_conv : IsGeodesicallyConvex D)
    {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) {y : X}
    (hy : y ∈ asympCenter D x) : asympCenter D x = {y} :=
  (asympCenter_subsingleton (p := p) (c := c) hD_conv hbdd).eq_singleton_of_mem hy

/-- Existence and uniqueness of the asymptotic center of a bounded sequence relative to any
nonempty closed geodesically convex subset of a complete $p$-uniformly convex metric space. -/
theorem existsUnique_mem_asympCenter {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {D : Set X} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : IsGeodesicallyConvex D) {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) :
    ∃! y : X, y ∈ asympCenter D x := by
  have hp0 : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have hc0 : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  let φ : X → ℝ := fun y ↦ limsup (fun k ↦ dist y (x k)) atTop
  set r := asympRadius D x
  have hr_nonneg : 0 ≤ r := asympRadius_nonneg D x
  have hS_bdd : BddBelow (φ '' D) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact limsup_dist_nonneg x y⟩
  have hchoose (n : ℕ) : ∃ y ∈ D, φ y < r + 1 / (n + 1 : ℝ) := by
    have hlt : r < r + 1 / (n + 1 : ℝ) := lt_add_of_pos_right r (by positivity)
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := (csInf_lt_iff hS_bdd (hD_ne.image φ)).1 hlt
    exact ⟨y, hy, hy_lt⟩
  choose y hyD hy_lt using hchoose
  have hy_ge (n : ℕ) : r ≤ φ (y n) := asympRadius_le_limsup (hyD n)
  have hφ_lim : Tendsto (fun n ↦ φ (y n)) atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hy_ge
      fun n ↦ (hy_lt n).le
    simpa only [add_zero] using
      (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_pow_lim : Tendsto (fun n ↦ φ (y n) ^ p) atTop (𝓝 (r ^ p)) :=
    ((Real.continuous_rpow_const hp0.le).continuousAt.tendsto).comp hφ_lim
  have hy_cauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set η : ℝ := (c / 8) * ε ^ p with hη_def
    have hη : 0 < η := mul_pos (div_pos hc0 (by norm_num)) (Real.rpow_pos_of_pos hε p)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ_pow_lim η hη
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hj_bound : φ (y j) ^ p - r ^ p < η := by
      have hdist := hN j hj
      rw [Real.dist_eq] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hk_bound : φ (y k) ^ p - r ^ p < η := by
      have hdist := hN k hk
      rw [Real.dist_eq] at hdist
      exact (le_abs_self _).trans_lt hdist
    set m := pUniformGeodesic (y j) (y k) (1 / 2)
    have hm_mem : m ∈ D :=
      isGeodesicallyConvex_iff.1 hD_conv (isGeodesicSegment_pUniformGeodesic (y j) (y k))
        (hyD j) (hyD k) (1 / 2) ⟨by norm_num, by norm_num⟩
    have hrm_pow : r ^ p ≤ φ m ^ p :=
      Real.rpow_le_rpow hr_nonneg (asympRadius_le_limsup hm_mem) hp0.le
    have hmid := limsup_dist_midpoint_rpow_le (p := p) (c := c) hbdd (y j) (y k)
    have hc8_lt : (c / 8) * dist (y j) (y k) ^ p < η := by
      change φ m ^ p ≤ (1 / 2 : ℝ) * φ (y j) ^ p + (1 / 2 : ℝ) * φ (y k) ^ p -
        (c / 8) * dist (y j) (y k) ^ p at hmid
      linarith
    have hrpow_lt : dist (y j) (y k) ^ p < ε ^ p := by
      have hc8 : 0 < c / 8 := by positivity
      rw [hη_def] at hc8_lt
      exact (mul_lt_mul_iff_right₀ hc8).1 hc8_lt
    exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le hp0).1 hrpow_lt
  obtain ⟨xbar, hxbarD, hy_lim⟩ :=
    cauchySeq_tendsto_of_isComplete hD_closed.isComplete hyD hy_cauchy
  have hφ_xbar_lim : Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (φ xbar)) :=
    ((lipschitzWith_one_limsup_dist hbdd).continuous.tendsto xbar).comp hy_lim
  have hxbar_rad : φ xbar = r := tendsto_nhds_unique hφ_xbar_lim hφ_lim
  have hxbar_mem : xbar ∈ asympCenter D x := ⟨hxbarD, hxbar_rad⟩
  exact ⟨xbar, hxbar_mem, fun z hz ↦
    asympCenter_subsingleton (p := p) (c := c) hD_conv hbdd hz hxbar_mem⟩

/-- Under the hypotheses of `Metric.existsUnique_mem_asympCenter`, the asymptotic center set
$A_D((x_k))$ is a singleton. -/
theorem asympCenter_eq_singleton {p c : ℝ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] {D : Set X} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : IsGeodesicallyConvex D) {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) :
    ∃ y : X, asympCenter D x = {y} := by
  obtain ⟨y, hy, hy_uniq⟩ :=
    existsUnique_mem_asympCenter (p := p) (c := c) hD_ne hD_closed hD_conv hbdd
  refine ⟨y, Set.eq_singleton_iff_unique_mem.2 ⟨hy, hy_uniq⟩⟩

/-- If $(x_k)$ converges strongly to $z \in D$ in a metric space, then $A_D((x_k)) = \{z\}$. -/
theorem asympCenter_eq_singleton_of_tendsto {X : Type*} [MetricSpace X] {D : Set X}
    {x : ℕ → X} {z : X} (hz : z ∈ D) (hx : Tendsto x atTop (𝓝 z)) :
    asympCenter D x = {z} := by
  have hlim (w : X) : limsup (fun k ↦ dist w (x k)) atTop = dist w z :=
    (tendsto_const_nhds.dist hx).limsup_eq
  have hrad0 : asympRadius D x = 0 := by
    refine le_antisymm ?_ (asympRadius_nonneg D x)
    calc asympRadius D x ≤ limsup (fun k ↦ dist z (x k)) atTop := asympRadius_le_limsup hz
      _ = dist z z := hlim z
      _ = 0 := dist_self z
  ext w
  simp only [mem_asympCenter_iff, hlim, hrad0, dist_eq_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, hwz⟩ ↦ hwz, fun hwz ↦ ⟨hwz ▸ hz, hwz⟩⟩

/-- If $(x_k)$ converges strongly to $z \in D$ in a metric space, then $(x_k)$ $\Delta$-converges
to $z$ relative to $D$. -/
theorem deltaConvergesTo_of_tendsto {X : Type*} [MetricSpace X] {D : Set X}
    {x : ℕ → X} {z : X} (hz : z ∈ D) (hx : Tendsto x atTop (𝓝 z)) :
    DeltaConvergesTo D x z :=
  ⟨hz, fun _ hφ ↦ asympCenter_eq_singleton_of_tendsto hz (hx.comp hφ.tendsto_atTop)⟩

/-- If a sequence $(x_k)$ has a strongly convergent subsequence $x_{\varphi(j)} \to z$ and the
distances $d(x_k, z)$ converge, then $x_k \to z$ strongly. -/
theorem tendsto_of_subseq_tendsto_of_tendsto_dist {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {z : X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hsub : Tendsto (x ∘ φ) atTop (𝓝 z))
    (hdist : ∃ l : ℝ, Tendsto (fun k ↦ dist (x k) z) atTop (𝓝 l)) :
    Tendsto x atTop (𝓝 z) := by
  obtain ⟨l, hl⟩ := hdist
  have hsub_dist : Tendsto (fun j ↦ dist (x (φ j)) z) atTop (𝓝 0) := by
    simpa only [dist_self, Function.comp_apply] using hsub.dist (tendsto_const_nhds (x := z))
  have hl_eq : l = 0 :=
    tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hsub_dist
  rw [hl_eq] at hl
  exact tendsto_iff_dist_tendsto_zero.2 hl

/-- If a sequence $(x_k)$ has a strongly convergent subsequence $x_{\varphi(j)} \to z$ and the
distances $k \mapsto d(x_k, z)$ are monotone nonincreasing, then $x_k \to z$ strongly. -/
theorem tendsto_of_subseq_tendsto_of_antitone_dist {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {z : X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hsub : Tendsto (x ∘ φ) atTop (𝓝 z))
    (hanti : Antitone (fun k ↦ dist (x k) z)) :
    Tendsto x atTop (𝓝 z) := by
  refine tendsto_of_subseq_tendsto_of_tendsto_dist hφ hsub ?_
  exact ⟨⨅ k, dist (x k) z, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact dist_nonneg⟩⟩

end AsymptoticCenterUnique

/-! ### Positive and Negative Witnesses for $\Delta$-Convergence -/

section DeltaWitnesses

/-- A constant sequence at $z \in D$ $\Delta$-converges to $z$ relative to $D$. -/
theorem deltaConvergesTo_const {X : Type*} [MetricSpace X] {D : Set X} {z : X} (hz : z ∈ D) :
    DeltaConvergesTo D (fun _ : ℕ ↦ z) z :=
  deltaConvergesTo_of_tendsto hz tendsto_const_nhds

/-- The sequence $x_k = (k + 1)^{-1} \in [0, 1]$ $\Delta$-converges to $0$ relative to $[0, 1]$. -/
theorem deltaConvergesTo_inv_succ_real :
    DeltaConvergesTo (Icc (0 : ℝ) 1) (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) 0 :=
  deltaConvergesTo_of_tendsto (left_mem_Icc.2 zero_le_one)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- The asymptotic center of the alternating sequence $x_k = (-1)^k$ in $\mathbb{R}$ is $\{0\}$. -/
theorem asympCenter_neg_one_pow_real :
    asympCenter univ (fun k : ℕ ↦ (-1 : ℝ) ^ k) = {0} := by
  let x : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k
  have hlimsup (y : ℝ) : limsup (fun k ↦ dist y (x k)) atTop = max |y - 1| |y + 1| := by
    have hpt (k : ℕ) : dist y (x k) ≤ max |y - 1| |y + 1| := by
      rw [Real.dist_eq]
      rcases neg_one_pow_eq_or ℝ k with hk | hk <;> simp only [x, hk]
      · exact le_max_left _ _
      · rw [sub_neg_eq_add]
        exact le_max_right _ _
    have hbdd_y : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ dist y (x k)) :=
      ⟨max |y - 1| |y + 1|, eventually_map.2 (Eventually.of_forall hpt)⟩
    have hle : limsup (fun k ↦ dist y (x k)) atTop ≤ max |y - 1| |y + 1| :=
      limsup_le_of_le (isCoboundedUnder_dist x y) (Eventually.of_forall hpt)
    have hge_even : |y - 1| ≤ limsup (fun k ↦ dist y (x k)) atTop := by
      refine le_limsup_of_frequently_le ?_ hbdd_y
      rw [frequently_atTop]
      intro N
      refine ⟨2 * N, by omega, ?_⟩
      simp only [x, pow_mul, neg_one_sq, one_pow, Real.dist_eq, le_rfl]
    have hge_odd : |y + 1| ≤ limsup (fun k ↦ dist y (x k)) atTop := by
      refine le_limsup_of_frequently_le ?_ hbdd_y
      rw [frequently_atTop]
      intro N
      refine ⟨2 * N + 1, by omega, ?_⟩
      simp only [x, pow_succ, pow_mul, mul_neg_one, Real.dist_eq, sub_neg_eq_add]
      norm_num
    exact le_antisymm hle (max_le hge_even hge_odd)
  have hge_one (y : ℝ) : 1 ≤ max |y - 1| |y + 1| := by
    have hsum : (2 : ℝ) ≤ |y - 1| + |y + 1| := by
      linarith [le_abs_self (y + 1), neg_le_abs (y - 1)]
    cases le_total |y - 1| |y + 1| with
    | inl h => rw [max_eq_right h]; linarith
    | inr h => rw [max_eq_left h]; linarith
  have hrad : asympRadius univ x = 1 := by
    refine le_antisymm ?_ ?_
    · calc asympRadius univ x ≤ limsup (fun k ↦ dist (0 : ℝ) (x k)) atTop :=
            asympRadius_le_limsup (mem_univ 0)
        _ = max |(0 : ℝ) - 1| |(0 : ℝ) + 1| := hlimsup 0
        _ = 1 := by norm_num
    · rw [asympRadius_def]
      refine le_csInf (univ_nonempty.image _) ?_
      rintro _ ⟨y, _, rfl⟩
      dsimp only
      rw [hlimsup y]
      exact hge_one y
  ext y
  simp only [mem_asympCenter_iff, mem_univ, true_and, mem_singleton_iff]
  rw [hlimsup, hrad]
  constructor
  · intro hy
    have h1 : |y - 1| ≤ 1 := (le_max_left _ _).trans_eq hy
    have h2 : |y + 1| ≤ 1 := (le_max_right _ _).trans_eq hy
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]
  · rintro rfl
    norm_num

/-- The alternating sequence $x_k = (-1)^k$ in $\mathbb{R}$ does not $\Delta$-converge to any
point of $\mathbb{R}$. -/
theorem not_deltaConvergesTo_neg_one_pow_real :
    ∀ xbar : ℝ, ¬ DeltaConvergesTo univ (fun k : ℕ ↦ (-1 : ℝ) ^ k) xbar := by
  intro xbar h
  have h0 : ({xbar} : Set ℝ) = {0} := h.asympCenter_eq.symm.trans asympCenter_neg_one_pow_real
  have hxbar0 : xbar = 0 := singleton_eq_singleton_iff.1 h0
  have heven : StrictMono (fun j : ℕ ↦ 2 * j) := fun a b hab ↦ by dsimp only; omega
  have hconst : ((fun k : ℕ ↦ (-1 : ℝ) ^ k) ∘ fun j : ℕ ↦ 2 * j) = fun _ ↦ 1 := by
    ext j
    simp [pow_mul]
  have h1 : asympCenter univ ((fun k : ℕ ↦ (-1 : ℝ) ^ k) ∘ fun j : ℕ ↦ 2 * j) = {1} := by
    rw [hconst]
    exact asympCenter_eq_singleton_of_tendsto (mem_univ 1) tendsto_const_nhds
  have hxbar1 : xbar = 1 := singleton_eq_singleton_iff.1 ((h.2 _ heven).symm.trans h1)
  linarith

end DeltaWitnesses

/-! ### Gauges, Gauge Contraction Rates, and Gauge Monotonicity -/

section Gauges

/-- A scalar function $\rho : \mathbb{R} \to \mathbb{R}$ is a *gauge* if it is continuous and
strictly monotone on $[0, \infty)$, vanishes at $0$, and tends to $+\infty$ at $+\infty$. -/
def IsGauge (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Ici 0) ∧ StrictMonoOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ atTop atTop

/-- Definitional equality for `Metric.IsGauge`. -/
theorem isGauge_def (ρ : ℝ → ℝ) :
    IsGauge ρ =
      (ContinuousOn ρ (Ici 0) ∧ StrictMonoOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ atTop atTop) :=
  (rfl)

/-- Logical characterization of `Metric.IsGauge`. -/
@[simp, grind =]
theorem isGauge_iff {ρ : ℝ → ℝ} :
    IsGauge ρ ↔
      ContinuousOn ρ (Ici 0) ∧ StrictMonoOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ atTop atTop :=
  Iff.rfl

/-- A gauge is nonnegative on $[0, \infty)$. -/
theorem IsGauge.nonneg {ρ : ℝ → ℝ} (hρ : IsGauge ρ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ρ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact hρ.2.2.1.ge
  · exact (hρ.2.2.1.symm.trans_lt (hρ.2.1 self_mem_Ici (mem_Ici.2 ht) hpos)).le

/-- A gauge is strictly positive on $(0, \infty)$. -/
theorem IsGauge.pos_of_pos {ρ : ℝ → ℝ} (hρ : IsGauge ρ) {t : ℝ} (ht : 0 < t) : 0 < ρ t :=
  hρ.2.2.1.symm.trans_lt (hρ.2.1 self_mem_Ici (mem_Ici.2 ht.le) ht)

/-- For $t \ge 0$, a gauge vanishes at $t$ if and only if $t = 0$. -/
theorem IsGauge.eq_zero_iff {ρ : ℝ → ℝ} (hρ : IsGauge ρ) {t : ℝ} (ht : 0 ≤ t) :
    ρ t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hρ.2.2.1⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · exact absurd h (hρ.pos_of_pos hpos).ne'

/-- Order-preservation equivalence for a gauge on $[0, \infty)$. -/
theorem IsGauge.le_iff {ρ : ℝ → ℝ} (hρ : IsGauge ρ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ρ s ≤ ρ t ↔ s ≤ t :=
  hρ.2.1.le_iff_le (mem_Ici.2 hs) (mem_Ici.2 ht)

/-- Strict order-preservation equivalence for a gauge on $[0, \infty)$. -/
theorem IsGauge.lt_iff {ρ : ℝ → ℝ} (hρ : IsGauge ρ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ρ s < ρ t ↔ s < t :=
  hρ.2.1.lt_iff_lt (mem_Ici.2 hs) (mem_Ici.2 ht)

/-- The identity function $\mathbb{R} \to \mathbb{R}$ is a gauge. -/
theorem isGauge_id : IsGauge id :=
  ⟨continuousOn_id, strictMono_id.strictMonoOn _, rfl, tendsto_id⟩

/-- Every positive linear scaling $t \mapsto \kappa t$ ($\kappa > 0$) is a gauge. -/
theorem isGauge_mul_pos {κ : ℝ} (hκ : 0 < κ) : IsGauge (fun t ↦ κ * t) :=
  ⟨(continuous_const.mul continuous_id).continuousOn,
    (strictMono_mul_left_of_pos hκ).strictMonoOn _, mul_zero κ,
    tendsto_id.const_mul_atTop hκ⟩

/-- A function $\mu : \mathbb{R} \to \mathbb{R}$ is a *gauge contraction rate* if it is
continuous and strictly monotone on $[0, \infty)$, vanishes at $0$, and satisfies $\mu(t) \le t$
for all $t \ge 0$. -/
def IsGaugeRate (μ : ℝ → ℝ) : Prop :=
  ContinuousOn μ (Ici 0) ∧ μ 0 = 0 ∧ StrictMonoOn μ (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), μ t ≤ t

/-- Definitional equality for `Metric.IsGaugeRate`. -/
theorem isGaugeRate_def (μ : ℝ → ℝ) :
    IsGaugeRate μ =
      (ContinuousOn μ (Ici 0) ∧ μ 0 = 0 ∧ StrictMonoOn μ (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), μ t ≤ t) :=
  (rfl)

/-- Logical characterization of `Metric.IsGaugeRate`. -/
@[simp, grind =]
theorem isGaugeRate_iff {μ : ℝ → ℝ} :
    IsGaugeRate μ ↔
      ContinuousOn μ (Ici 0) ∧ μ 0 = 0 ∧ StrictMonoOn μ (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → μ t ≤ t :=
  Iff.rfl

/-- A gauge contraction rate is nonnegative on $[0, \infty)$. -/
theorem IsGaugeRate.nonneg {μ : ℝ → ℝ} (hμ : IsGaugeRate μ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ μ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact hμ.2.1.ge
  · exact (hμ.2.1.symm.trans_lt (hμ.2.2.1 self_mem_Ici (mem_Ici.2 ht) hpos)).le

/-- A gauge contraction rate satisfies $\mu(t) \le t$ for all $t \ge 0$. -/
theorem IsGaugeRate.le_self {μ : ℝ → ℝ} (hμ : IsGaugeRate μ) {t : ℝ} (ht : 0 ≤ t) : μ t ≤ t :=
  hμ.2.2.2 t (mem_Ici.2 ht)

/-- A gauge contraction rate is monotone on $[0, \infty)$. -/
theorem IsGaugeRate.monotoneOn {μ : ℝ → ℝ} (hμ : IsGaugeRate μ) : MonotoneOn μ (Ici 0) :=
  hμ.2.2.1.monotoneOn

/-- Iterates of a gauge contraction rate preserve $[0, \infty)$. -/
theorem IsGaugeRate.iterate_mem_nonneg {μ : ℝ → ℝ} (hμ : IsGaugeRate μ) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) (j : ℕ) : μ^[j] t ∈ Ici (0 : ℝ) := by
  induction j with
  | zero => exact ht
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact mem_Ici.2 (hμ.nonneg (mem_Ici.1 ih))

/-- Iterates of a gauge contraction rate on $t \ge 0$ form a nonincreasing sequence. -/
theorem IsGaugeRate.iterate_antitone {μ : ℝ → ℝ} (hμ : IsGaugeRate μ) {t : ℝ} (ht : 0 ≤ t) :
    Antitone (fun j : ℕ ↦ μ^[j] t) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rw [Function.iterate_succ_apply']
  exact hμ.le_self (mem_Ici.1 (hμ.iterate_mem_nonneg (mem_Ici.2 ht) j))

/-- Iterates of a gauge contraction rate are monotone in the initial point on $[0, \infty)$. -/
theorem IsGaugeRate.iterate_mono {μ : ℝ → ℝ} (hμ : IsGaugeRate μ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (j : ℕ) : μ^[j] s ≤ μ^[j] t := by
  induction j with
  | zero => exact hst
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hμ.monotoneOn (hμ.iterate_mem_nonneg (mem_Ici.2 hs) j)
        (hμ.iterate_mem_nonneg (mem_Ici.2 (hs.trans hst)) j) ih

/-- If a gauge contraction rate satisfies $\mu(t) < t$ for all $t > 0$, then its iterates
converge to $0$ for every starting value $s \ge 0$. -/
theorem IsGaugeRate.tendsto_iterate_zero {μ : ℝ → ℝ} (hμ : IsGaugeRate μ)
    (hlt : ∀ t > 0, μ t < t) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun j : ℕ ↦ μ^[j] s) atTop (𝓝 0) := by
  set L := ⨅ j : ℕ, μ^[j] s
  have hbdd : BddBelow (range fun j : ℕ ↦ μ^[j] s) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact mem_Ici.1 (hμ.iterate_mem_nonneg (mem_Ici.2 hs) j)
  have hlim : Tendsto (fun j : ℕ ↦ μ^[j] s) atTop (𝓝 L) :=
    tendsto_atTop_ciInf (hμ.iterate_antitone hs) hbdd
  have hL0 : 0 ≤ L := le_ciInf fun j ↦ mem_Ici.1 (hμ.iterate_mem_nonneg (mem_Ici.2 hs) j)
  have hμ_within : Tendsto (fun j : ℕ ↦ μ^[j] s) atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun j ↦ hμ.iterate_mem_nonneg (mem_Ici.2 hs) j)
  have hμ_lim : Tendsto (fun j : ℕ ↦ μ (μ^[j] s)) atTop (𝓝 (μ L)) :=
    (hμ.1 L (mem_Ici.2 hL0)).tendsto.comp hμ_within
  have hshift_lim : Tendsto (fun j : ℕ ↦ μ (μ^[j] s)) atTop (𝓝 L) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ Function.iterate_succ_apply' μ j s
  have hfix : μ L = L := tendsto_nhds_unique hμ_lim hshift_lim
  rcases eq_or_lt_of_le hL0 with h0 | hpos
  · exact h0 ▸ hlim
  · exact absurd hfix (hlt L hpos).ne

/-- Every linear scaling $t \mapsto c t$ with $c \in (0, 1]$ is a gauge contraction rate. -/
theorem isGaugeRate_mul_of_pos_le_one {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    IsGaugeRate (fun t ↦ c * t) :=
  ⟨(continuous_const.mul continuous_id).continuousOn, mul_zero c,
    (strictMono_mul_left_of_pos hc0).strictMonoOn _,
    fun _ ht ↦ mul_le_of_le_one_left (mem_Ici.1 ht) hc1⟩

/-- The identically zero map is not a gauge contraction rate because it fails strict
monotonicity on $[0, \infty)$. -/
theorem not_isGaugeRate_zero : ¬ IsGaugeRate (fun _ : ℝ ↦ 0) := by
  intro h
  have hlt := h.2.2.1 self_mem_Ici (mem_Ici.2 zero_le_one) zero_lt_one
  exact lt_irrefl (0 : ℝ) hlt

/-- The tail series rate $s_k(t) = \sum_{j=k}^\infty \mu^{(j)}(t)$ associated with a gauge
contraction rate $\mu$. -/
noncomputable def gaugeTailSum (μ : ℝ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑' j : ℕ, μ^[j + k] t

/-- Definitional equality for `Metric.gaugeTailSum`. -/
theorem gaugeTailSum_def (μ : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    gaugeTailSum μ t k = ∑' j : ℕ, μ^[j + k] t :=
  (rfl)

/-- The tail series `Metric.gaugeTailSum μ t k` converges to $0$ as $k \to \infty$. -/
theorem tendsto_gaugeTailSum (μ : ℝ → ℝ) (t : ℝ) :
    Tendsto (gaugeTailSum μ t) atTop (𝓝 0) := by
  change Tendsto (fun k ↦ ∑' j : ℕ, μ^[j + k] t) atTop (𝓝 0)
  exact tendsto_sum_nat_add (fun n ↦ μ^[n] t)

/-- The tail series `Metric.gaugeTailSum μ t k` is nonnegative whenever `Metric.IsGaugeRate μ`
and $t \ge 0$. -/
theorem gaugeTailSum_nonneg {μ : ℝ → ℝ} (hμ : IsGaugeRate μ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ gaugeTailSum μ t k :=
  tsum_nonneg fun j ↦ mem_Ici.1 (hμ.iterate_mem_nonneg (mem_Ici.2 ht) (j + k))

/-- Under summability of $( \mu^{(j)}(t) )_{j \in \mathbb{N}}$, the tail sum
`Metric.gaugeTailSum μ t` is nonincreasing in $k$. -/
theorem gaugeTailSum_antitone {μ : ℝ → ℝ} (hμ : IsGaugeRate μ) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable fun j : ℕ ↦ μ^[j] t) : Antitone (gaugeTailSum μ t) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hk : Summable fun j : ℕ ↦ μ^[j + k] t := (summable_nat_add_iff k).2 hs
  have hsplit : gaugeTailSum μ t k = μ^[k] t + gaugeTailSum μ t (k + 1) := by
    rw [gaugeTailSum_def, gaugeTailSum_def, hk.tsum_eq_zero_add]
    simp only [zero_add]
    congr 1
    exact tsum_congr fun j ↦ by rw [add_assoc, add_comm 1 k]
  linarith [mem_Ici.1 (hμ.iterate_mem_nonneg (mem_Ici.2 ht) k)]

/-- Any finite partial sum $\sum_{i=k}^{l-1} \mu^{(i)}(t)$ is bounded above by the tail sum
`Metric.gaugeTailSum μ t k`. -/
theorem sum_Ico_iterate_le_gaugeTailSum {μ : ℝ → ℝ} (hμ : IsGaugeRate μ) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable fun j : ℕ ↦ μ^[j] t) (k l : ℕ) :
    ∑ i ∈ Finset.Ico k l, μ^[i] t ≤ gaugeTailSum μ t k := by
  rw [Finset.sum_Ico_eq_sum_range, gaugeTailSum_def]
  have hsum_k : Summable fun j : ℕ ↦ μ^[j + k] t := (summable_nat_add_iff k).2 hs
  have hrew : ∑ j ∈ Finset.range (l - k), μ^[k + j] t =
      ∑ j ∈ Finset.range (l - k), μ^[j + k] t := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm]
  rw [hrew]
  exact hsum_k.sum_le_tsum (Finset.range (l - k))
    (fun j _ ↦ mem_Ici.1 (hμ.iterate_mem_nonneg (mem_Ici.2 ht) (j + k)))

/-- A sequence $(x_k)_{k \in \mathbb{N}}$ is *gauge monotone* relative to $D \subseteq X$ with rate
$\mu$ if $d(x_{k+1}, D) \le \mu(d(x_k, D))$ for all $k \in \mathbb{N}$. -/
def IsGaugeMonotone {X : Type*} [PseudoMetricSpace X] (D : Set X) (μ : ℝ → ℝ) (x : ℕ → X) :
    Prop :=
  ∀ k : ℕ, infDist (x (k + 1)) D ≤ μ (infDist (x k) D)

/-- Definitional equality for `Metric.IsGaugeMonotone`. -/
theorem isGaugeMonotone_def {X : Type*} [PseudoMetricSpace X] (D : Set X) (μ : ℝ → ℝ)
    (x : ℕ → X) :
    IsGaugeMonotone D μ x = (∀ k : ℕ, infDist (x (k + 1)) D ≤ μ (infDist (x k) D)) :=
  (rfl)

/-- Logical characterization of `Metric.IsGaugeMonotone`. -/
@[grind =]
theorem isGaugeMonotone_iff {X : Type*} [PseudoMetricSpace X] {D : Set X} {μ : ℝ → ℝ}
    {x : ℕ → X} :
    IsGaugeMonotone D μ x ↔ ∀ k : ℕ, infDist (x (k + 1)) D ≤ μ (infDist (x k) D) :=
  Iff.rfl

/-- Iterating gauge monotonicity bounds $d(x_k, D)$ by $\mu^{(k)}(d(x_0, D))$. -/
theorem IsGaugeMonotone.infDist_le_iterate {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {μ : ℝ → ℝ} {x : ℕ → X} (hmon : IsGaugeMonotone D μ x) (hμ : IsGaugeRate μ) (k : ℕ) :
    infDist (x k) D ≤ μ^[k] (infDist (x 0) D) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine (hmon k).trans ?_
      exact hμ.monotoneOn (mem_Ici.2 infDist_nonneg)
        (hμ.iterate_mem_nonneg (mem_Ici.2 infDist_nonneg) k) ih

/-- A sequence $(x_k)_{k \in \mathbb{N}}$ is *linearly monotone* relative to $D \subseteq X$ with
rate $c \in [0, 1]$ if $d(x_{k+1}, D) \le c \, d(x_k, D)$ for all $k \in \mathbb{N}$. -/
def IsLinearlyMonotone {X : Type*} [PseudoMetricSpace X] (D : Set X) (c : ℝ) (x : ℕ → X) :
    Prop :=
  0 ≤ c ∧ c ≤ 1 ∧ ∀ k : ℕ, infDist (x (k + 1)) D ≤ c * infDist (x k) D

/-- Definitional equality for `Metric.IsLinearlyMonotone`. -/
theorem isLinearlyMonotone_def {X : Type*} [PseudoMetricSpace X] (D : Set X) (c : ℝ) (x : ℕ → X) :
    IsLinearlyMonotone D c x =
      (0 ≤ c ∧ c ≤ 1 ∧ ∀ k : ℕ, infDist (x (k + 1)) D ≤ c * infDist (x k) D) :=
  (rfl)

/-- Logical characterization of `Metric.IsLinearlyMonotone`. -/
@[simp, grind =]
theorem isLinearlyMonotone_iff {X : Type*} [PseudoMetricSpace X] {D : Set X} {c : ℝ}
    {x : ℕ → X} :
    IsLinearlyMonotone D c x ↔
      0 ≤ c ∧ c ≤ 1 ∧ ∀ k : ℕ, infDist (x (k + 1)) D ≤ c * infDist (x k) D :=
  Iff.rfl

/-- Linear monotonicity with rate $c$ implies gauge monotonicity with rate $t \mapsto c t$. -/
theorem IsLinearlyMonotone.isGaugeMonotone {X : Type*} [PseudoMetricSpace X] {D : Set X} {c : ℝ}
    {x : ℕ → X} (h : IsLinearlyMonotone D c x) : IsGaugeMonotone D (fun t ↦ c * t) x :=
  h.2.2

/-- Linear monotonicity with rate $c > 0$ supplies a valid `Metric.IsGaugeRate` via
$t \mapsto c t$. -/
theorem IsLinearlyMonotone.isGaugeRate_mul {X : Type*} [PseudoMetricSpace X] {D : Set X} {c : ℝ}
    {x : ℕ → X} (h : IsLinearlyMonotone D c x) (hc : 0 < c) :
    IsGaugeRate (fun t ↦ c * t) :=
  isGaugeRate_mul_of_pos_le_one hc h.2.1

/-- Linear monotonicity bounds $d(x_k, D)$ by $c^k d(x_0, D)$ for all $k \in \mathbb{N}$. -/
theorem IsLinearlyMonotone.infDist_le_pow {X : Type*} [PseudoMetricSpace X] {D : Set X} {c : ℝ}
    {x : ℕ → X} (h : IsLinearlyMonotone D c x) (k : ℕ) :
    infDist (x k) D ≤ c ^ k * infDist (x 0) D := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc infDist (x (k + 1)) D ≤ c * infDist (x k) D := h.2.2 k
        _ ≤ c * (c ^ k * infDist (x 0) D) := mul_le_mul_of_nonneg_left ih h.1
        _ = c ^ (k + 1) * infDist (x 0) D := by rw [pow_succ']; ring

/-- A sequence $(x_k)_{k \in \mathbb{N}}$ *converges gauge monotonically* to $x^* \in X$ relative to
$D \subseteq X$ with rate $\mu$ if $\mu$ is a gauge contraction rate with summable iterates on
$[0, \infty)$, $(x_k)$ is gauge monotone relative to $D$ with rate $\mu$, and there exists $a > 0$
such that $d(x_k, x^*) \le a \sum_{j=k}^\infty \mu^{(j)}(d(x_0, D))$ for all $k \in \mathbb{N}$. -/
def GaugeConvergesTo {X : Type*} [PseudoMetricSpace X] (D : Set X) (μ : ℝ → ℝ) (x : ℕ → X)
    (xstar : X) : Prop :=
  IsGaugeRate μ ∧ (∀ s ≥ 0, Summable fun j : ℕ ↦ μ^[j] s) ∧ IsGaugeMonotone D μ x ∧
    ∃ a > 0, ∀ k : ℕ, dist (x k) xstar ≤ a * gaugeTailSum μ (infDist (x 0) D) k

/-- Definitional equality for `Metric.GaugeConvergesTo`. -/
theorem gaugeConvergesTo_def {X : Type*} [PseudoMetricSpace X] (D : Set X) (μ : ℝ → ℝ)
    (x : ℕ → X) (xstar : X) :
    GaugeConvergesTo D μ x xstar =
      (IsGaugeRate μ ∧ (∀ s ≥ 0, Summable fun j : ℕ ↦ μ^[j] s) ∧ IsGaugeMonotone D μ x ∧
        ∃ a > 0, ∀ k : ℕ, dist (x k) xstar ≤ a * gaugeTailSum μ (infDist (x 0) D) k) :=
  (rfl)

/-- Logical characterization of `Metric.GaugeConvergesTo` expanded into simp normal form. -/
@[simp, grind =]
theorem gaugeConvergesTo_iff {X : Type*} [PseudoMetricSpace X] {D : Set X} {μ : ℝ → ℝ}
    {x : ℕ → X} {xstar : X} :
    GaugeConvergesTo D μ x xstar ↔
      (ContinuousOn μ (Ici 0) ∧ μ 0 = 0 ∧ StrictMonoOn μ (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → μ t ≤ t) ∧
        (∀ s : ℝ, 0 ≤ s → Summable fun j : ℕ ↦ μ^[j] s) ∧ IsGaugeMonotone D μ x ∧
        ∃ a : ℝ, 0 < a ∧
          ∀ k : ℕ, dist (x k) xstar ≤ a * gaugeTailSum μ (infDist (x 0) D) k := by
  simp only [GaugeConvergesTo, isGaugeRate_iff, ge_iff_le, gt_iff_lt]

/-- Extracting `Metric.IsGaugeRate` from `Metric.GaugeConvergesTo`. -/
theorem GaugeConvergesTo.isGaugeRate {X : Type*} [PseudoMetricSpace X] {D : Set X} {μ : ℝ → ℝ}
    {x : ℕ → X} {xstar : X} (h : GaugeConvergesTo D μ x xstar) : IsGaugeRate μ :=
  h.1

/-- Extracting iterate summability from `Metric.GaugeConvergesTo`. -/
theorem GaugeConvergesTo.summable {X : Type*} [PseudoMetricSpace X] {D : Set X} {μ : ℝ → ℝ}
    {x : ℕ → X} {xstar : X} (h : GaugeConvergesTo D μ x xstar) {s : ℝ} (hs : 0 ≤ s) :
    Summable fun j : ℕ ↦ μ^[j] s :=
  h.2.1 s hs

/-- Extracting `Metric.IsGaugeMonotone` from `Metric.GaugeConvergesTo`. -/
theorem GaugeConvergesTo.isGaugeMonotone {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {μ : ℝ → ℝ} {x : ℕ → X} {xstar : X} (h : GaugeConvergesTo D μ x xstar) :
    IsGaugeMonotone D μ x :=
  h.2.2.1

/-- Gauge-monotone convergence implies convergence in the pseudometric topology. -/
theorem GaugeConvergesTo.tendsto {X : Type*} [PseudoMetricSpace X] {D : Set X} {μ : ℝ → ℝ}
    {x : ℕ → X} {xstar : X} (h : GaugeConvergesTo D μ x xstar) :
    Tendsto x atTop (𝓝 xstar) := by
  obtain ⟨_, _, _, a, _, ha⟩ := h
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k ↦ dist_nonneg) ha
  simpa only [mul_zero] using (tendsto_const_nhds (x := a)).mul
    (tendsto_gaugeTailSum μ (infDist (x 0) D))

/-- In a complete pseudometric space, a gauge-monotone sequence with summable rate iterates whose
step sizes $d(x_k, x_{k+1})$ are bounded by a fixed multiple of $d(x_k, D)$ converges gauge
monotonically to a limit $x^* \in X$. -/
theorem exists_gaugeConvergesTo_of_dist_succ_le {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    {D : Set X} {μ : ℝ → ℝ} {x : ℕ → X} (hμ : IsGaugeRate μ)
    (hs : ∀ s ≥ 0, Summable fun j : ℕ ↦ μ^[j] s) (hmon : IsGaugeMonotone D μ x)
    (hstep : ∃ b > 0, ∀ k : ℕ, dist (x k) (x (k + 1)) ≤ b * infDist (x k) D) :
    ∃ xstar : X, GaugeConvergesTo D μ x xstar := by
  obtain ⟨b, hb, hstep_le⟩ := hstep
  set t₀ := infDist (x 0) D
  have hsum_t₀ : Summable fun k : ℕ ↦ b * μ^[k] t₀ := (hs t₀ infDist_nonneg).mul_left b
  have hle_step (k : ℕ) : dist (x k) (x (k + 1)) ≤ b * μ^[k] t₀ :=
    (hstep_le k).trans (mul_le_mul_of_nonneg_left (hmon.infDist_le_iterate hμ k) hb.le)
  have hcauchy : CauchySeq x := cauchySeq_of_dist_le_of_summable _ hle_step hsum_t₀
  obtain ⟨xstar, hxstar⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨xstar, hμ, hs, hmon, b, hb, fun k ↦ ?_⟩
  have hdist_tsum := dist_le_tsum_of_dist_le_of_tendsto (fun n ↦ b * μ^[n] t₀) hle_step hsum_t₀
    hxstar k
  have hrew : (∑' j : ℕ, b * μ^[k + j] t₀) = b * gaugeTailSum μ t₀ k := by
    rw [gaugeTailSum_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [add_comm]
  exact hdist_tsum.trans_eq hrew

/-- Concrete witness: $x_k = 2^{-k} \in \mathbb{R}$ converges gauge monotonically to $0$
relative to $\{0\}$ with linear rate $\mu(t) = t / 2$. -/
theorem gaugeConvergesTo_half_pow_real :
    GaugeConvergesTo ({0} : Set ℝ) (fun t ↦ (1 / 2 : ℝ) * t) (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 := by
  let μ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t
  have hμ : IsGaugeRate μ := isGaugeRate_mul_of_pos_le_one (by norm_num) (by norm_num)
  have hiter (s : ℝ) (j : ℕ) : μ^[j] s = (1 / 2 : ℝ) ^ j * s := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        dsimp only [μ]
        rw [pow_succ']
        ring
  have hs (s : ℝ) (_ : 0 ≤ s) : Summable fun j : ℕ ↦ μ^[j] s := by
    simp only [hiter]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right s
  have hmon : IsGaugeMonotone ({0} : Set ℝ) μ (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
    intro k
    have hp1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hpk : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    rw [infDist_singleton, infDist_singleton, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg hp1, abs_of_nonneg hpk]
    dsimp only [μ]
    rw [pow_succ']
  refine ⟨hμ, hs, hmon, 1, zero_lt_one, fun k ↦ ?_⟩
  have h0 : infDist ((1 / 2 : ℝ) ^ (0 : ℕ)) ({0} : Set ℝ) = 1 := by
    simp
  rw [h0, gaugeTailSum_def, one_mul]
  have htail : (∑' j : ℕ, μ^[j + k] 1) = ∑' j : ℕ, (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ j := by
    refine tsum_congr fun j ↦ ?_
    rw [hiter, mul_one, pow_add, mul_comm]
  rw [htail, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
  rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]

end Gauges

/-! ### Relative Metric Regularity and Metric Subregularity -/

section MetricRegularity

/-- A map $T : X \to Y$ is *metrically regular on $U_1 \times U_2$ relative to $\Lambda \subseteq X$
with gauge $\rho$* if for all $x \in U_1 \cap \Lambda$ and $y \in U_2$ with
$0 < \rho(d_Y(y, T x))$, one has
`Metric.infEDist x (T ⁻¹' {y} ∩ Λ) ≤ ENNReal.ofReal (ρ (dist y (T x)))`. Using `Metric.infEDist`
ensures that an empty fiber `T ⁻¹' {y} ∩ Λ = ∅` evaluates to `⊤` and refutes regularity. -/
def IsMetricallyRegularOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (T : X → Y) (U₁ : Set X) (U₂ : Set Y) (Λ : Set X) (ρ : ℝ → ℝ) : Prop :=
  ∀ x ∈ U₁ ∩ Λ, ∀ y ∈ U₂, 0 < ρ (dist y (T x)) →
    infEDist x (T ⁻¹' {y} ∩ Λ) ≤ ENNReal.ofReal (ρ (dist y (T x)))

/-- Definitional equality for `Metric.IsMetricallyRegularOn`. -/
theorem isMetricallyRegularOn_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (T : X → Y) (U₁ : Set X) (U₂ : Set Y) (Λ : Set X) (ρ : ℝ → ℝ) :
    IsMetricallyRegularOn T U₁ U₂ Λ ρ =
      (∀ x ∈ U₁ ∩ Λ, ∀ y ∈ U₂, 0 < ρ (dist y (T x)) →
        infEDist x (T ⁻¹' {y} ∩ Λ) ≤ ENNReal.ofReal (ρ (dist y (T x)))) :=
  (rfl)

/-- Logical characterization of `Metric.IsMetricallyRegularOn` in simp normal form. -/
@[simp, grind =]
theorem isMetricallyRegularOn_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T : X → Y} {U₁ : Set X} {U₂ : Set Y} {Λ : Set X} {ρ : ℝ → ℝ} :
    IsMetricallyRegularOn T U₁ U₂ Λ ρ ↔
      ∀ x ∈ U₁, x ∈ Λ → ∀ y ∈ U₂, 0 < ρ (dist y (T x)) →
        infEDist x (T ⁻¹' {y} ∩ Λ) ≤ ENNReal.ofReal (ρ (dist y (T x))) := by
  simp only [IsMetricallyRegularOn, mem_inter_iff, and_imp]

/-- A map $T : X \to Y$ is *metrically subregular for $\bar{y}$ on $U_1$ relative to $\Lambda$ with
gauge $\rho$* if it is metrically regular on $U_1 \times \{\bar{y}\}$ relative to $\Lambda$ with
gauge $\rho$. -/
def IsMetricallySubregularAt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (T : X → Y) (ybar : Y) (U₁ Λ : Set X) (ρ : ℝ → ℝ) : Prop :=
  IsMetricallyRegularOn T U₁ {ybar} Λ ρ

/-- Definitional equality for `Metric.IsMetricallySubregularAt`. -/
theorem isMetricallySubregularAt_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (T : X → Y) (ybar : Y) (U₁ Λ : Set X) (ρ : ℝ → ℝ) :
    IsMetricallySubregularAt T ybar U₁ Λ ρ = IsMetricallyRegularOn T U₁ {ybar} Λ ρ :=
  (rfl)

/-- Logical characterization of `Metric.IsMetricallySubregularAt` in simp normal form. -/
@[simp, grind =]
theorem isMetricallySubregularAt_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T : X → Y} {ybar : Y} {U₁ Λ : Set X} {ρ : ℝ → ℝ} :
    IsMetricallySubregularAt T ybar U₁ Λ ρ ↔
      ∀ x ∈ U₁, x ∈ Λ → 0 < ρ (dist ybar (T x)) →
        infEDist x (T ⁻¹' {ybar} ∩ Λ) ≤ ENNReal.ofReal (ρ (dist ybar (T x))) := by
  simp only [IsMetricallySubregularAt, isMetricallyRegularOn_iff, mem_singleton_iff,
    forall_eq]

/-- When the constrained fiber $T^{-1}(\bar{y}) \cap \Lambda$ is nonempty, $(Y, d_Y)$ is a metric
space, and $\rho$ is a gauge, metric subregularity is equivalent to the real-valued infimal-distance
inequality $d(x, T^{-1}(\bar{y}) \cap \Lambda) \le \rho(d_Y(\bar{y}, T x))$ for all
$x \in U_1 \cap \Lambda$. -/
theorem isMetricallySubregularAt_iff_infDist {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {T : X → Y} {ybar : Y} {U₁ Λ : Set X} {ρ : ℝ → ℝ}
    (hS : (T ⁻¹' {ybar} ∩ Λ).Nonempty) (hρ : IsGauge ρ) :
    IsMetricallySubregularAt T ybar U₁ Λ ρ ↔
      ∀ x ∈ U₁ ∩ Λ, infDist x (T ⁻¹' {ybar} ∩ Λ) ≤ ρ (dist ybar (T x)) := by
  rw [isMetricallySubregularAt_iff]
  constructor
  · intro h x hx
    have hdnn : 0 ≤ dist ybar (T x) := dist_nonneg
    rcases (hρ.nonneg hdnn).eq_or_lt with h0 | hpos
    · have hd0 : dist ybar (T x) = 0 := (hρ.eq_zero_iff hdnn).1 h0.symm
      have hy : T x = ybar := (dist_eq_zero.1 hd0).symm
      have hxS : x ∈ T ⁻¹' {ybar} ∩ Λ := ⟨hy, hx.2⟩
      rw [infDist_zero_of_mem hxS]
      exact h0.symm.ge
    · have hle := h x hx.1 hx.2 hpos
      rw [infDist]
      exact ENNReal.toReal_le_of_le_ofReal (hρ.nonneg hdnn) hle
  · intro h x hxU hxΛ hpos
    have hdnn : 0 ≤ dist ybar (T x) := dist_nonneg
    have hle := h x ⟨hxU, hxΛ⟩
    rw [infDist] at hle
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hS) (hρ.nonneg hdnn)).2 hle

/-- Specialization of `Metric.isMetricallySubregularAt_iff_infDist` to a linear gauge
$\rho(t) = \kappa t$ ($\kappa > 0$). -/
theorem isMetricallySubregularAt_linear_iff {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {T : X → Y} {ybar : Y} {U₁ Λ : Set X} {κ : ℝ} (hκ : 0 < κ)
    (hS : (T ⁻¹' {ybar} ∩ Λ).Nonempty) :
    IsMetricallySubregularAt T ybar U₁ Λ (fun t ↦ κ * t) ↔
      ∀ x ∈ U₁ ∩ Λ, infDist x (T ⁻¹' {ybar} ∩ Λ) ≤ κ * dist ybar (T x) :=
  isMetricallySubregularAt_iff_infDist hS (isGauge_mul_pos hκ)

/-- Witness: the identity map on any pseudometric space is metrically regular on $U_1 \times U_2$
relative to `Set.univ` with any linear gauge $t \mapsto \kappa t$ ($\kappa \ge 1$). -/
theorem isMetricallyRegularOn_id_linear {X : Type*} [PseudoMetricSpace X] (U₁ U₂ : Set X)
    {κ : ℝ} (hκ : 1 ≤ κ) :
    IsMetricallyRegularOn id U₁ U₂ univ (fun t ↦ κ * t) := by
  intro x _ y _ _
  have hpre : (id : X → X) ⁻¹' {y} ∩ univ = {y} := by ext z; simp
  rw [hpre, infEDist_singleton, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  calc dist x y = dist y x := dist_comm x y
    _ = 1 * dist y x := (one_mul _).symm
    _ ≤ κ * dist y x := mul_le_mul_of_nonneg_right hκ dist_nonneg

/-- Separation witness: because `Metric.IsMetricallyRegularOn` uses `Metric.infEDist`, an empty
fiber refutes metric subregularity even when the real-valued `Metric.infDist` defaults to $0$; in
particular, $x \mapsto x^2$ on $\mathbb{R}$ is not metrically subregular at $-1$ with gauge `id`. -/
theorem not_isMetricallySubregularAt_sq_neg_one :
    ¬ IsMetricallySubregularAt (fun x : ℝ ↦ x ^ 2) (-1) univ univ id := by
  intro h
  rw [isMetricallySubregularAt_iff] at h
  have h0 := h 0 (mem_univ 0) (mem_univ 0) (by norm_num [Real.dist_eq])
  have hempty : (fun x : ℝ ↦ x ^ 2) ⁻¹' {-1} ∩ univ = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_univ, and_true,
      mem_empty_iff_false, iff_false]
    nlinarith [sq_nonneg x]
  rw [hempty, infEDist_empty] at h0
  exact ENNReal.top_ne_ofReal (le_antisymm le_top h0).symm

end MetricRegularity

end

end Metric
