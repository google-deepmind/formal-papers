/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Basic

/-!
# Felt Metric Spaces, Ball Topologies, $0$-Completeness, and $0$-Continuity

This module formalizes felt metric spaces (Pasicki, *Topology Appl.* 282 (2020), Definition 6.1),
their open-ball topologies and convergence of $0$-limits, $0$-Cauchy sequences, $0$-completeness,
$0$-continuity, the canonical bridge from metric spaces, and a concrete non-metric $0$-complete
felt metric space on $\mathbb{R}$, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Metric.FeltMetricSpace`, `Metric.feltDist`, `Metric.feltDist_nonneg`,
  `Metric.eq_of_feltDist_eq_zero`, `Metric.feltDist_symm`, `Metric.feltDist_uniform_cont`:
  typeclass and axioms for felt metric spaces.
* `Metric.FeltMetricSpace.ball`, `Metric.FeltMetricSpace.ballTopologicalSpace`: open felt-metric
  balls and the open-ball topology.
* `Metric.IsZeroCauchySeq`, `Metric.ZeroCompleteSpace`, `Metric.ZeroContinuousAt`,
  `Metric.ZeroContinuous`: $0$-Cauchy sequences, $0$-completeness, and $0$-continuity.
* `Metric.feltMetricSpaceOfMetricSpace`, `Metric.shiftedAbsFeltMetricSpace`: canonical bridge
  from `MetricSpace` and concrete non-metric felt metric on $\mathbb{R}$ with non-vanishing
  self-distance.

## Main results

* `Metric.tendsto_feltDist_right_of_tendsto_zero`, `Metric.feltDist_self_eq_zero_of_tendsto_zero`,
  `Metric.tendsto_feltDist_self_zero_of_tendsto_step_zero`, `Metric.eq_of_tendsto_feltDist_zero`,
  `Metric.FeltMetricSpace.tendsto_nhds_ballTopologicalSpace_of_tendsto_feltDist_zero`:
  convergence, uniqueness of $0$-limits, and convergence in the open-ball topology.
* `Metric.zeroCompleteSpace_of_metricSpace`, `Metric.zeroContinuousAt_of_metricSpace`:
  completeness and continuity transfer from `MetricSpace`.
* `Metric.shiftedAbsFeltMetricSpace_feltDist_one_one`,
  `Metric.shiftedAbsFeltMetricSpace_feltDist_one_one_ne_zero`,
  `Metric.zeroCompleteSpace_shiftedAbsFeltMetricSpace`: non-vanishing self-distance and
  $0$-completeness of `Metric.shiftedAbsFeltMetricSpace`.

## References

* L. Pasicki, *A strong fixed point theorem*, Topology Appl. 282 (2020), 107300, Definition 6.1,
  doi:10.1016/j.topol.2020.107300.
* M. M. Deza and E. Deza, *Encyclopedia of Distances*, Springer, 2014,
  doi:10.1007/978-3-662-44342-2.
* Lech Pasicki, *My last fixed point theorem*, arXiv:2107.01022 (2021) (source licensed under
  CC0 1.0).

## Tags

felt metric, dislocated metric, ball topology, 0-completeness, 0-continuity
-/

public section

open Set Filter
open scoped Topology

namespace Metric

/-- A *felt metric space* `(X, feltDist)` is a type `X` equipped with a symmetric nonnegative
function `feltDist : X → X → ℝ` separating distinct points at distance zero and uniformly
continuous in each argument (Pasicki, *Topology Appl.* 282 (2020), Definition 6.1). -/
class FeltMetricSpace (X : Type*) where
  /-- The felt distance function `p : X → X → ℝ`. -/
  feltDist : X → X → ℝ
  /-- Nonnegativity of the felt distance. -/
  feltDist_nonneg : ∀ x y : X, 0 ≤ feltDist x y
  /-- Points at felt distance zero are equal. -/
  eq_of_feltDist_eq_zero : ∀ {x y : X}, feltDist x y = 0 → x = y
  /-- Symmetry of the felt distance. -/
  feltDist_symm : ∀ x y : X, feltDist x y = feltDist y x
  /-- Uniform continuity of `y ↦ feltDist y x` uniformly in `x`. -/
  feltDist_uniform_cont :
    ∀ ε > 0, ∃ δ > 0, ∀ x y z : X, feltDist z y < δ → |feltDist z x - feltDist y x| < ε

export FeltMetricSpace (feltDist feltDist_nonneg eq_of_feltDist_eq_zero feltDist_symm
  feltDist_uniform_cont)

section Basic

variable {X : Type*} [FeltMetricSpace X]

private lemma dist_feltDist_zero (a b : X) : dist (feltDist a b) 0 = feltDist a b := by
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (feltDist_nonneg a b)]

/-- Symmetry of `feltDist` stated as a commutativity lemma. -/
lemma feltDist_comm (x y : X) : feltDist x y = feltDist y x :=
  feltDist_symm x y

/-- If `feltDist (u n) x → 0`, then `feltDist (u n) y → feltDist x y` for every `y : X`. -/
theorem tendsto_feltDist_right_of_tendsto_zero {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ feltDist (u n) x) atTop (𝓝 0)) (y : X) :
    Tendsto (fun n ↦ feltDist (u n) y) atTop (𝓝 (feltDist x y)) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := @feltDist_uniform_cont X _ ε hε
  obtain ⟨N, hN⟩ := hu δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : feltDist (u n) x < δ := by
    simpa [dist_feltDist_zero] using hN n hn
  rw [Real.dist_eq]
  exact hunif y x (u n) hlt

/-- If `feltDist (u n) x → 0`, then `feltDist x x = 0`. -/
theorem feltDist_self_eq_zero_of_tendsto_zero {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ feltDist (u n) x) atTop (𝓝 0)) :
    feltDist x x = 0 :=
  tendsto_nhds_unique (tendsto_feltDist_right_of_tendsto_zero hu x) hu

/-- If `feltDist (u (n + 1)) (u n) → 0`, then `feltDist (u n) (u n) → 0`. -/
theorem tendsto_feltDist_self_zero_of_tendsto_step_zero {u : ℕ → X}
    (hu : Tendsto (fun n ↦ feltDist (u (n + 1)) (u n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ feltDist (u n) (u n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := @feltDist_uniform_cont X _ (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := hu (min δ (ε / 2)) (lt_min hδ (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep : feltDist (u (n + 1)) (u n) < min δ (ε / 2) := by
    simpa [dist_feltDist_zero] using hN n hn
  have hdiff : |feltDist (u (n + 1)) (u n) - feltDist (u n) (u n)| < ε / 2 :=
    hunif (u n) (u n) (u (n + 1)) (lt_of_lt_of_le hstep (min_le_left _ _))
  have hstep2 : feltDist (u (n + 1)) (u n) < ε / 2 :=
    lt_of_lt_of_le hstep (min_le_right _ _)
  rw [dist_feltDist_zero]
  have habs := abs_lt.mp hdiff
  linarith

/-- Uniqueness of limits at felt distance zero. -/
theorem eq_of_tendsto_feltDist_zero {u : ℕ → X} {x y : X}
    (hx : Tendsto (fun n ↦ feltDist (u n) x) atTop (𝓝 0))
    (hy : Tendsto (fun n ↦ feltDist (u n) y) atTop (𝓝 0)) :
    x = y := by
  have hxy : feltDist x y = 0 :=
    tendsto_nhds_unique (tendsto_feltDist_right_of_tendsto_zero hx y) hy
  exact eq_of_feltDist_eq_zero hxy

namespace FeltMetricSpace

/-- The open felt-metric ball `{y : X | feltDist x y < r}` centered at `x` of radius `r`. -/
@[expose]
def ball (x : X) (r : ℝ) : Set X :=
  {y | feltDist x y < r}

/-- Membership characterization for `FeltMetricSpace.ball`. -/
@[simp, grind =]
lemma mem_ball {x y : X} {r : ℝ} : y ∈ ball x r ↔ feltDist x y < r :=
  Iff.rfl

end FeltMetricSpace

end Basic

/-- The topology on a felt metric space generated by open balls `{y | feltDist x y < r}`
(`r > 0`). -/
@[expose, instance_reducible]
def FeltMetricSpace.ballTopologicalSpace (X : Type*) [FeltMetricSpace X] : TopologicalSpace X :=
  TopologicalSpace.generateFrom {B | ∃ x r, 0 < r ∧ B = FeltMetricSpace.ball x r}

section Basic

variable {X : Type*} [FeltMetricSpace X]

namespace FeltMetricSpace

/-- Every open felt-metric ball `ball x r` (`0 < r`) is open in `ballTopologicalSpace X`. -/
lemma isOpen_ball (x : X) {r : ℝ} (hr : 0 < r) :
    @IsOpen X (ballTopologicalSpace X) (ball x r) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, r, hr, rfl⟩

/-- If `feltDist (u n) x → 0`, then `u n → x` in the open-ball topology `ballTopologicalSpace X`. -/
theorem tendsto_nhds_ballTopologicalSpace_of_tendsto_feltDist_zero {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ feltDist (u n) x) atTop (𝓝 0)) :
    Tendsto u atTop (@nhds X (ballTopologicalSpace X) x) := by
  rw [Filter.tendsto_def]
  intro V hV
  obtain ⟨U, hUV, hU, hxU⟩ := (@_root_.mem_nhds_iff X (ballTopologicalSpace X) x V).mp hV
  have hgen := @TopologicalSpace.isTopologicalBasis_of_subbasis X (ballTopologicalSpace X)
    {B | ∃ z r, 0 < r ∧ B = ball z r} rfl
  obtain ⟨S, ⟨F, ⟨hFfin, hFsub⟩, rfl⟩, hxS, hSU⟩ :=
    (TopologicalSpace.IsTopologicalBasis.isOpen_iff (t := ballTopologicalSpace X) hgen).mp
      hU x hxU
  have hB : ∀ B ∈ F, ∀ᶠ n in atTop, u n ∈ B := by
    intro B hBF
    obtain ⟨z, r, _, rfl⟩ := hFsub hBF
    have hzx : feltDist z x < r := Set.mem_sInter.mp hxS (ball z r) hBF
    have hε : 0 < r - feltDist z x := sub_pos.mpr hzx
    obtain ⟨δ, hδ, hunif⟩ := @feltDist_uniform_cont X _ (r - feltDist z x) hε
    rw [Metric.tendsto_atTop] at hu
    obtain ⟨N, hN⟩ := hu δ hδ
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : feltDist (u n) x < δ := by
      simpa [dist_feltDist_zero] using hN n hn
    have hdiff := abs_lt.mp (hunif z x (u n) hlt)
    rw [mem_ball, feltDist_comm]
    linarith [feltDist_comm z x]
  exact (hFfin.eventually_all.mpr hB).mono fun n hn ↦ hUV (hSU hn)

end FeltMetricSpace

/-- A sequence `u : ℕ → X` in a felt metric space is *$0$-Cauchy* if
`lim_{m,n → ∞} feltDist (u n) (u m) = 0`. -/
@[expose]
def IsZeroCauchySeq (u : ℕ → X) : Prop :=
  Tendsto (fun q : ℕ × ℕ ↦ feltDist (u q.1) (u q.2)) (atTop ×ˢ atTop) (𝓝 0)

/-- Explicit equational unfolding of `Metric.IsZeroCauchySeq`. -/
lemma isZeroCauchySeq_def (u : ℕ → X) :
    IsZeroCauchySeq u =
      Tendsto (fun q : ℕ × ℕ ↦ feltDist (u q.1) (u q.2)) (atTop ×ˢ atTop) (𝓝 0) :=
  rfl

/-- Epsilon-N characterization of `Metric.IsZeroCauchySeq`. -/
lemma isZeroCauchySeq_iff {u : ℕ → X} :
    IsZeroCauchySeq u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, feltDist (u n) (u m) < ε := by
  rw [IsZeroCauchySeq, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have hev := h ε hε
    rw [eventually_prod_iff] at hev
    obtain ⟨p, hp, q, hq, hpq⟩ := hev
    rw [eventually_atTop] at hp hq
    obtain ⟨N₁, hN₁⟩ := hp
    obtain ⟨N₂, hN₂⟩ := hq
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hlt := hpq (hN₁ n (le_trans (le_max_left N₁ N₂) hn))
      (hN₂ m (le_trans (le_max_right N₁ N₂) hm))
    simpa [dist_feltDist_zero] using hlt
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    rw [eventually_prod_iff]
    refine ⟨fun n ↦ N ≤ n, eventually_ge_atTop N, fun m ↦ N ≤ m, eventually_ge_atTop N, ?_⟩
    intro n hn m hm
    rw [dist_feltDist_zero]
    exact hN m hm n hn

end Basic

/-- A felt metric space `(X, feltDist)` is *$0$-complete* if every $0$-Cauchy sequence in `X` has a
limit at felt distance zero (Pasicki, *Topology Appl.* 282 (2020), Definition 6.1). -/
class ZeroCompleteSpace (X : Type*) [FeltMetricSpace X] : Prop where
  /-- Every $0$-Cauchy sequence converges to some point at felt distance zero. -/
  zeroComplete :
    ∀ u : ℕ → X, IsZeroCauchySeq u → ∃ x : X, Tendsto (fun n ↦ feltDist (u n) x) atTop (𝓝 0)

section ZeroCompleteAndContinuous

variable {X : Type*} [FeltMetricSpace X]

/-- Characterization of `Metric.ZeroCompleteSpace`. -/
lemma zeroCompleteSpace_iff :
    ZeroCompleteSpace X ↔
      ∀ u : ℕ → X, IsZeroCauchySeq u → ∃ x : X, Tendsto (fun n ↦ feltDist (u n) x) atTop (𝓝 0) :=
  ⟨fun h ↦ h.zeroComplete, fun h ↦ ⟨h⟩⟩

section ZeroContinuous

variable {Y : Type*} [FeltMetricSpace Y]

/-- A map `f : X → Y` between felt metric spaces is *$0$-continuous at `x : X`* if
`feltDist (u n) x → 0` implies `feltDist (f (u n)) (f x) → 0` for every sequence `u : ℕ → X`. -/
@[expose]
def ZeroContinuousAt (f : X → Y) (x : X) : Prop :=
  ∀ u : ℕ → X, Tendsto (fun n ↦ feltDist (u n) x) atTop (𝓝 0) →
    Tendsto (fun n ↦ feltDist (f (u n)) (f x)) atTop (𝓝 0)

/-- Explicit equational unfolding of `Metric.ZeroContinuousAt`. -/
lemma zeroContinuousAt_def (f : X → Y) (x : X) :
    ZeroContinuousAt f x =
      ∀ u : ℕ → X, Tendsto (fun n ↦ feltDist (u n) x) atTop (𝓝 0) →
        Tendsto (fun n ↦ feltDist (f (u n)) (f x)) atTop (𝓝 0) :=
  rfl

/-- Characterization of `Metric.ZeroContinuousAt`. -/
lemma zeroContinuousAt_iff {f : X → Y} {x : X} :
    ZeroContinuousAt f x ↔
      ∀ u : ℕ → X, Tendsto (fun n ↦ feltDist (u n) x) atTop (𝓝 0) →
        Tendsto (fun n ↦ feltDist (f (u n)) (f x)) atTop (𝓝 0) :=
  Iff.rfl

/-- A map `f : X → Y` between felt metric spaces is *$0$-continuous* if it is $0$-continuous at
every point `x : X`. -/
@[expose]
def ZeroContinuous (f : X → Y) : Prop :=
  ∀ x : X, ZeroContinuousAt f x

/-- Explicit equational unfolding of `Metric.ZeroContinuous`. -/
lemma zeroContinuous_def (f : X → Y) :
    ZeroContinuous f = ∀ x : X, ZeroContinuousAt f x :=
  rfl

/-- Characterization of `Metric.ZeroContinuous`. -/
lemma zeroContinuous_iff {f : X → Y} :
    ZeroContinuous f ↔ ∀ x : X, ZeroContinuousAt f x :=
  Iff.rfl

end ZeroContinuous

end ZeroCompleteAndContinuous

section BridgeAndWitness

/-- Every `MetricSpace X` canonically induces a `FeltMetricSpace X` with `feltDist = dist`. -/
@[expose, instance_reducible]
def feltMetricSpaceOfMetricSpace (X : Type*) [MetricSpace X] : FeltMetricSpace X where
  feltDist := dist
  feltDist_nonneg _ _ := dist_nonneg
  eq_of_feltDist_eq_zero := dist_eq_zero.mp
  feltDist_symm := dist_comm
  feltDist_uniform_cont ε hε := ⟨ε, hε, fun x y z hzy ↦
    lt_of_le_of_lt (abs_dist_sub_le z y x) hzy⟩

/-- Every complete metric space is $0$-complete with respect to `feltMetricSpaceOfMetricSpace`. -/
theorem zeroCompleteSpace_of_metricSpace (X : Type*) [MetricSpace X] [CompleteSpace X] :
    @ZeroCompleteSpace X (feltMetricSpaceOfMetricSpace X) := by
  let _inst : FeltMetricSpace X := feltMetricSpaceOfMetricSpace X
  rw [zeroCompleteSpace_iff]
  intro u hu
  rw [isZeroCauchySeq_iff] at hu
  have hcauchy : CauchySeq u := by
    rw [_root_.cauchySeq_iff]
    intro s hs
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hs
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ hsub (hN n hn m hm)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hx
  exact hx

/-- If `f : X → Y` between metric spaces is continuous at `x`, then `f` is $0$-continuous at `x`
with respect to `feltMetricSpaceOfMetricSpace`. -/
theorem zeroContinuousAt_of_metricSpace {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {x : X} (hf : ContinuousAt f x) :
    @ZeroContinuousAt X (feltMetricSpaceOfMetricSpace X)
      Y (feltMetricSpaceOfMetricSpace Y) f x := by
  let _instX : FeltMetricSpace X := feltMetricSpaceOfMetricSpace X
  let _instY : FeltMetricSpace Y := feltMetricSpaceOfMetricSpace Y
  intro u hu
  have hu' : Tendsto u atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hu
  exact tendsto_iff_dist_tendsto_zero.mp (hf.tendsto.comp hu')

/-- Concrete non-metric felt metric on `ℝ` defined by `p x y = |x - y| + |x| + |y|`, satisfying
`p 1 1 = 2 ≠ 0`. -/
@[expose, instance_reducible]
def shiftedAbsFeltMetricSpace : FeltMetricSpace ℝ where
  feltDist x y := |x - y| + |x| + |y|
  feltDist_nonneg x y := by positivity
  eq_of_feltDist_eq_zero {x y} h := by
    have hx : |x| = 0 :=
      le_antisymm (by linarith [abs_nonneg (x - y), abs_nonneg y]) (abs_nonneg x)
    have hy : |y| = 0 :=
      le_antisymm (by linarith [abs_nonneg (x - y), abs_nonneg x]) (abs_nonneg y)
    rw [abs_eq_zero.mp hx, abs_eq_zero.mp hy]
  feltDist_symm x y := by
    rw [abs_sub_comm]
    ring
  feltDist_uniform_cont ε hε := by
    refine ⟨ε / 2, half_pos hε, fun x y z hzy ↦ ?_⟩
    have h1 : |(|z - x| - |y - x|)| ≤ |z - y| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hsub := abs_sub_abs_le_abs_sub (y - x) (z - x)
        rw [sub_sub_sub_cancel_right, abs_sub_comm y z] at hsub
        linarith
      · have hsub := abs_sub_abs_le_abs_sub (z - x) (y - x)
        rw [sub_sub_sub_cancel_right] at hsub
        exact hsub
    have h2 : |(|z| - |y|)| ≤ |z - y| := by
      refine abs_le.mpr ⟨?_, abs_sub_abs_le_abs_sub z y⟩
      have hsub := abs_sub_abs_le_abs_sub y z
      rw [abs_sub_comm y z] at hsub
      linarith
    have h3 : |z - y| ≤ |z - y| + |z| + |y| := by
      linarith [abs_nonneg z, abs_nonneg y]
    have habs : |(|z - x| + |z| + |x|) - (|y - x| + |y| + |x|)| ≤ 2 * |z - y| := by
      have heq : (|z - x| + |z| + |x|) - (|y - x| + |y| + |x|) =
          (|z - x| - |y - x|) + (|z| - |y|) := by ring
      rw [heq]
      linarith [abs_add_le (|z - x| - |y - x|) (|z| - |y|)]
    linarith

/-- `shiftedAbsFeltMetricSpace` has self-distance `2` at `(1, 1)`. -/
theorem shiftedAbsFeltMetricSpace_feltDist_one_one :
    shiftedAbsFeltMetricSpace.feltDist 1 1 = 2 := by
  change |(1 : ℝ) - 1| + |(1 : ℝ)| + |(1 : ℝ)| = 2
  rw [sub_self, abs_zero, abs_one]
  ring

/-- `shiftedAbsFeltMetricSpace` has non-vanishing self-distance at `(1, 1)`. -/
theorem shiftedAbsFeltMetricSpace_feltDist_one_one_ne_zero :
    shiftedAbsFeltMetricSpace.feltDist 1 1 ≠ 0 := by
  rw [shiftedAbsFeltMetricSpace_feltDist_one_one]
  intro h
  linarith

/-- `(ℝ, shiftedAbsFeltMetricSpace)` is $0$-complete. -/
theorem zeroCompleteSpace_shiftedAbsFeltMetricSpace :
    @ZeroCompleteSpace ℝ shiftedAbsFeltMetricSpace := by
  let _inst : FeltMetricSpace ℝ := shiftedAbsFeltMetricSpace
  rw [zeroCompleteSpace_iff]
  intro u hu
  rw [isZeroCauchySeq_iff] at hu
  refine ⟨0, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : |u n - u n| + |u n| + |u n| < ε := hN n hn n hn
  rw [dist_feltDist_zero]
  change |u n - 0| + |u n| + |0| < ε
  simp only [sub_self, sub_zero, abs_zero, zero_add, add_zero] at hnn ⊢
  linarith

end BridgeAndWitness

end Metric
