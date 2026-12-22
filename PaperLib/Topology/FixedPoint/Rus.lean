/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.Maia

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rus's Two-Metric Fixed-Point Theorem

This module formalizes Rus's two-metric fixed-point theorem (`FixedPoint.IsRusContraction`, 1977),
quantitative Picard orbit convergence and a priori / a posteriori error estimates, the embedding of
Maia two-metric contractions into Rus contractions, and an incomplete-metric separating example
that is neither a Banach contraction nor a Maia contraction. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `FixedPoint.IsRusContraction`: Rus two-metric contraction predicate pairing a complete ambient
  metric $d$ with an auxiliary contractive metric $\rho$ via $d(Tx, Ty) \le \xi \, \rho(x, y)$ and
  $\rho(Tx, Ty) \le \nu \, \rho(x, y)$.
- `FixedPoint.IsRusContraction.fixedPoint`: distinguished unique fixed point of a Rus two-metric
  contraction on a nonempty complete metric space $(X, d)$.
- `FixedPoint.rusEmbed`, `FixedPoint.rusBrokenMetric`: scaled piecewise-affine embedding and
  incomplete auxiliary metric $\rho_R = \frac{1}{2} \rho$ on $\mathbb{R}$.

## Main results

- `FixedPoint.IsRusContraction.of_isMaiaContraction`,
  `FixedPoint.IsRusContraction.of_contractingWith`: bridges from Maia contractions and Mathlib
  `ContractingWith` contractions in $(X, \rho)$ to `FixedPoint.IsRusContraction`.
- `FixedPoint.IsRusContraction.existsUnique_fixedPt`,
  `FixedPoint.existsUnique_fixedPt_of_dist_le_mul_metric`,
  `FixedPoint.IsRusContraction.fixedPoints_eq_singleton`: Rus's two-metric fixed-point theorem.
- `FixedPoint.IsRusContraction.dist_iterate_succ_le_pow_mul`,
  `FixedPoint.IsRusContraction.tendsto_iterate`,
  `FixedPoint.IsRusContraction.apriori_dist_iterate_succ_le`,
  `FixedPoint.IsRusContraction.aposteriori_dist_iterate_succ_le`: Picard orbit convergence and
  quantitative a priori and a posteriori error estimates in $(X, d)$.
- `FixedPoint.not_completeSpace_rusBrokenMetric`, `FixedPoint.not_dist_le_rusBrokenMetric`,
  `FixedPoint.isRusContraction_maiaWitnessMap_rusBrokenMetric`,
  `FixedPoint.not_isMaiaContraction_maiaWitnessMap_rusBrokenMetric`,
  `FixedPoint.exists_nontrivial_isRusContraction_not_maia`,
  `FixedPoint.not_isRusContraction_id`, `FixedPoint.exists_not_isRusContraction`:
  incomplete-metric example separating Rus contractions from Banach and Maia contractions,
  together with a non-example.

## References

- I. A. Rus, *On a fixed point theorem of Maia* (1977), Studia Universitatis Babeș-Bolyai
  Mathematica **22**(1), 40–42.
- I. A. Rus, *Picard operators and applications* (2003), Scientiae Mathematicae Japonicae
  **58**(1), 191–219.
- M. G. Maia, *Un'osservazione sulle contrazioni metriche* (1968), Rendiconti del Seminario
  Matematico della Università di Padova **40**, 139–143.
- V. Berinde, *Iterative Approximation of Fixed Points* (2007), Springer, ISBN 9783540722335,
  doi:10.1007/978-3-540-72234-2, Zbl 1165.47047.
- R. P. Agarwal, M. Meehan, and D. O'Regan, *Fixed Point Theory and Applications* (2001),
  Cambridge University Press, ISBN 9780521802505, doi:10.1017/cbo9780511543005.
* Nourredine Houari, Faouzi Haddouchi, *Solvability of a sixth-order boundary value problem with
  multi-point and multi-term integral boundary conditions*, arXiv:2311.02755 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace FixedPoint

open Set Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ is a *Rus two-metric contraction* with respect to a complete
ambient metric $d$, an auxiliary metric $\rho$, coupling constant $\xi \ge 0$, and contraction
factor $\nu \in [0, 1)$ if $T$ is $d$-continuous, $d(Tx, Ty) \le \xi \, \rho(x, y)$ for all
$x, y \in X$, and $\rho(Tx, Ty) \le \nu \, \rho(x, y)$ for all $x, y \in X$. -/
@[expose]
def IsRusContraction {X : Type*} (md mρ : MetricSpace X) (ξ ν : ℝ) (T : X → X) : Prop :=
  0 ≤ ξ ∧ 0 ≤ ν ∧ ν < 1 ∧
    Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T ∧
    (∀ x y, md.dist (T x) (T y) ≤ ξ * mρ.dist x y) ∧
    ∀ x y, mρ.dist (T x) (T y) ≤ ν * mρ.dist x y

/-- Explicit definition of `IsRusContraction md mρ ξ ν T`. -/
lemma isRusContraction_def {X : Type*} (md mρ : MetricSpace X) (ξ ν : ℝ) (T : X → X) :
    IsRusContraction md mρ ξ ν T =
      (0 ≤ ξ ∧ 0 ≤ ν ∧ ν < 1 ∧
        Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T ∧
        (∀ x y, md.dist (T x) (T y) ≤ ξ * mρ.dist x y) ∧
        ∀ x y, mρ.dist (T x) (T y) ≤ ν * mρ.dist x y) := by
  rfl

/-- Unfolding characterization of `IsRusContraction md mρ ξ ν T`. -/
lemma isRusContraction_iff {X : Type*} {md mρ : MetricSpace X} {ξ ν : ℝ} {T : X → X} :
    IsRusContraction md mρ ξ ν T ↔
      0 ≤ ξ ∧ 0 ≤ ν ∧ ν < 1 ∧
        Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T ∧
        (∀ x y, md.dist (T x) (T y) ≤ ξ * mρ.dist x y) ∧
        ∀ x y, mρ.dist (T x) (T y) ≤ ν * mρ.dist x y :=
  Iff.rfl

/-- Every Maia two-metric contraction with constant $c \in [0, 1)$ is a Rus two-metric contraction
with coupling constant $\xi = c$ and contraction factor $\nu = c$. -/
theorem IsRusContraction.of_isMaiaContraction {X : Type*} {md mρ : MetricSpace X} {c : ℝ}
    {T : X → X} (h : IsMaiaContraction md mρ c T) : IsRusContraction md mρ c c T :=
  ⟨h.1, h.1, h.2.1, h.2.2.2.1, fun x y ↦ (h.2.2.1 (T x) (T y)).trans (h.2.2.2.2 x y), h.2.2.2.2⟩

namespace IsRusContraction

variable {X : Type*} {md mρ : MetricSpace X} {ξ ν : ℝ} {T : X → X}

/-- Bridge from a `ContractingWith` hypothesis in $(X, \rho)$ with a coupling inequality
$d(Tx, Ty) \le \xi \, \rho(x, y)$ to `IsRusContraction`. -/
theorem of_contractingWith {K : ℝ≥0} (hξ : 0 ≤ ξ)
    (hcont :
      Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T)
    (hdle : ∀ x y, md.dist (T x) (T y) ≤ ξ * mρ.dist x y)
    (hK : @ContractingWith X mρ.toEMetricSpace K T) : IsRusContraction md mρ ξ K T := by
  let : MetricSpace X := mρ
  exact ⟨hξ, K.coe_nonneg, NNReal.coe_lt_one.mpr hK.1, hcont, hdle, hK.dist_le_mul⟩

/-- At most one fixed point exists for a Rus two-metric contraction. -/
theorem eq_of_isFixedPt (h : IsRusContraction md mρ ξ ν T) {p q : X} (hp : IsFixedPt T p)
    (hq : IsFixedPt T q) : p = q :=
  eq_of_isFixedPt_of_metric_contraction mρ h.2.2.1 h.2.2.2.2.2 hp hq

/-- Geometric iterate contraction $\rho(T^{[n]} x, T^{[n]} y) \le \nu^n \rho(x, y)$ in $\rho$. -/
theorem metric_dist_iterate_le (h : IsRusContraction md mρ ξ ν T) (x y : X) (n : ℕ) :
    mρ.dist (T^[n] x) (T^[n] y) ≤ ν ^ n * mρ.dist x y := by
  induction n with
  | zero => simp only [iterate_zero, id_eq, pow_zero, one_mul, le_rfl]
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (h.2.2.2.2.2 _ _).trans (mul_le_mul_of_nonneg_left ih h.2.1)

private lemma dist_iterate_succ_le_step (h : IsRusContraction md mρ ξ ν T) (x₀ : X) (k : ℕ) :
    md.dist (T^[k + 1] x₀) (T^[k + 2] x₀) ≤ ξ * mρ.dist (T^[k] x₀) (T^[k + 1] x₀) := by
  simpa only [iterate_succ_apply'] using h.2.2.2.2.1 (T^[k] x₀) (T^[k + 1] x₀)

private lemma step_decay_iterate (h : IsRusContraction md mρ ξ ν T) (x₀ : X) (k : ℕ) :
    ξ * mρ.dist (T^[k + 1] x₀) (T^[k + 2] x₀) ≤
      ν * (ξ * mρ.dist (T^[k] x₀) (T^[k + 1] x₀)) := by
  calc ξ * mρ.dist (T^[k + 1] x₀) (T^[k + 2] x₀)
      ≤ ξ * (ν * mρ.dist (T^[k] x₀) (T^[k + 1] x₀)) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [iterate_succ_apply'] using h.2.2.2.2.2 (T^[k] x₀) (T^[k + 1] x₀)) h.1
    _ = ν * (ξ * mρ.dist (T^[k] x₀) (T^[k + 1] x₀)) := by ring

/-- Every shifted Picard orbit $(T^{[k+1]} x_0)_{k \ge 0}$ of a Rus two-metric contraction is a
Cauchy sequence in $(X, d)$. -/
theorem cauchySeq_iterate_succ (h : IsRusContraction md mρ ξ ν T) (x₀ : X) :
    @CauchySeq X ℕ md.toUniformSpace inferInstance (fun k ↦ T^[k + 1] x₀) := by
  let : MetricSpace X := md
  exact cauchySeq_of_step_decay h.2.1 h.2.2.1
    (s := fun k ↦ ξ * mρ.dist (T^[k] x₀) (T^[k + 1] x₀))
    (h.dist_iterate_succ_le_step x₀) (h.step_decay_iterate x₀)

/-- Every Picard orbit $(T^{[n]} x_0)_{n \ge 0}$ of a Rus two-metric contraction is a Cauchy
sequence in $(X, d)$. -/
theorem cauchySeq_iterate (h : IsRusContraction md mρ ξ ν T) (x₀ : X) :
    @CauchySeq X ℕ md.toUniformSpace inferInstance (fun n ↦ T^[n] x₀) := by
  let : MetricSpace X := md
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (h.cauchySeq_iterate_succ x₀) ε hε
  refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le' hm with ⟨m', rfl⟩
  rcases Nat.exists_eq_add_of_le' hn with ⟨n', rfl⟩
  simpa only [Nat.add_assoc] using
    hN (m' + N) (Nat.le_add_left N m') (n' + N) (Nat.le_add_left N n')

/-- Rus's two-metric fixed-point theorem: if $(X, d)$ is a nonempty complete metric space, $\rho$
is an auxiliary metric on $X$, $T : X \to X$ is $d$-continuous, $d(Tx, Ty) \le \xi \, \rho(x, y)$
with $\xi \ge 0$, and $\rho(Tx, Ty) \le \nu \, \rho(x, y)$ with $\nu \in [0, 1)$, then $T$ admits
a unique fixed point in $X$. -/
theorem existsUnique_fixedPt [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : ∃! p : X, IsFixedPt T p := by
  let : MetricSpace X := md
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  have hcont : Continuous T := h.2.2.2.1
  have hfp : IsFixedPt T p := isFixedPt_of_tendsto_iterate hp hcont.continuousAt
  exact ⟨p, hfp, fun q hq ↦ h.eq_of_isFixedPt hq hfp⟩

/-- Distinguished unique fixed point of a Rus two-metric contraction on $(X, d)$. -/
@[expose]
noncomputable def fixedPoint [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : X :=
  (h.existsUnique_fixedPt hcomp).choose

/-- Explicit definition of `IsRusContraction.fixedPoint`. -/
lemma fixedPoint_def [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) :
    h.fixedPoint hcomp = (h.existsUnique_fixedPt hcomp).choose := by
  rfl

/-- `IsRusContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : IsFixedPt T (h.fixedPoint hcomp) :=
  (h.existsUnique_fixedPt hcomp).choose_spec.1

/-- Applying $T$ to `IsRusContraction.fixedPoint` returns `IsRusContraction.fixedPoint`. -/
theorem apply_fixedPoint [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : T (h.fixedPoint hcomp) = h.fixedPoint hcomp :=
  h.isFixedPt_fixedPoint hcomp

/-- Uniqueness characterization of `IsRusContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) {q : X} (hq : IsFixedPt T q) :
    q = h.fixedPoint hcomp :=
  (h.existsUnique_fixedPt hcomp).choose_spec.2 q hq

/-- The fixed-point set of a Rus two-metric contraction is the singleton of
`IsRusContraction.fixedPoint`. -/
theorem fixedPoints_eq_singleton [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : fixedPoints T = {h.fixedPoint hcomp} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hcomp hq,
      fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint hcomp⟩

/-- Geometric bound $d(T^{[n+1]}(x_0), p) \le \xi \nu^n \rho(x_0, p)$ for a Rus two-metric
contraction. -/
theorem dist_iterate_succ_le_pow_mul [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) (n : ℕ) :
    md.dist (T^[n + 1] x₀) (h.fixedPoint hcomp) ≤
      ξ * ν ^ n * mρ.dist x₀ (h.fixedPoint hcomp) := by
  calc md.dist (T^[n + 1] x₀) (h.fixedPoint hcomp)
      = md.dist (T (T^[n] x₀)) (T (T^[n] (h.fixedPoint hcomp))) := by
        rw [IsFixedPt.iterate (h.isFixedPt_fixedPoint hcomp) n,
          h.apply_fixedPoint hcomp, iterate_succ_apply']
    _ ≤ ξ * mρ.dist (T^[n] x₀) (T^[n] (h.fixedPoint hcomp)) := h.2.2.2.2.1 _ _
    _ ≤ ξ * (ν ^ n * mρ.dist x₀ (h.fixedPoint hcomp)) :=
        mul_le_mul_of_nonneg_left (h.metric_dist_iterate_le x₀ (h.fixedPoint hcomp) n) h.1
    _ = ξ * ν ^ n * mρ.dist x₀ (h.fixedPoint hcomp) := by ring

/-- Every Picard orbit $T^{[n]}(x_0)$ converges in $(X, d)$ to `IsRusContraction.fixedPoint`. -/
theorem tendsto_iterate [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop
      (@nhds X md.toUniformSpace.toTopologicalSpace (h.fixedPoint hcomp)) := by
  let : MetricSpace X := md
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ ξ * ν ^ n * mρ.dist x₀ (h.fixedPoint hcomp))
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
  · simpa only [Nat.add_comm] using h.dist_iterate_succ_le_pow_mul hcomp x₀ n
  · have hlim : Tendsto (fun n ↦ ξ * (ν ^ n * mρ.dist x₀ (h.fixedPoint hcomp))) atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h.2.1 h.2.2.1).mul_const _).const_mul ξ
    simpa only [mul_assoc] using hlim

private lemma tendsto_iterate_succ [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) :
    Tendsto (fun k ↦ T^[k + 1] x₀) atTop
      (@nhds X md.toUniformSpace.toTopologicalSpace (h.fixedPoint hcomp)) :=
  (tendsto_add_atTop_iff_nat 1).mpr (h.tendsto_iterate hcomp x₀)

/-- A priori error bound $d(T^{[n+1]}(x_0), p) \le \frac{\xi \nu^n}{1 - \nu} \rho(x_0, Tx_0)$. -/
theorem apriori_dist_iterate_succ_le [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) (n : ℕ) :
    md.dist (T^[n + 1] x₀) (h.fixedPoint hcomp) ≤
      ξ * ν ^ n / (1 - ν) * mρ.dist x₀ (T x₀) := by
  let : MetricSpace X := md
  have hle := apriori_dist_le_of_step_decay h.2.1 h.2.2.1
    (s := fun k ↦ ξ * mρ.dist (T^[k] x₀) (T^[k + 1] x₀))
    (h.dist_iterate_succ_le_step x₀) (h.step_decay_iterate x₀)
    (h.tendsto_iterate_succ hcomp x₀) n
  calc md.dist (T^[n + 1] x₀) (h.fixedPoint hcomp)
      ≤ ν ^ n / (1 - ν) * (ξ * mρ.dist (T^[0] x₀) (T^[1] x₀)) := hle
    _ = ξ * ν ^ n / (1 - ν) * mρ.dist x₀ (T x₀) := by
      simp only [iterate_zero, id_eq, iterate_one]; ring

/-- A posteriori error bound
$d(T^{[n+1]}(x_0), p) \le \frac{\xi}{1 - \nu} \rho(T^{[n]}(x_0), T^{[n+1]}(x_0))$. -/
theorem aposteriori_dist_iterate_succ_le [Nonempty X] (h : IsRusContraction md mρ ξ ν T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) (n : ℕ) :
    md.dist (T^[n + 1] x₀) (h.fixedPoint hcomp) ≤
      ξ / (1 - ν) * mρ.dist (T^[n] x₀) (T^[n + 1] x₀) := by
  let : MetricSpace X := md
  have hle := dist_le_div_one_sub_of_step_decay h.2.1 h.2.2.1
    (s := fun k ↦ ξ * mρ.dist (T^[k] x₀) (T^[k + 1] x₀))
    (h.dist_iterate_succ_le_step x₀) (h.step_decay_iterate x₀)
    (h.tendsto_iterate_succ hcomp x₀) n
  calc md.dist (T^[n + 1] x₀) (h.fixedPoint hcomp)
      ≤ ξ * mρ.dist (T^[n] x₀) (T^[n + 1] x₀) / (1 - ν) := hle
    _ = ξ / (1 - ν) * mρ.dist (T^[n] x₀) (T^[n + 1] x₀) := by ring

end IsRusContraction

/-- Standalone formulation of Rus's two-metric fixed-point theorem with unbundled hypotheses. -/
theorem existsUnique_fixedPt_of_dist_le_mul_metric {X : Type*} [Nonempty X] (md mρ : MetricSpace X)
    (hcomp : @CompleteSpace X md.toUniformSpace) {ξ ν : ℝ} {T : X → X} (hξ : 0 ≤ ξ)
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hcont :
      Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T)
    (hdle : ∀ x y, md.dist (T x) (T y) ≤ ξ * mρ.dist x y)
    (hT : ∀ x y, mρ.dist (T x) (T y) ≤ ν * mρ.dist x y) : ∃! p : X, IsFixedPt T p :=
  IsRusContraction.existsUnique_fixedPt (md := md) (mρ := mρ)
    ⟨hξ, hν₀, hν₁, hcont, hdle, hT⟩ hcomp

/-- Scaled piecewise-affine embedding $g(x) = \frac{1}{2} f(x)$ on $\mathbb{R}$, where $f$ is
`maiaEmbed`. -/
@[expose]
noncomputable def rusEmbed (x : ℝ) : ℝ := (1 / 2 : ℝ) * maiaEmbed x

/-- Explicit unfolding formula for `rusEmbed`. -/
lemma rusEmbed_def : rusEmbed = fun x : ℝ ↦ (1 / 2 : ℝ) * maiaEmbed x := by rfl

/-- Evaluation formula for `rusEmbed x`. -/
@[simp, grind =]
lemma rusEmbed_apply (x : ℝ) : rusEmbed x = (1 / 2 : ℝ) * maiaEmbed x := by rfl

/-- The scaled piecewise embedding `rusEmbed` is injective on $\mathbb{R}$. -/
lemma rusEmbed_injective : Injective rusEmbed :=
  fun x y hxy ↦ maiaEmbed_injective (by linarith [rusEmbed_apply x, rusEmbed_apply y])

/-- Incomplete metric $\rho_R(x, y) = \frac{1}{2} \rho(x, y)$ on $\mathbb{R}$ induced by
`rusEmbed`, which does not dominate the Euclidean metric on $\mathbb{R}$. -/
@[expose, instance_reducible]
noncomputable def rusBrokenMetric : MetricSpace ℝ :=
  MetricSpace.induced rusEmbed rusEmbed_injective inferInstance

/-- Explicit definition of `rusBrokenMetric`. -/
lemma rusBrokenMetric_def :
    rusBrokenMetric = MetricSpace.induced rusEmbed rusEmbed_injective inferInstance := by
  rfl

/-- Distance formula for `rusBrokenMetric` in terms of `maiaBrokenMetric`. -/
@[simp, grind =]
lemma rusBrokenMetric_dist (x y : ℝ) :
    rusBrokenMetric.dist x y = (1 / 2 : ℝ) * maiaBrokenMetric.dist x y := by
  change |rusEmbed x - rusEmbed y| = (1 / 2 : ℝ) * |maiaEmbed x - maiaEmbed y|
  rw [rusEmbed_apply, rusEmbed_apply, ← mul_sub, abs_mul, abs_of_pos (by norm_num)]

/-- The auxiliary metric space $(\mathbb{R}, \rho_R)$ given by `rusBrokenMetric` is not
complete. -/
theorem not_completeSpace_rusBrokenMetric :
    ¬ @CompleteSpace ℝ rusBrokenMetric.toUniformSpace := by
  intro hcomp
  apply not_completeSpace_maiaBrokenMetric
  refine @Metric.complete_of_cauchySeq_tendsto ℝ maiaBrokenMetric.toPseudoMetricSpace fun u hu ↦ ?_
  have huM := (@Metric.cauchySeq_iff ℝ ℕ maiaBrokenMetric.toPseudoMetricSpace _ _ _).mp hu
  have huR : @CauchySeq ℝ ℕ rusBrokenMetric.toUniformSpace inferInstance u := by
    rw [@Metric.cauchySeq_iff ℝ ℕ rusBrokenMetric.toPseudoMetricSpace _ _ _]
    intro ε hε
    obtain ⟨N, hN⟩ := huM (2 * ε) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [rusBrokenMetric_dist]
    have hmn : maiaBrokenMetric.dist (u m) (u n) < 2 * ε := hN m hm n hn
    linarith
  obtain ⟨y, hy⟩ :=
    @cauchySeq_tendsto_of_complete ℝ ℕ rusBrokenMetric.toUniformSpace _ hcomp u huR
  refine ⟨y, (@Metric.tendsto_atTop ℝ ℕ maiaBrokenMetric.toPseudoMetricSpace _ _ _ _).mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (@Metric.tendsto_atTop ℝ ℕ rusBrokenMetric.toPseudoMetricSpace _ _ _ _).mp hy
      (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : rusBrokenMetric.dist (u n) y < ε / 2 := hN n hn
  rw [rusBrokenMetric_dist] at hlt
  linarith

/-- The Euclidean metric on $\mathbb{R}$ is not dominated by `rusBrokenMetric`. -/
theorem not_dist_le_rusBrokenMetric :
    ¬ ∀ x y : ℝ, dist x y ≤ rusBrokenMetric.dist x y := by
  intro h
  have h01 := h 0 (-1)
  rw [Real.dist_eq, rusBrokenMetric_dist, maiaBrokenMetric_dist,
    maiaEmbed_of_nonpos (by norm_num), maiaEmbed_of_nonpos (by norm_num)] at h01
  norm_num at h01

/-- `maiaWitnessMap` satisfies the hypotheses of Rus's two-metric fixed-point theorem with respect
to `(inferInstance : MetricSpace ℝ)` and `rusBrokenMetric` with $\xi = 2$ and $\nu = 1/2$. -/
theorem isRusContraction_maiaWitnessMap_rusBrokenMetric :
    IsRusContraction (inferInstance : MetricSpace ℝ) rusBrokenMetric 2 (1 / 2) maiaWitnessMap := by
  have hm := isMaiaContraction_maiaWitnessMap
  refine ⟨by norm_num, by norm_num, by norm_num, hm.2.2.2.1, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · calc dist (maiaWitnessMap x) (maiaWitnessMap y)
        ≤ maiaBrokenMetric.dist (maiaWitnessMap x) (maiaWitnessMap y) :=
          hm.2.2.1 (maiaWitnessMap x) (maiaWitnessMap y)
      _ ≤ (1 / 2 : ℝ) * maiaBrokenMetric.dist x y := hm.2.2.2.2 x y
      _ = rusBrokenMetric.dist x y := (rusBrokenMetric_dist x y).symm
      _ ≤ 2 * rusBrokenMetric.dist x y :=
          by linarith [@dist_nonneg ℝ rusBrokenMetric.toPseudoMetricSpace x y]
  · rw [rusBrokenMetric_dist, rusBrokenMetric_dist]
    linarith [hm.2.2.2.2 x y]

/-- `maiaWitnessMap` is not a Maia two-metric contraction with respect to
`(inferInstance : MetricSpace ℝ)` and `rusBrokenMetric` for any constant $c$. -/
theorem not_isMaiaContraction_maiaWitnessMap_rusBrokenMetric (c : ℝ) :
    ¬ IsMaiaContraction (inferInstance : MetricSpace ℝ) rusBrokenMetric c maiaWitnessMap :=
  fun h ↦ not_dist_le_rusBrokenMetric h.2.2.1

/-- There exists a self-mapping on a nontrivial complete metric space that is a Rus two-metric
contraction with respect to an incomplete auxiliary metric, while failing to be either a Maia
two-metric contraction or a Banach contraction (`ContractingWith`). -/
theorem exists_nontrivial_isRusContraction_not_maia :
    ∃ (X : Type) (md mρ : MetricSpace X) (ξ ν : ℝ) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X md.toUniformSpace ∧
        ¬ @CompleteSpace X mρ.toUniformSpace ∧ IsRusContraction md mρ ξ ν T ∧
        (∀ c, ¬ IsMaiaContraction md mρ c T) ∧
        ∀ K : ℝ≥0, ¬ @ContractingWith X md.toEMetricSpace K T :=
  ⟨ℝ, inferInstance, rusBrokenMetric, 2, 1 / 2, maiaWitnessMap, inferInstance, inferInstance,
    not_completeSpace_rusBrokenMetric, isRusContraction_maiaWitnessMap_rusBrokenMetric,
    not_isMaiaContraction_maiaWitnessMap_rusBrokenMetric, not_contractingWith_maiaWitnessMap⟩

/-- The identity map on $\mathbb{R}$ is not a Rus two-metric contraction for any pair of metrics
and constants. -/
theorem not_isRusContraction_id (md mρ : MetricSpace ℝ) (ξ ν : ℝ) :
    ¬ IsRusContraction md mρ ξ ν (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- There exists a self-mapping on $\mathbb{R}$ that fails `IsRusContraction` for every pair of
metrics and constants. -/
theorem exists_not_isRusContraction :
    ∃ T : ℝ → ℝ, ∀ md mρ ξ ν, ¬ IsRusContraction md mρ ξ ν T :=
  ⟨id, not_isRusContraction_id⟩

end FixedPoint
