module

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Partial Metrics and Metric-Like Spaces

This module develops Matthews partial metric spaces (`PaperLib.Metric.IsPartialMetric`) and
Amini-Harandi metric-like spaces (`PaperLib.Metric.IsMetricLike`) over arbitrary carriers
`X : Type*`, together with their open balls, sequential convergence, Cauchy sequences,
completeness, metric-space bridges, Matthews ball-basis topology, and separation counterexamples.

1. **Partial metrics and metric-like spaces**: `PaperLib.Metric.IsPartialMetric`,
   `PaperLib.Metric.IsMetricLike`, the inclusion `PaperLib.Metric.IsPartialMetric.isMetricLike`,
   and `PaperLib.Metric.isPartialMetric_dist` / `PaperLib.Metric.isMetricLike_dist`.
2. **Balls, sequential convergence, Cauchy sequences, and completeness**:
   `PaperLib.Metric.metricLikeBall`, `PaperLib.Metric.MetricLikeConvergesTo`,
   `PaperLib.Metric.IsMetricLikeCauchy`, `PaperLib.Metric.IsMetricLikeComplete`,
   ball-convergence equivalence `PaperLib.Metric.IsMetricLike.convergesTo_iff_ball`, and exact
   agreement with `Tendsto`, `CauchySeq`, and `CompleteSpace` on `MetricSpace`.
3. **Partial-metric topology vs. metric-like ball non-basis**: proof that partial-metric open balls
   form a topological basis (`PaperLib.Metric.IsPartialMetric.isTopologicalBasis_metricLikeBall`)
   whose sequential convergence agrees with `MetricLikeConvergesTo`, contrasted with a 3-point
   metric-like witness (`PaperLib.Metric.finThreeMetricLike`) where open balls fail to form a basis
   and topological convergence in `generateFrom` disagrees with `MetricLikeConvergesTo`.
4. **Canonical real witnesses**: `PaperLib.Metric.maxNonneg` on $[0, \infty)$ and
   `PaperLib.Metric.shiftedAbsMax` ($\max |x - c|\, |y - c|$ on $\mathbb{R}$, $(-\infty, c]$,
   and $[c, \infty)$).

## Main declarations

- `PaperLib.Metric.IsPartialMetric`, `PaperLib.Metric.IsMetricLike`,
  `PaperLib.Metric.IsPartialMetric.isMetricLike`, `PaperLib.Metric.isPartialMetric_dist`,
  `PaperLib.Metric.isMetricLike_dist`.
- `PaperLib.Metric.metricLikeBall`, `PaperLib.Metric.MetricLikeConvergesTo`,
  `PaperLib.Metric.IsMetricLikeCauchy`, `PaperLib.Metric.IsMetricLikeComplete`,
  `PaperLib.Metric.IsMetricLike.convergesTo_iff_ball`,
  `PaperLib.Metric.metricLikeConvergesTo_dist_iff`,
  `PaperLib.Metric.isMetricLikeCauchy_dist_iff`,
  `PaperLib.Metric.isMetricLikeComplete_dist_iff`.
- `PaperLib.Metric.partialMetricTopology`,
  `PaperLib.Metric.IsPartialMetric.isTopologicalBasis_metricLikeBall`,
  `PaperLib.Metric.IsPartialMetric.tendsto_partialMetricTopology_iff`.
- `PaperLib.Metric.maxNonneg`, `PaperLib.Metric.isPartialMetric_maxNonneg`,
  `PaperLib.Metric.exists_lt_self_maxNonneg`, `PaperLib.Metric.shiftedAbsMax`,
  `PaperLib.Metric.isMetricLike_shiftedAbsMax`,
  `PaperLib.Metric.not_isPartialMetric_shiftedAbsMax`,
  `PaperLib.Metric.isPartialMetric_shiftedAbsMax_Iic`,
  `PaperLib.Metric.isPartialMetric_shiftedAbsMax_Ici`,
  `PaperLib.Metric.exists_lt_self_shiftedAbsMax`,
  `PaperLib.Metric.exists_lt_self_shiftedAbsMax_Iic`,
  `PaperLib.Metric.exists_lt_self_shiftedAbsMax_Ici`,
  `PaperLib.Metric.finThreeMetricLike`, `PaperLib.Metric.isMetricLike_finThreeMetricLike`,
  `PaperLib.Metric.not_isTopologicalBasis_metricLikeBall_finThreeMetricLike`,
  `PaperLib.Metric.not_tendsto_generateFrom_of_metricLikeConvergesTo_finThreeMetricLike`.

## References

* A. Hosseini, M. Mohammadzadeh Karizaki, *On the complex valued metric-like spaces*,
  arXiv:2209.06551 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Metric

/-! ### Partial Metrics and Metric-Like Spaces -/

section Definitions

variable {X : Type*}

/-- A function $p : X \times X \to \mathbb{R}$ is a *partial metric* on $X$ (Matthews) if it is
nonnegative, $x = y \iff p(x, x) = p(y, y) = p(x, y)$, self-distances satisfy
$p(x, x) \le p(x, y)$, $p$ is symmetric, and $p(x, z) \le p(x, y) + p(y, z) - p(y, y)$. -/
@[expose]
def IsPartialMetric (p : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧
    (∀ x y, x = y ↔ p x x = p y y ∧ p y y = p x y) ∧
    (∀ x y, p x x ≤ p x y) ∧
    (∀ x y, p x y = p y x) ∧
    ∀ x y z, p x z ≤ p x y + p y z - p y y

/-- Unfolding characterization of `PaperLib.Metric.IsPartialMetric`. -/
@[grind =]
lemma isPartialMetric_iff {p : X → X → ℝ} :
    IsPartialMetric p ↔
      (∀ x y, 0 ≤ p x y) ∧
        (∀ x y, x = y ↔ p x x = p y y ∧ p y y = p x y) ∧
        (∀ x y, p x x ≤ p x y) ∧
        (∀ x y, p x y = p y x) ∧
        ∀ x y z, p x z ≤ p x y + p y z - p y y := Iff.rfl

/-- Nonnegativity of a partial metric. -/
lemma IsPartialMetric.nonneg {p : X → X → ℝ} (hp : IsPartialMetric p) (x y : X) :
    0 ≤ p x y := hp.1 x y

/-- Point separation characterization $x = y \iff p(x, x) = p(y, y) = p(x, y)$. -/
lemma IsPartialMetric.eq_iff {p : X → X → ℝ} (hp : IsPartialMetric p) (x y : X) :
    x = y ↔ p x x = p y y ∧ p y y = p x y := hp.2.1 x y

/-- Equality from identical self-distances and pairwise distance. -/
lemma IsPartialMetric.eq_of_self_eq {p : X → X → ℝ} (hp : IsPartialMetric p) {x y : X}
    (hxx : p x x = p y y) (hyx : p y y = p x y) : x = y :=
  (hp.eq_iff x y).mpr ⟨hxx, hyx⟩

/-- Small self-distance property $p(x, x) \le p(x, y)$. -/
lemma IsPartialMetric.self_le {p : X → X → ℝ} (hp : IsPartialMetric p) (x y : X) :
    p x x ≤ p x y := hp.2.2.1 x y

/-- Symmetry of a partial metric. -/
lemma IsPartialMetric.symm {p : X → X → ℝ} (hp : IsPartialMetric p) (x y : X) :
    p x y = p y x := hp.2.2.2.1 x y

/-- Small self-distance property $p(y, y) \le p(x, y)$ on the second argument. -/
lemma IsPartialMetric.self_le_right {p : X → X → ℝ} (hp : IsPartialMetric p) (x y : X) :
    p y y ≤ p x y := by
  rw [hp.symm x y]
  exact hp.self_le y x

/-- Modified triangle inequality $p(x, z) \le p(x, y) + p(y, z) - p(y, y)$ for a partial metric. -/
lemma IsPartialMetric.triangle {p : X → X → ℝ} (hp : IsPartialMetric p) (x y z : X) :
    p x z ≤ p x y + p y z - p y y := hp.2.2.2.2 x y z

/-- If $p(x, y) = 0$ in a partial metric space, then $p(x, x) = 0$. -/
lemma IsPartialMetric.self_eq_zero_of_eq_zero {p : X → X → ℝ} (hp : IsPartialMetric p) {x y : X}
    (hxy : p x y = 0) : p x x = 0 :=
  le_antisymm ((hp.self_le x y).trans_eq hxy) (hp.nonneg x x)

/-- If $p(x, y) = 0$ in a partial metric space, then $x = y$. -/
lemma IsPartialMetric.eq_of_eq_zero {p : X → X → ℝ} (hp : IsPartialMetric p) {x y : X}
    (hxy : p x y = 0) : x = y := by
  have hx0 : p x x = 0 := hp.self_eq_zero_of_eq_zero hxy
  have hy0 : p y y = 0 := hp.self_eq_zero_of_eq_zero (by rw [hp.symm y x, hxy])
  exact hp.eq_of_self_eq (hx0.trans hy0.symm) (hy0.trans hxy.symm)

/-- A function $d : X \times X \to \mathbb{R}$ is a *metric-like* on $X$ (Amini-Harandi) if it is
nonnegative, $d(x, y) = 0 \implies x = y$, $d$ is symmetric, and $d(x, y) \le d(x, z) + d(z, y)$. -/
@[expose]
def IsMetricLike (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧
    (∀ x y, d x y = 0 → x = y) ∧
    (∀ x y, d x y = d y x) ∧
    ∀ x y z, d x y ≤ d x z + d z y

/-- Unfolding characterization of `PaperLib.Metric.IsMetricLike`. -/
@[grind =]
lemma isMetricLike_iff {d : X → X → ℝ} :
    IsMetricLike d ↔
      (∀ x y, 0 ≤ d x y) ∧
        (∀ x y, d x y = 0 → x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y z, d x y ≤ d x z + d z y := Iff.rfl

/-- Nonnegativity of a metric-like function. -/
lemma IsMetricLike.nonneg {d : X → X → ℝ} (hd : IsMetricLike d) (x y : X) :
    0 ≤ d x y := hd.1 x y

/-- Point separation $d(x, y) = 0 \implies x = y$ for a metric-like function. -/
lemma IsMetricLike.eq_of_eq_zero {d : X → X → ℝ} (hd : IsMetricLike d) {x y : X}
    (hxy : d x y = 0) : x = y := hd.2.1 x y hxy

/-- Symmetry of a metric-like function. -/
lemma IsMetricLike.symm {d : X → X → ℝ} (hd : IsMetricLike d) (x y : X) :
    d x y = d y x := hd.2.2.1 x y

/-- Triangle inequality for a metric-like function. -/
lemma IsMetricLike.triangle {d : X → X → ℝ} (hd : IsMetricLike d) (x y z : X) :
    d x y ≤ d x z + d z y := hd.2.2.2 x y z

/-- Every partial metric is a metric-like function. -/
theorem IsPartialMetric.isMetricLike {p : X → X → ℝ} (hp : IsPartialMetric p) :
    IsMetricLike p := by
  refine ⟨hp.nonneg, fun _ _ h ↦ hp.eq_of_eq_zero h, hp.symm, fun x y z ↦ ?_⟩
  have htri := hp.triangle x z y
  have hzz := hp.nonneg z z
  linarith

/-- Every metric space distance `dist` is a partial metric. -/
theorem isPartialMetric_dist [MetricSpace X] : IsPartialMetric (dist : X → X → ℝ) := by
  refine ⟨fun _ _ ↦ dist_nonneg, fun x y ↦ ?_, fun _ _ ↦ by simp,
    dist_comm, fun x y z ↦ by simpa using dist_triangle x y z⟩
  constructor
  · intro h
    subst h
    simp
  · rintro ⟨_, hyx⟩
    rw [dist_self] at hyx
    exact eq_of_dist_eq_zero hyx.symm

/-- Every metric space distance `dist` is a metric-like function. -/
theorem isMetricLike_dist [MetricSpace X] : IsMetricLike (dist : X → X → ℝ) :=
  (isPartialMetric_dist).isMetricLike

end Definitions

/-! ### Open Balls, Convergence, Cauchy Sequences, Completeness, and Topology -/

section ConvergenceAndTopology

variable {X : Type*}

/-- Open ball $B_d(x, r) = \{y \in X \mid |d(x, y) - d(x, x)| < r\}$ in a metric-like (or
partial metric) space. -/
@[expose]
def metricLikeBall (d : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y | |d x y - d x x| < r}

/-- Membership characterization for `PaperLib.Metric.metricLikeBall`. -/
@[simp, grind =]
lemma mem_metricLikeBall_iff {d : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ metricLikeBall d x r ↔ |d x y - d x x| < r := Iff.rfl

/-- Every point lies in its own open ball of strictly positive radius. -/
lemma mem_metricLikeBall_self (d : X → X → ℝ) (x : X) {r : ℝ} (hr : 0 < r) :
    x ∈ metricLikeBall d x r := by
  simpa using hr

/-- Sequential convergence in a metric-like (or partial metric) space:
$\lim_{n \to \infty} d(x_n, x_0) = d(x_0, x_0)$. -/
@[expose]
def MetricLikeConvergesTo (d : X → X → ℝ) (x : ℕ → X) (x₀ : X) : Prop :=
  Tendsto (fun n ↦ d (x n) x₀) atTop (nhds (d x₀ x₀))

/-- Unfolding characterization of `PaperLib.Metric.MetricLikeConvergesTo`. -/
@[grind =]
lemma metricLikeConvergesTo_iff {d : X → X → ℝ} {x : ℕ → X} {x₀ : X} :
    MetricLikeConvergesTo d x x₀ ↔ Tendsto (fun n ↦ d (x n) x₀) atTop (nhds (d x₀ x₀)) := Iff.rfl

/-- Ball-neighborhood characterization of sequential convergence in a metric-like space. -/
theorem IsMetricLike.convergesTo_iff_ball {d : X → X → ℝ} (hd : IsMetricLike d)
    {x : ℕ → X} {x₀ : X} :
    MetricLikeConvergesTo d x x₀ ↔
      ∀ r > 0, ∃ N : ℕ, ∀ n ≥ N, x n ∈ metricLikeBall d x₀ r := by
  rw [metricLikeConvergesTo_iff, Metric.tendsto_atTop]
  constructor
  · intro h r hr
    rcases h r hr with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [mem_metricLikeBall_iff, hd.symm x₀ (x n)]
    simpa [Real.dist_eq] using hN n hn
  · intro h r hr
    rcases h r hr with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem := hN n hn
    rw [mem_metricLikeBall_iff, hd.symm x₀ (x n)] at hmem
    simpa [Real.dist_eq] using hmem

/-- A sequence $(x_n)$ in $(X, d)$ is *Cauchy* if $\lim_{m, n \to \infty} d(x_m, x_n)$ exists and
is finite. -/
@[expose]
def IsMetricLikeCauchy (d : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∃ l : ℝ, Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds l)

/-- Unfolding characterization of `PaperLib.Metric.IsMetricLikeCauchy`. -/
@[grind =]
lemma isMetricLikeCauchy_iff {d : X → X → ℝ} {x : ℕ → X} :
    IsMetricLikeCauchy d x ↔
      ∃ l : ℝ, Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds l) := Iff.rfl

/-- A metric-like (or partial metric) space $(X, d)$ is *complete* if every Cauchy sequence $(x_n)$
admits $x \in X$ with $\lim_n d(x_n, x) = d(x, x) = \lim_{m, n} d(x_m, x_n)$. -/
@[expose]
def IsMetricLikeComplete (d : X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, IsMetricLikeCauchy d x →
    ∃ l : X,
      Tendsto (fun n ↦ d (x n) l) atTop (nhds (d l l)) ∧
        Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds (d l l))

/-- Unfolding characterization of `PaperLib.Metric.IsMetricLikeComplete`. -/
@[grind =]
lemma isMetricLikeComplete_iff {d : X → X → ℝ} :
    IsMetricLikeComplete d ↔
      ∀ x : ℕ → X, IsMetricLikeCauchy d x →
        ∃ l : X,
          Tendsto (fun n ↦ d (x n) l) atTop (nhds (d l l)) ∧
            Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds (d l l)) := Iff.rfl

/-- Every Cauchy sequence in a complete metric-like space converges to a limit. -/
theorem IsMetricLikeComplete.convergesTo_of_cauchy {d : X → X → ℝ} (hc : IsMetricLikeComplete d)
    {x : ℕ → X} (hx : IsMetricLikeCauchy d x) : ∃ l : X, MetricLikeConvergesTo d x l := by
  rcases hc x hx with ⟨l, hl, _⟩
  exact ⟨l, hl⟩

/-- On any metric space, `PaperLib.Metric.MetricLikeConvergesTo dist` coincides with topological
convergence. -/
theorem metricLikeConvergesTo_dist_iff [MetricSpace X] {x : ℕ → X} {l : X} :
    MetricLikeConvergesTo (dist : X → X → ℝ) x l ↔ Tendsto x atTop (nhds l) := by
  rw [metricLikeConvergesTo_iff, dist_self]
  exact tendsto_iff_dist_tendsto_zero.symm

/-- On any metric space, `PaperLib.Metric.IsMetricLikeCauchy dist` coincides with `CauchySeq`. -/
theorem isMetricLikeCauchy_dist_iff [MetricSpace X] {x : ℕ → X} :
    IsMetricLikeCauchy (dist : X → X → ℝ) x ↔ CauchySeq x := by
  rw [isMetricLikeCauchy_iff, Metric.cauchySeq_iff]
  constructor
  · rintro ⟨l, hl⟩
    have hdiag : Tendsto (fun n : ℕ ↦ dist (x n) (x n)) atTop (nhds l) :=
      hl.comp (tendsto_id.prodMk tendsto_id)
    have hzero : Tendsto (fun n : ℕ ↦ dist (x n) (x n)) atTop (nhds (0 : ℝ)) := by
      simp
    have hl0 : l = 0 := tendsto_nhds_unique hdiag hzero
    subst hl0
    intro ε hε
    have hmem : {p : ℕ × ℕ | dist (x p.1) (x p.2) < ε} ∈ atTop ×ˢ atTop := by
      have hball : Metric.ball (0 : ℝ) ε ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hε
      filter_upwards [hl hball] with p hp
      have hp' : dist (dist (x p.1) (x p.2)) 0 < ε := hp
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hp'
    rcases Filter.mem_prod_iff.mp hmem with ⟨A, hA, B, hB, hAB⟩
    rcases mem_atTop_sets.mp hA with ⟨N₁, hN₁⟩
    rcases mem_atTop_sets.mp hB with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm n hn ↦ hAB (Set.mk_mem_prod
      (hN₁ m ((le_max_left N₁ N₂).trans hm)) (hN₂ n ((le_max_right N₁ N₂).trans hn)))⟩
  · intro h
    refine ⟨0, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine Filter.mem_prod_iff.mpr ⟨Set.Ici N, Filter.Ici_mem_atTop N,
      Set.Ici N, Filter.Ici_mem_atTop N, fun p hp ↦ ?_⟩
    have hlt := hN p.1 hp.1 p.2 hp.2
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hlt

/-- On any metric space, `PaperLib.Metric.IsMetricLikeComplete dist` coincides with
`CompleteSpace X`. -/
theorem isMetricLikeComplete_dist_iff [MetricSpace X] :
    IsMetricLikeComplete (dist : X → X → ℝ) ↔ CompleteSpace X := by
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
    rcases h x (isMetricLikeCauchy_dist_iff.mpr hx) with ⟨l, hl, _⟩
    exact ⟨l, metricLikeConvergesTo_dist_iff.mp hl⟩
  · intro h x hx
    have : CompleteSpace X := h
    have hcx : CauchySeq x := isMetricLikeCauchy_dist_iff.mp hx
    rcases cauchySeq_tendsto_of_complete hcx with ⟨l, hl⟩
    refine ⟨l, metricLikeConvergesTo_dist_iff.mpr hl, ?_⟩
    rw [dist_self]
    rcases isMetricLikeCauchy_dist_iff.mpr hcx with ⟨m, hm⟩
    have hdiag : Tendsto (fun n : ℕ ↦ dist (x n) (x n)) atTop (nhds m) :=
      hm.comp (tendsto_id.prodMk tendsto_id)
    have hzero : Tendsto (fun n : ℕ ↦ dist (x n) (x n)) atTop (nhds (0 : ℝ)) := by simp
    rwa [tendsto_nhds_unique hdiag hzero] at hm

/-- The topology on $X$ generated by the family of open balls `{metricLikeBall p x r | 0 < r}`
(Matthews' partial-metric topology). -/
@[expose, instance_reducible]
def partialMetricTopology (p : X → X → ℝ) : TopologicalSpace X :=
  TopologicalSpace.generateFrom {S | ∃ x r, 0 < r ∧ S = metricLikeBall p x r}

/-- Local delta extraction inside an open ball of a partial metric space. -/
private lemma exists_ball_subset_ball_of_isPartialMetric {p : X → X → ℝ} (hp : IsPartialMetric p)
    {x y : X} {r : ℝ} (hy : y ∈ metricLikeBall p x r) :
    ∃ δ > 0, metricLikeBall p y δ ⊆ metricLikeBall p x r := by
  rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le x y))] at hy
  refine ⟨r - (p x y - p x x), sub_pos.mpr hy, fun z hz ↦ ?_⟩
  rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le y z))] at hz
  rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le x z))]
  have htri := hp.triangle x y z
  linarith

/-- The family of open balls of strictly positive radius in a partial metric space forms a
topological basis for `PaperLib.Metric.partialMetricTopology p`. -/
theorem IsPartialMetric.isTopologicalBasis_metricLikeBall {p : X → X → ℝ}
    (hp : IsPartialMetric p) :
    @TopologicalSpace.IsTopologicalBasis X (partialMetricTopology p)
      {S | ∃ x r, 0 < r ∧ S = metricLikeBall p x r} := by
  refine @TopologicalSpace.IsTopologicalBasis.mk X (partialMetricTopology p)
    {S | ∃ x r, 0 < r ∧ S = metricLikeBall p x r} ?_ ?_ rfl
  · rintro _ ⟨x₁, r₁, _, rfl⟩ _ ⟨x₂, r₂, _, rfl⟩ y ⟨hy₁, hy₂⟩
    rcases exists_ball_subset_ball_of_isPartialMetric hp hy₁ with ⟨δ₁, hδ₁, hsub₁⟩
    rcases exists_ball_subset_ball_of_isPartialMetric hp hy₂ with ⟨δ₂, hδ₂, hsub₂⟩
    refine ⟨metricLikeBall p y (min δ₁ δ₂), ⟨y, min δ₁ δ₂, lt_min hδ₁ hδ₂, rfl⟩,
      mem_metricLikeBall_self p y (lt_min hδ₁ hδ₂), fun z hz ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
    · rw [mem_metricLikeBall_iff] at hz ⊢
      exact lt_of_lt_of_le hz (min_le_left _ _)
    · rw [mem_metricLikeBall_iff] at hz ⊢
      exact lt_of_lt_of_le hz (min_le_right _ _)
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    exact mem_sUnion.mpr ⟨metricLikeBall p x 1, ⟨x, 1, zero_lt_one, rfl⟩,
      mem_metricLikeBall_self p x zero_lt_one⟩

/-- In a partial metric space, convergence in `PaperLib.Metric.partialMetricTopology p` coincides
with `PaperLib.Metric.MetricLikeConvergesTo p`. -/
theorem IsPartialMetric.tendsto_partialMetricTopology_iff {p : X → X → ℝ}
    (hp : IsPartialMetric p) {x : ℕ → X} {l : X} :
    Tendsto x atTop (@nhds X (partialMetricTopology p) l) ↔ MetricLikeConvergesTo p x l := by
  have hbasis := hp.isTopologicalBasis_metricLikeBall
  rw [hp.isMetricLike.convergesTo_iff_ball]
  constructor
  · intro h r hr
    have hopen : @IsOpen X (partialMetricTopology p) (metricLikeBall p l r) :=
      TopologicalSpace.GenerateOpen.basic _ ⟨l, r, hr, rfl⟩
    have hmem : metricLikeBall p l r ∈ @nhds X (partialMetricTopology p) l :=
      @IsOpen.mem_nhds X (partialMetricTopology p) _ _ hopen (mem_metricLikeBall_self p l hr)
    rcases mem_atTop_sets.mp (h hmem) with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ hN n hn⟩
  · intro h
    rw [(@TopologicalSpace.IsTopologicalBasis.nhds_hasBasis X (partialMetricTopology p)
      {S | ∃ x r, 0 < r ∧ S = metricLikeBall p x r} hbasis l).tendsto_right_iff]
    rintro t ⟨⟨y, r, _, rfl⟩, hlU⟩
    rcases exists_ball_subset_ball_of_isPartialMetric hp hlU with ⟨δ, hδ, hsub⟩
    rcases h δ hδ with ⟨N, hN⟩
    exact mem_atTop_sets.mpr ⟨N, fun n hn ↦ hsub (hN n hn)⟩

end ConvergenceAndTopology

/-! ### Canonical Examples and Topological Separation Witnesses -/

section Witnesses

/-- Matthews' canonical partial metric `max x y` on $\mathbb{R}^+ = [0, \infty)$. -/
@[expose]
def maxNonneg (x y : Set.Ici (0 : ℝ)) : ℝ := max (x : ℝ) (y : ℝ)

/-- Pointwise evaluation for `PaperLib.Metric.maxNonneg`. -/
@[grind =]
lemma maxNonneg_apply (x y : Set.Ici (0 : ℝ)) :
    maxNonneg x y = max (x : ℝ) (y : ℝ) := rfl

/-- `PaperLib.Metric.maxNonneg` is a partial metric on $[0, \infty)$. -/
theorem isPartialMetric_maxNonneg : IsPartialMetric maxNonneg := by
  refine ⟨fun x _ ↦ le_trans x.property (le_max_left _ _), fun x y ↦ ?_,
    fun x y ↦ ?_, fun x y ↦ max_comm _ _, fun x y z ↦ ?_⟩
  · constructor
    · intro h
      subst h
      simp
    · rintro ⟨hxx, _⟩
      simp only [maxNonneg_apply, max_self] at hxx
      exact Subtype.ext hxx
  · simp only [maxNonneg_apply, max_self]
    exact le_max_left _ _
  · simp only [maxNonneg_apply, max_self]
    rcases le_total (x : ℝ) (z : ℝ) with hxz | hzx
    · have h1 : (z : ℝ) ≤ max (y : ℝ) (z : ℝ) := le_max_right _ _
      have h2 : (y : ℝ) ≤ max (x : ℝ) (y : ℝ) := le_max_right _ _
      rw [max_eq_right hxz]
      linarith
    · have h1 : (x : ℝ) ≤ max (x : ℝ) (y : ℝ) := le_max_left _ _
      have h2 : (y : ℝ) ≤ max (y : ℝ) (z : ℝ) := le_max_left _ _
      rw [max_eq_left hzx]
      linarith

/-- Even in Matthews' standard partial metric $([0, \infty), \max)$, a pairwise distance can be
strictly smaller than an unrelated self-distance: $\exists x, y, z,\ p(y, z) < p(x, x)$. -/
theorem exists_lt_self_maxNonneg :
    ∃ x y z : Set.Ici (0 : ℝ), maxNonneg y z < maxNonneg x x :=
  ⟨⟨2, by norm_num⟩, ⟨0, le_rfl⟩, ⟨1, by norm_num⟩, by norm_num [maxNonneg_apply]⟩

/-- The centered absolute-maximum function $\mathfrak{D}_c(x, y) = \max\{|x - c|, |y - c|\}$ on
$\mathbb{R}$ for an arbitrary center $c \in \mathbb{R}$. -/
@[expose]
def shiftedAbsMax (c x y : ℝ) : ℝ := max |x - c| |y - c|

/-- Pointwise evaluation for `PaperLib.Metric.shiftedAbsMax`. -/
@[grind =]
lemma shiftedAbsMax_apply (c x y : ℝ) :
    shiftedAbsMax c x y = max |x - c| |y - c| := rfl

/-- For every center $c \in \mathbb{R}$, `PaperLib.Metric.shiftedAbsMax c` is a metric-like on
$\mathbb{R}$. -/
theorem isMetricLike_shiftedAbsMax (c : ℝ) : IsMetricLike (shiftedAbsMax c) := by
  refine ⟨fun x _ ↦ le_trans (abs_nonneg _) (le_max_left _ _), fun x y h ↦ ?_,
    fun x y ↦ max_comm _ _, fun x y z ↦ ?_⟩
  · have hx : |x - c| ≤ 0 := (le_max_left _ _).trans_eq h
    have hy : |y - c| ≤ 0 := (le_max_right _ _).trans_eq h
    have hxc : x = c := sub_eq_zero.mp (abs_nonpos_iff.mp hx)
    have hyc : y = c := sub_eq_zero.mp (abs_nonpos_iff.mp hy)
    exact hxc.trans hyc.symm
  · simp only [shiftedAbsMax_apply, max_le_iff]
    exact ⟨le_trans (le_max_left _ _) (le_add_of_nonneg_right (le_trans (abs_nonneg _)
        (le_max_left _ _))),
      le_trans (le_max_right _ _) (le_add_of_nonneg_left (le_trans (abs_nonneg _)
        (le_max_left _ _)))⟩

/-- For every center $c \in \mathbb{R}$, `PaperLib.Metric.shiftedAbsMax c` fails partial-metric
point separation on $\mathbb{R}$ (for instance at $c - 1 \ne c + 1$, where all self- and
cross-distances equal $1$). -/
theorem not_isPartialMetric_shiftedAbsMax (c : ℝ) : ¬ IsPartialMetric (shiftedAbsMax c) := by
  intro hp
  have hneq : c - 1 = c + 1 := hp.eq_of_self_eq (by
      simp only [shiftedAbsMax_apply, max_self]
      ring_nf
      norm_num) (by
      simp only [shiftedAbsMax_apply]
      ring_nf
      norm_num)
  linarith

/-- Restricted to $(-\infty, c]$, `PaperLib.Metric.shiftedAbsMax c` is a partial metric for every
$c \in \mathbb{R}$. -/
theorem isPartialMetric_shiftedAbsMax_Iic (c : ℝ) :
    IsPartialMetric (fun x y : Set.Iic c ↦ shiftedAbsMax c x.val y.val) := by
  refine ⟨fun x y ↦ (isMetricLike_shiftedAbsMax c).nonneg x.val y.val, fun x y ↦ ?_,
    fun x y ↦ ?_, fun x y ↦ max_comm _ _, fun x y z ↦ ?_⟩
  · constructor
    · intro h
      subst h
      simp
    · rintro ⟨hxx, _⟩
      simp only [shiftedAbsMax_apply, max_self] at hxx
      rw [abs_of_nonpos (sub_nonpos.mpr x.property),
        abs_of_nonpos (sub_nonpos.mpr y.property)] at hxx
      exact Subtype.ext (by linarith)
  · simp only [shiftedAbsMax_apply, max_self]
    exact le_max_left _ _
  · simp only [shiftedAbsMax_apply, max_self]
    rcases le_total |x.val - c| |z.val - c| with hxz | hzx
    · have h1 : |z.val - c| ≤ max |y.val - c| |z.val - c| := le_max_right _ _
      have h2 : |y.val - c| ≤ max |x.val - c| |y.val - c| := le_max_right _ _
      rw [max_eq_right hxz]
      linarith
    · have h1 : |x.val - c| ≤ max |x.val - c| |y.val - c| := le_max_left _ _
      have h2 : |y.val - c| ≤ max |y.val - c| |z.val - c| := le_max_left _ _
      rw [max_eq_left hzx]
      linarith

/-- Restricted to $[c, \infty)$, `PaperLib.Metric.shiftedAbsMax c` is a partial metric for every
$c \in \mathbb{R}$. -/
theorem isPartialMetric_shiftedAbsMax_Ici (c : ℝ) :
    IsPartialMetric (fun x y : Set.Ici c ↦ shiftedAbsMax c x.val y.val) := by
  refine ⟨fun x y ↦ (isMetricLike_shiftedAbsMax c).nonneg x.val y.val, fun x y ↦ ?_,
    fun x y ↦ ?_, fun x y ↦ max_comm _ _, fun x y z ↦ ?_⟩
  · constructor
    · intro h
      subst h
      simp
    · rintro ⟨hxx, _⟩
      simp only [shiftedAbsMax_apply, max_self] at hxx
      rw [abs_of_nonneg (sub_nonneg.mpr x.property),
        abs_of_nonneg (sub_nonneg.mpr y.property)] at hxx
      exact Subtype.ext (by linarith)
  · simp only [shiftedAbsMax_apply, max_self]
    exact le_max_left _ _
  · simp only [shiftedAbsMax_apply, max_self]
    rcases le_total |x.val - c| |z.val - c| with hxz | hzx
    · have h1 : |z.val - c| ≤ max |y.val - c| |z.val - c| := le_max_right _ _
      have h2 : |y.val - c| ≤ max |x.val - c| |y.val - c| := le_max_right _ _
      rw [max_eq_right hxz]
      linarith
    · have h1 : |x.val - c| ≤ max |x.val - c| |y.val - c| := le_max_left _ _
      have h2 : |y.val - c| ≤ max |y.val - c| |z.val - c| := le_max_left _ _
      rw [max_eq_left hzx]
      linarith

/-- For every $c \in \mathbb{R}$, the partial metric `PaperLib.Metric.shiftedAbsMax c` on
$(-\infty, c]$ admits points with $p(y, z) < p(x, x)$. -/
theorem exists_lt_self_shiftedAbsMax_Iic (c : ℝ) :
    ∃ x y z : Set.Iic c, shiftedAbsMax c y.val z.val < shiftedAbsMax c x.val x.val := by
  refine ⟨⟨c - 2, sub_le_self c zero_le_two⟩, ⟨c, le_rfl⟩, ⟨c - 1, sub_le_self c zero_le_one⟩, ?_⟩
  simp only [shiftedAbsMax_apply, sub_self, abs_zero]
  ring_nf
  norm_num

/-- For every $c \in \mathbb{R}$, the partial metric `PaperLib.Metric.shiftedAbsMax c` on
$[c, \infty)$ admits points with $p(y, z) < p(x, x)$. -/
theorem exists_lt_self_shiftedAbsMax_Ici (c : ℝ) :
    ∃ x y z : Set.Ici c, shiftedAbsMax c y.val z.val < shiftedAbsMax c x.val x.val := by
  refine ⟨⟨c + 2, le_add_of_nonneg_right zero_le_two⟩, ⟨c, le_rfl⟩,
    ⟨c + 1, le_add_of_nonneg_right zero_le_one⟩, ?_⟩
  simp only [shiftedAbsMax_apply, sub_self, abs_zero]
  ring_nf
  norm_num

/-- For every $c \in \mathbb{R}$, `PaperLib.Metric.shiftedAbsMax c` admits points on $\mathbb{R}$
with $d(y, z) < d(x, x)$. -/
theorem exists_lt_self_shiftedAbsMax (c : ℝ) :
    ∃ x y z : ℝ, shiftedAbsMax c y z < shiftedAbsMax c x x := by
  rcases exists_lt_self_shiftedAbsMax_Iic c with ⟨x, y, z, h⟩
  exact ⟨x.val, y.val, z.val, h⟩

/-- A 3-point metric-like space on `Fin 3` showing that open balls need not form a topological
basis and that sequential convergence in `generateFrom` of open balls need not agree with
`PaperLib.Metric.MetricLikeConvergesTo`. -/
@[expose]
noncomputable def finThreeMetricLike (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (3 / 2 : ℝ)
  else if i = 0 ∧ j = 0 then 1
  else if i = 2 ∧ j = 2 then 0
  else 3

/-- Definitional unfolding of `PaperLib.Metric.finThreeMetricLike`. -/
lemma finThreeMetricLike_def (i j : Fin 3) :
    finThreeMetricLike i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (3 / 2 : ℝ)
      else if i = 0 ∧ j = 0 then 1
      else if i = 2 ∧ j = 2 then 0
      else 3 := rfl

/-- Symmetry check for `PaperLib.Metric.finThreeMetricLike`. -/
@[grind =]
lemma finThreeMetricLike_symm (i j : Fin 3) :
    finThreeMetricLike i j = finThreeMetricLike j i := by
  fin_cases i <;> fin_cases j <;> norm_num [finThreeMetricLike_def]

/-- `PaperLib.Metric.finThreeMetricLike` is a valid metric-like space on `Fin 3`. -/
theorem isMetricLike_finThreeMetricLike : IsMetricLike finThreeMetricLike := by
  refine ⟨fun i j ↦ ?_, fun i j h ↦ ?_, finThreeMetricLike_symm, fun i j k ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [finThreeMetricLike_def]
  · fin_cases i <;> fin_cases j <;> simp_all [finThreeMetricLike_def]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [finThreeMetricLike_def]

/-- The family of open balls `{metricLikeBall finThreeMetricLike x r | 0 < r}` is NOT a
topological basis on `Fin 3` (the intersection $B(0, 1) \cap B(1, 1) = \{1\}$ contains no open
ball around $1$). -/
theorem not_isTopologicalBasis_metricLikeBall_finThreeMetricLike :
    ¬ @TopologicalSpace.IsTopologicalBasis (Fin 3)
      (TopologicalSpace.generateFrom {S | ∃ x r, 0 < r ∧ S = metricLikeBall finThreeMetricLike x r})
      {S | ∃ x r, 0 < r ∧ S = metricLikeBall finThreeMetricLike x r} := by
  intro hbasis
  have hB0 : metricLikeBall finThreeMetricLike 0 1 ∈
      {S | ∃ x r, 0 < r ∧ S = metricLikeBall finThreeMetricLike x r} := ⟨0, 1, zero_lt_one, rfl⟩
  have hB1 : metricLikeBall finThreeMetricLike 1 1 ∈
      {S | ∃ x r, 0 < r ∧ S = metricLikeBall finThreeMetricLike x r} := ⟨1, 1, zero_lt_one, rfl⟩
  have hmem0 : (1 : Fin 3) ∈ metricLikeBall finThreeMetricLike 0 1 := by
    norm_num [mem_metricLikeBall_iff, finThreeMetricLike_def]
  have hmem1 : (1 : Fin 3) ∈ metricLikeBall finThreeMetricLike 1 1 := by
    norm_num [mem_metricLikeBall_iff, finThreeMetricLike_def]
  rcases @TopologicalSpace.IsTopologicalBasis.exists_subset_inter (Fin 3)
      (TopologicalSpace.generateFrom
        {S | ∃ x r, 0 < r ∧ S = metricLikeBall finThreeMetricLike x r})
      {S | ∃ x r, 0 < r ∧ S = metricLikeBall finThreeMetricLike x r}
      hbasis _ hB0 _ hB1 1 ⟨hmem0, hmem1⟩ with
    ⟨_, ⟨x, r, hr, rfl⟩, _, hsub⟩
  fin_cases x
  · have h0in : (0 : Fin 3) ∈ metricLikeBall finThreeMetricLike 0 r :=
      mem_metricLikeBall_self _ _ hr
    have h0mem := hsub h0in
    norm_num [mem_metricLikeBall_iff, finThreeMetricLike_def] at h0mem
  · have h2in : (2 : Fin 3) ∈ metricLikeBall finThreeMetricLike 1 r := by
      simpa [mem_metricLikeBall_iff, finThreeMetricLike_def] using hr
    have h2mem := hsub h2in
    norm_num [mem_metricLikeBall_iff, finThreeMetricLike_def] at h2mem
  · have h2in : (2 : Fin 3) ∈ metricLikeBall finThreeMetricLike 2 r :=
      mem_metricLikeBall_self _ _ hr
    have h2mem := hsub h2in
    norm_num [mem_metricLikeBall_iff, finThreeMetricLike_def] at h2mem

/-- The constant sequence $x_n = 2$ converges to $1$ in the sense of
`PaperLib.Metric.MetricLikeConvergesTo` on `(Fin 3, finThreeMetricLike)`, yet fails to converge to
$1$ in the topology generated by open balls. -/
theorem not_tendsto_generateFrom_of_metricLikeConvergesTo_finThreeMetricLike :
    MetricLikeConvergesTo finThreeMetricLike (fun _ ↦ (2 : Fin 3)) 1 ∧
      ¬ Tendsto (fun _ : ℕ ↦ (2 : Fin 3)) atTop
        (@nhds (Fin 3) (TopologicalSpace.generateFrom
          {S | ∃ x r, 0 < r ∧ S = metricLikeBall finThreeMetricLike x r}) 1) := by
  constructor
  · rw [metricLikeConvergesTo_iff]
    have hval : (fun _ : ℕ ↦ finThreeMetricLike 2 1) =
        fun _ : ℕ ↦ finThreeMetricLike 1 1 := by
      funext _
      norm_num [finThreeMetricLike_def]
    rw [hval]
    exact tendsto_const_nhds
  · intro ht
    let τ : TopologicalSpace (Fin 3) :=
      TopologicalSpace.generateFrom
        {S | ∃ x r, 0 < r ∧ S = metricLikeBall finThreeMetricLike x r}
    have hopen : @IsOpen (Fin 3) τ (metricLikeBall finThreeMetricLike 0 1) :=
      TopologicalSpace.GenerateOpen.basic _ ⟨0, 1, zero_lt_one, rfl⟩
    have h1mem : (1 : Fin 3) ∈ metricLikeBall finThreeMetricLike 0 1 := by
      norm_num [mem_metricLikeBall_iff, finThreeMetricLike_def]
    have hnhds : metricLikeBall finThreeMetricLike 0 1 ∈ @nhds (Fin 3) τ 1 :=
      @IsOpen.mem_nhds (Fin 3) τ _ _ hopen h1mem
    rcases mem_atTop_sets.mp (ht hnhds) with ⟨N, hN⟩
    have h2mem := hN N le_rfl
    norm_num [mem_metricLikeBall_iff, finThreeMetricLike_def] at h2mem

end Witnesses

end PaperLib.Metric
