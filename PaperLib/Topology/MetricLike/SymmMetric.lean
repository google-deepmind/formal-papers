module

public import PaperLib.Topology.MetricLike.PartialMetric
public import Mathlib.Order.Interval.Basic

import Mathlib.Tactic

/-!
# Matthews Induced Symmetric Metric

This module develops Matthews' induced symmetric metric $p^S$ on a partial metric space
`(X, p)` (`PaperLib.Metric.IsPartialMetric p`) over an arbitrary carrier `X : Type*`, proving
the metric space bridge, sequential convergence equivalence, Cauchy equivalence, completeness
equivalence, and canonical real-interval examples.

1. **Induced symmetric distance $p^S$**: `PaperLib.Metric.partialSymmDist`, its evaluation API,
   symmetry, nonnegativity, point separation, triangle inequality, the upper bound
   `p^S(x, y) ≤ 2 * p(x, y)`, the self-distance oscillation bound
   `|p(x, x) - p(y, y)| ≤ p^S(x, y)`, and the joint oscillation bound
   `|p(x, y) - p(u, v)| ≤ p^S(x, u) + p^S(y, v)`.
2. **Induced metric space**: `PaperLib.Metric.IsPartialMetric.partialSymmMetricSpace`
   (`MetricSpace X`), its distance simplification
   `PaperLib.Metric.IsPartialMetric.partialSymmMetricSpace_dist`, and evaluation on an ordinary
   metric (`PaperLib.Metric.partialSymmDist_dist`).
3. **Convergence, Cauchy sequences, and completeness**: Matthews' convergence characterization
   `PaperLib.Metric.IsPartialMetric.tendsto_partialSymm_iff`, comparison with the partial-metric
   topology `PaperLib.Metric.IsPartialMetric.tendsto_partialMetricTopology_of_tendsto_partialSymm`,
   continuity of `p` under `p^S`-convergence
   (`PaperLib.Metric.IsPartialMetric.tendsto_apply_of_tendsto_partialSymm`), Cauchy equivalence
   (`PaperLib.Metric.IsPartialMetric.isMetricLikeCauchy_iff_cauchySeq_partialSymm`), and
   completeness equivalence
   (`PaperLib.Metric.IsPartialMetric.isMetricLikeComplete_iff_completeSpace_partialSymm`).
4. **Canonical examples and separation witnesses**: `PaperLib.Metric.partialSymmDist_maxNonneg`,
   Matthews' closed-interval partial metric `PaperLib.Metric.closedIntervalPartialDist` on
   `NonemptyInterval ℝ`, its non-metricity
   (`PaperLib.Metric.not_isMetric_closedIntervalPartialDist`), its induced metric
   `PaperLib.Metric.partialSymmDist_closedIntervalPartialDist`, and a witness that convergence in
   the partial-metric topology does not imply $p^S$-convergence
   (`PaperLib.Metric.not_tendsto_partialSymm_of_tendsto_partialMetricTopology_maxNonneg`).

## Main declarations

- `PaperLib.Metric.partialSymmDist`, `PaperLib.Metric.partialSymmDist_apply`,
  `PaperLib.Metric.partialSymmDist_self`, `PaperLib.Metric.partialSymmDist_comm`,
  `PaperLib.Metric.IsPartialMetric.partialSymmDist_comm`,
  `PaperLib.Metric.IsPartialMetric.partialSymmDist_nonneg`,
  `PaperLib.Metric.IsPartialMetric.eq_of_partialSymmDist_eq_zero`,
  `PaperLib.Metric.IsPartialMetric.partialSymmDist_eq_zero_iff`,
  `PaperLib.Metric.IsPartialMetric.partialSymmDist_triangle`,
  `PaperLib.Metric.IsPartialMetric.partialSymmDist_le_two_mul`,
  `PaperLib.Metric.IsPartialMetric.abs_sub_self_le_partialSymmDist`,
  `PaperLib.Metric.IsPartialMetric.abs_sub_le_partialSymmDist`.
- `PaperLib.Metric.IsPartialMetric.partialSymmMetricSpace`,
  `PaperLib.Metric.IsPartialMetric.partialSymmMetricSpace_dist`,
  `PaperLib.Metric.partialSymmDist_dist`.
- `PaperLib.Metric.IsPartialMetric.tendsto_partialSymm_iff`,
  `PaperLib.Metric.IsPartialMetric.tendsto_partialMetricTopology_of_tendsto_partialSymm`,
  `PaperLib.Metric.IsPartialMetric.tendsto_apply_of_tendsto_partialSymm`,
  `PaperLib.Metric.IsPartialMetric.isMetricLikeCauchy_iff_cauchySeq_partialSymm`,
  `PaperLib.Metric.IsPartialMetric.isMetricLikeComplete_iff_completeSpace_partialSymm`.
- `PaperLib.Metric.partialSymmDist_maxNonneg`, `PaperLib.Metric.closedIntervalPartialDist`,
  `PaperLib.Metric.closedIntervalPartialDist_apply`,
  `PaperLib.Metric.closedIntervalPartialDist_self`,
  `PaperLib.Metric.isPartialMetric_closedIntervalPartialDist`,
  `PaperLib.Metric.not_isMetric_closedIntervalPartialDist`,
  `PaperLib.Metric.partialSymmDist_closedIntervalPartialDist`,
  `PaperLib.Metric.not_tendsto_partialSymm_of_tendsto_partialMetricTopology_maxNonneg`.

## References

* Talat Nazir, Sergei Silvestrov, *Unique common fixed points of four generalized contractive
  mappings in ordered partial metric spaces*, arXiv:2308.02523 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Metric

/-! ### Matthews Induced Symmetric Distance and Metric Space -/

section SymmDist

variable {X : Type*}

/-- Matthews' induced symmetric distance $p^S(x, y) = 2 p(x, y) - p(x, x) - p(y, y)$ associated
with a function $p : X \times X \to \mathbb{R}$. -/
@[expose]
def partialSymmDist (p : X → X → ℝ) (x y : X) : ℝ :=
  2 * p x y - p x x - p y y

/-- Pointwise evaluation of `PaperLib.Metric.partialSymmDist`. -/
@[grind =]
lemma partialSymmDist_apply (p : X → X → ℝ) (x y : X) :
    partialSymmDist p x y = 2 * p x y - p x x - p y y := rfl

/-- Zero self-distance $p^S(x, x) = 0$ for any function $p$. -/
lemma partialSymmDist_self (p : X → X → ℝ) (x : X) :
    partialSymmDist p x x = 0 := by
  simp only [partialSymmDist_apply]
  ring

/-- Symmetry of $p^S(x, y)$ whenever $p(x, y) = p(y, x)$. -/
lemma partialSymmDist_comm {p : X → X → ℝ} {x y : X} (hxy : p x y = p y x) :
    partialSymmDist p x y = partialSymmDist p y x := by
  simp only [partialSymmDist_apply, hxy]
  ring

/-- Symmetry of $p^S$ for a partial metric. -/
lemma IsPartialMetric.partialSymmDist_comm {p : X → X → ℝ} (hp : IsPartialMetric p) (x y : X) :
    partialSymmDist p x y = partialSymmDist p y x :=
  PaperLib.Metric.partialSymmDist_comm (hp.symm x y)

/-- Nonnegativity $0 \le p^S(x, y)$ for any partial metric $p$. -/
theorem IsPartialMetric.partialSymmDist_nonneg {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x y : X) : 0 ≤ partialSymmDist p x y := by
  rw [partialSymmDist_apply]
  linarith [hp.self_le x y, hp.self_le_right x y]

/-- Point separation $p^S(x, y) = 0 \implies x = y$ for a partial metric $p$. -/
theorem IsPartialMetric.eq_of_partialSymmDist_eq_zero {p : X → X → ℝ} (hp : IsPartialMetric p)
    {x y : X} (h : partialSymmDist p x y = 0) : x = y := by
  rw [partialSymmDist_apply] at h
  have h1 : p x x ≤ p x y := hp.self_le x y
  have h2 : p y y ≤ p x y := hp.self_le_right x y
  exact hp.eq_of_self_eq (by linarith) (by linarith)

/-- Characterization $p^S(x, y) = 0 \iff x = y$ for a partial metric $p$. -/
theorem IsPartialMetric.partialSymmDist_eq_zero_iff {p : X → X → ℝ} (hp : IsPartialMetric p)
    {x y : X} : partialSymmDist p x y = 0 ↔ x = y :=
  ⟨hp.eq_of_partialSymmDist_eq_zero, fun h ↦ h ▸ partialSymmDist_self p x⟩

/-- Triangle inequality $p^S(x, z) \le p^S(x, y) + p^S(y, z)$ for a partial metric $p$. -/
theorem IsPartialMetric.partialSymmDist_triangle {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x y z : X) : partialSymmDist p x z ≤ partialSymmDist p x y + partialSymmDist p y z := by
  simp only [partialSymmDist_apply]
  linarith [hp.triangle x y z]

/-- Upper bound $p^S(x, y) \le 2 p(x, y)$ for a partial metric $p$. -/
theorem IsPartialMetric.partialSymmDist_le_two_mul {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x y : X) : partialSymmDist p x y ≤ 2 * p x y := by
  rw [partialSymmDist_apply]
  linarith [hp.nonneg x x, hp.nonneg y y]

/-- Self-distance oscillation bound $|p(x, x) - p(y, y)| \le p^S(x, y)$ for a partial
metric $p$. -/
theorem IsPartialMetric.abs_sub_self_le_partialSymmDist {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x y : X) : |p x x - p y y| ≤ partialSymmDist p x y := by
  rw [partialSymmDist_apply, abs_sub_le_iff]
  constructor <;> linarith [hp.self_le x y, hp.self_le_right x y]

/-- Joint oscillation bound $|p(x, y) - p(u, v)| \le p^S(x, u) + p^S(y, v)$ for a partial
metric $p$. -/
theorem IsPartialMetric.abs_sub_le_partialSymmDist {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x y u v : X) : |p x y - p u v| ≤ partialSymmDist p x u + partialSymmDist p y v := by
  simp only [partialSymmDist_apply]
  rw [abs_sub_le_iff]
  constructor
  · have h1 := hp.triangle x u y
    have h2 := hp.triangle u v y
    have h3 : p x x ≤ p x u := hp.self_le x u
    have h4 : p y y ≤ p v y := hp.self_le_right v y
    have hsy : p v y = p y v := hp.symm v y
    linarith
  · have h1 := hp.triangle u x v
    have h2 := hp.triangle x y v
    have h3 : p u u ≤ p x u := hp.self_le_right x u
    have h4 : p v v ≤ p y v := hp.self_le_right y v
    have hsy1 : p u x = p x u := hp.symm u x
    have hsy2 : p x v = p v x := hp.symm x v
    linarith

/-- The induced `MetricSpace` structure on $X$ with distance $p^S$ determined by a partial
metric $p$. -/
@[expose, instance_reducible]
noncomputable def IsPartialMetric.partialSymmMetricSpace {p : X → X → ℝ}
    (hp : IsPartialMetric p) : MetricSpace X where
  dist := partialSymmDist p
  dist_self x := partialSymmDist_self p x
  dist_comm x y := hp.partialSymmDist_comm x y
  dist_triangle x y z := hp.partialSymmDist_triangle x y z
  eq_of_dist_eq_zero h := hp.eq_of_partialSymmDist_eq_zero h

/-- The distance function of `hp.partialSymmMetricSpace` is
`PaperLib.Metric.partialSymmDist p`. -/
@[simp]
lemma IsPartialMetric.partialSymmMetricSpace_dist {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x y : X) : @dist X hp.partialSymmMetricSpace.toDist x y = partialSymmDist p x y := rfl

/-- On any pseudometric space, `PaperLib.Metric.partialSymmDist dist x y` equals
`2 * dist x y`. -/
theorem partialSymmDist_dist [PseudoMetricSpace X] (x y : X) :
    partialSymmDist (dist : X → X → ℝ) x y = 2 * dist x y := by
  simp [partialSymmDist_apply, dist_self]

end SymmDist

/-! ### Convergence, Cauchy Sequences, and Completeness -/

section ConvergenceAndCompleteness

variable {X : Type*}

/-- Helper rewriting `Tendsto x atTop (nhds l)` in `hp.partialSymmMetricSpace` to
`Tendsto (fun n ↦ partialSymmDist p (x n) l) atTop (nhds 0)`. -/
private lemma tendsto_partialSymm_iff_dist_zero {p : X → X → ℝ} (hp : IsPartialMetric p)
    {x : ℕ → X} {l : X} :
    @Tendsto ℕ X x atTop
        (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace l) ↔
      Tendsto (fun n ↦ partialSymmDist p (x n) l) atTop (nhds 0) := by
  simpa only [IsPartialMetric.partialSymmMetricSpace_dist] using
    (@tendsto_iff_dist_tendsto_zero X ℕ hp.partialSymmMetricSpace.toPseudoMetricSpace x atTop l)

/-- Matthews' sequential convergence characterization: a sequence $(x_n)$ converges to $l$ in the
induced metric space $(X, p^S)$ if and only if $\lim_{m, n \to \infty} p(x_m, x_n) = p(l, l)$ and
$\lim_{n \to \infty} p(x_n, l) = p(l, l)$. -/
theorem IsPartialMetric.tendsto_partialSymm_iff {p : X → X → ℝ} (hp : IsPartialMetric p)
    {x : ℕ → X} {l : X} :
    @Tendsto ℕ X x atTop
        (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace l) ↔
      Tendsto (fun q : ℕ × ℕ ↦ p (x q.1) (x q.2)) (atTop ×ˢ atTop) (nhds (p l l)) ∧
        Tendsto (fun n ↦ p (x n) l) atTop (nhds (p l l)) := by
  rw [tendsto_partialSymm_iff_dist_zero hp]
  constructor
  · intro h
    have hprod : Tendsto (fun q : ℕ × ℕ ↦ partialSymmDist p (x q.1) l +
        partialSymmDist p (x q.2) l) (atTop ×ˢ atTop) (nhds (0 + 0)) :=
      (h.comp tendsto_fst).add (h.comp tendsto_snd)
    rw [add_zero] at hprod
    refine ⟨?_, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
        (fun q ↦ norm_nonneg _) (fun q ↦ ?_)
      simpa only [Real.norm_eq_abs] using hp.abs_sub_le_partialSymmDist (x q.1) (x q.2) l l
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      have hbound := hp.abs_sub_le_partialSymmDist (x n) l l l
      rw [partialSymmDist_self, add_zero] at hbound
      simpa only [Real.norm_eq_abs] using hbound
  · rintro ⟨hmn, hn⟩
    have hdiag : Tendsto (fun n : ℕ ↦ p (x n) (x n)) atTop (nhds (p l l)) :=
      hmn.comp (tendsto_id.prodMk tendsto_id)
    have hlim : Tendsto (fun n ↦ 2 * p (x n) l - p (x n) (x n) - p l l) atTop
        (nhds (2 * p l l - p l l - p l l)) :=
      ((tendsto_const_nhds.mul hn).sub hdiag).sub tendsto_const_nhds
    have hzero : 2 * p l l - p l l - p l l = 0 := by ring
    simpa only [partialSymmDist_apply, hzero] using hlim

/-- Convergence in the induced metric space $(X, p^S)$ implies convergence in Matthews'
partial-metric topology `PaperLib.Metric.partialMetricTopology p`. -/
theorem IsPartialMetric.tendsto_partialMetricTopology_of_tendsto_partialSymm {p : X → X → ℝ}
    (hp : IsPartialMetric p) {x : ℕ → X} {l : X}
    (hx : @Tendsto ℕ X x atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace l)) :
    Tendsto x atTop (@nhds X (partialMetricTopology p) l) :=
  hp.tendsto_partialMetricTopology_iff.mpr ((hp.tendsto_partialSymm_iff.mp hx).2)

/-- Sequential continuity of a partial metric $p$ with respect to the induced metric $p^S$: if
$x_n \to a$ and $y_n \to b$ in $(X, p^S)$, then $p(x_n, y_n) \to p(a, b)$. -/
theorem IsPartialMetric.tendsto_apply_of_tendsto_partialSymm {p : X → X → ℝ}
    (hp : IsPartialMetric p) {x y : ℕ → X} {a b : X}
    (hx : @Tendsto ℕ X x atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace a))
    (hy : @Tendsto ℕ X y atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace b)) :
    Tendsto (fun n ↦ p (x n) (y n)) atTop (nhds (p a b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdx : Tendsto (fun n ↦ partialSymmDist p (x n) a) atTop (nhds 0) :=
    (tendsto_partialSymm_iff_dist_zero hp).mp hx
  have hdy : Tendsto (fun n ↦ partialSymmDist p (y n) b) atTop (nhds 0) :=
    (tendsto_partialSymm_iff_dist_zero hp).mp hy
  have hsum : Tendsto (fun n ↦ partialSymmDist p (x n) a + partialSymmDist p (y n) b)
      atTop (nhds (0 + 0)) := hdx.add hdy
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
  simpa only [Real.norm_eq_abs] using hp.abs_sub_le_partialSymmDist (x n) (y n) a b

/-- Equivalence of partial-metric Cauchy sequences and Cauchy sequences in the induced metric
space $(X, p^S)$. -/
theorem IsPartialMetric.isMetricLikeCauchy_iff_cauchySeq_partialSymm {p : X → X → ℝ}
    (hp : IsPartialMetric p) {x : ℕ → X} :
    IsMetricLikeCauchy p x ↔ @CauchySeq X ℕ hp.partialSymmMetricSpace.toUniformSpace _ x := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  rw [isMetricLikeCauchy_iff, Metric.cauchySeq_iff]
  constructor
  · rintro ⟨l, hl⟩ ε hε
    have hball : Metric.ball l (ε / 4) ∈ nhds l := Metric.ball_mem_nhds l (by positivity)
    rcases Filter.mem_prod_iff.mp (hl hball) with ⟨A, hA, B, hB, hAB⟩
    rcases mem_atTop_sets.mp hA with ⟨N₁, hN₁⟩
    rcases mem_atTop_sets.mp hB with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm₁ : m ∈ A := hN₁ m ((le_max_left N₁ N₂).trans hm)
    have hm₂ : m ∈ B := hN₂ m ((le_max_right N₁ N₂).trans hm)
    have hn₁ : n ∈ A := hN₁ n ((le_max_left N₁ N₂).trans hn)
    have hn₂ : n ∈ B := hN₂ n ((le_max_right N₁ N₂).trans hn)
    have hmn : |p (x m) (x n) - l| < ε / 4 := by
      simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using
        hAB (Set.mk_mem_prod hm₁ hn₂)
    have hmm : |p (x m) (x m) - l| < ε / 4 := by
      simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using
        hAB (Set.mk_mem_prod hm₁ hm₂)
    have hnn : |p (x n) (x n) - l| < ε / 4 := by
      simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using
        hAB (Set.mk_mem_prod hn₁ hn₂)
    rcases abs_lt.mp hmn with ⟨_, hmn_ub⟩
    rcases abs_lt.mp hmm with ⟨hmm_lb, _⟩
    rcases abs_lt.mp hnn with ⟨hnn_lb, _⟩
    rw [IsPartialMetric.partialSymmMetricSpace_dist, partialSymmDist_apply]
    linarith
  · intro h
    have hdiag_cauchy : CauchySeq (fun n ↦ p (x n) (x n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases h ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist : partialSymmDist p (x m) (x n) < ε := by
        simpa only [IsPartialMetric.partialSymmMetricSpace_dist] using hN m hm n hn
      rw [Real.dist_eq]
      exact (hp.abs_sub_self_le_partialSymmDist (x m) (x n)).trans_lt hdist
    rcases cauchySeq_tendsto_of_complete hdiag_cauchy with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
    rcases Metric.tendsto_atTop.mp hl (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
    refine Filter.mem_prod_iff.mpr ⟨Set.Ici (max N₁ N₂), Filter.Ici_mem_atTop _,
      Set.Ici (max N₁ N₂), Filter.Ici_mem_atTop _, fun q hq ↦ ?_⟩
    have hq₁ : q.1 ≥ max N₁ N₂ := hq.1
    have hq₂ : q.2 ≥ max N₁ N₂ := hq.2
    have hdist : partialSymmDist p (x q.1) (x q.2) < ε / 2 := by
      simpa only [IsPartialMetric.partialSymmMetricSpace_dist] using
        hN₁ q.1 ((le_max_left N₁ N₂).trans hq₁) q.2 ((le_max_left N₁ N₂).trans hq₂)
    have hself : |p (x q.1) (x q.1) - l| < ε / 2 := by
      simpa only [Real.dist_eq] using hN₂ q.1 ((le_max_right N₁ N₂).trans hq₁)
    have hosc : |p (x q.1) (x q.2) - p (x q.1) (x q.1)| ≤ partialSymmDist p (x q.1) (x q.2) := by
      have hbd := hp.abs_sub_le_partialSymmDist (x q.1) (x q.2) (x q.1) (x q.1)
      rw [partialSymmDist_self, zero_add, hp.partialSymmDist_comm (x q.2) (x q.1)] at hbd
      exact hbd
    simp only [Set.mem_ofPred_eq, Real.dist_eq]
    have htri : |p (x q.1) (x q.2) - l| ≤
        |p (x q.1) (x q.2) - p (x q.1) (x q.1)| + |p (x q.1) (x q.1) - l| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (p (x q.1) (x q.2) - p (x q.1) (x q.1)) (p (x q.1) (x q.1) - l)
    linarith

/-- Matthews' completeness theorem: a partial metric space `(X, p)` is complete
(`PaperLib.Metric.IsMetricLikeComplete p`) if and only if its induced metric space
`hp.partialSymmMetricSpace` is complete (`CompleteSpace`). -/
theorem IsPartialMetric.isMetricLikeComplete_iff_completeSpace_partialSymm {p : X → X → ℝ}
    (hp : IsPartialMetric p) :
    IsMetricLikeComplete p ↔ @CompleteSpace X hp.partialSymmMetricSpace.toUniformSpace := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
    rcases h x (hp.isMetricLikeCauchy_iff_cauchySeq_partialSymm.mpr hx) with ⟨l, hnl, hmnl⟩
    exact ⟨l, hp.tendsto_partialSymm_iff.mpr ⟨hmnl, hnl⟩⟩
  · intro h x hx
    let _ : CompleteSpace X := h
    have hc : CauchySeq x := hp.isMetricLikeCauchy_iff_cauchySeq_partialSymm.mp hx
    rcases cauchySeq_tendsto_of_complete hc with ⟨l, hl⟩
    rcases hp.tendsto_partialSymm_iff.mp hl with ⟨hmnl, hnl⟩
    exact ⟨l, hnl, hmnl⟩

end ConvergenceAndCompleteness

/-! ### Canonical Examples and Separation Witnesses -/

section ExamplesAndWitnesses

/-- On $[0, \infty)$ with Matthews' partial metric `PaperLib.Metric.maxNonneg`, the induced
symmetric metric is the Euclidean distance $|x - y|$. -/
theorem partialSymmDist_maxNonneg (x y : Set.Ici (0 : ℝ)) :
    partialSymmDist maxNonneg x y = |(x : ℝ) - y| := by
  rw [partialSymmDist_apply, maxNonneg_apply, maxNonneg_apply, maxNonneg_apply, max_self, max_self]
  rcases le_total (x : ℝ) (y : ℝ) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Matthews' closed-interval partial metric $p([a_1, a_2], [b_1, b_2]) = \max(a_2, b_2) -
\min(a_1, b_1)$ on nonempty closed intervals `NonemptyInterval ℝ`. -/
@[expose]
def closedIntervalPartialDist (I J : NonemptyInterval ℝ) : ℝ :=
  max I.snd J.snd - min I.fst J.fst

/-- Pointwise evaluation of `PaperLib.Metric.closedIntervalPartialDist`. -/
@[grind =]
lemma closedIntervalPartialDist_apply (I J : NonemptyInterval ℝ) :
    closedIntervalPartialDist I J = max I.snd J.snd - min I.fst J.fst := rfl

/-- Self-distance of a closed interval $[a_1, a_2]$ equals its length $a_2 - a_1$. -/
lemma closedIntervalPartialDist_self (I : NonemptyInterval ℝ) :
    closedIntervalPartialDist I I = I.snd - I.fst := by
  simp [closedIntervalPartialDist_apply]

/-- `PaperLib.Metric.closedIntervalPartialDist` is a partial metric on `NonemptyInterval ℝ`. -/
theorem isPartialMetric_closedIntervalPartialDist :
    IsPartialMetric closedIntervalPartialDist := by
  refine ⟨fun I J ↦ ?_, fun I J ↦ ?_, fun I J ↦ ?_, fun I J ↦ ?_, fun I J K ↦ ?_⟩
  · rw [closedIntervalPartialDist_apply]
    have h1 : min I.fst J.fst ≤ I.fst := min_le_left _ _
    have h2 : I.snd ≤ max I.snd J.snd := le_max_left _ _
    linarith [I.fst_le_snd]
  · constructor
    · intro h
      subst h
      exact ⟨rfl, rfl⟩
    · rintro ⟨hxx, hyx⟩
      rw [closedIntervalPartialDist_self, closedIntervalPartialDist_self] at hxx
      rw [closedIntervalPartialDist_self, closedIntervalPartialDist_apply] at hyx
      have ha1 : min I.fst J.fst = J.fst := le_antisymm (min_le_right _ _) (by
        have : J.snd ≤ max I.snd J.snd := le_max_right _ _
        linarith)
      have ha2 : max I.snd J.snd = J.snd := le_antisymm (by
        have : min I.fst J.fst ≤ J.fst := min_le_right _ _
        linarith) (le_max_right _ _)
      have hb1 : min I.fst J.fst = I.fst := le_antisymm (min_le_left _ _) (by
        have : I.snd ≤ max I.snd J.snd := le_max_left _ _
        linarith)
      have hb2 : max I.snd J.snd = I.snd := le_antisymm (by
        have : min I.fst J.fst ≤ I.fst := min_le_left _ _
        linarith) (le_max_left _ _)
      exact NonemptyInterval.ext (Prod.ext (hb1.symm.trans ha1) (hb2.symm.trans ha2))
  · rw [closedIntervalPartialDist_self, closedIntervalPartialDist_apply]
    linarith [min_le_left I.fst J.fst, le_max_left I.snd J.snd]
  · simp only [closedIntervalPartialDist_apply, max_comm, min_comm]
  · simp only [closedIntervalPartialDist_apply, max_self, min_self]
    have hmax : max I.snd K.snd ≤ max I.snd J.snd + max J.snd K.snd - J.snd := by
      rw [max_le_iff]
      constructor
      · linarith [le_max_left J.snd K.snd, le_max_left I.snd J.snd]
      · linarith [le_max_right I.snd J.snd, le_max_right J.snd K.snd]
    have hmin : min I.fst J.fst + min J.fst K.fst - J.fst ≤ min I.fst K.fst := by
      rw [le_min_iff]
      constructor
      · linarith [min_le_left J.fst K.fst, min_le_left I.fst J.fst]
      · linarith [min_le_right I.fst J.fst, min_le_right J.fst K.fst]
    linarith

/-- `PaperLib.Metric.closedIntervalPartialDist` is not a metric on `NonemptyInterval ℝ`, as
non-degenerate intervals have strictly positive self-distance. -/
theorem not_isMetric_closedIntervalPartialDist :
    ¬ ∃ m : MetricSpace (NonemptyInterval ℝ),
      ∀ I J, @dist (NonemptyInterval ℝ) m.toDist I J = closedIntervalPartialDist I J := by
  rintro ⟨m, hm⟩
  let I : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
  have hdist : @dist (NonemptyInterval ℝ) m.toDist I I = 0 :=
    @dist_self _ m.toPseudoMetricSpace I
  have hval : closedIntervalPartialDist I I = 1 := by
    norm_num [I, closedIntervalPartialDist_self]
  linarith [hm I I]

/-- The symmetric metric induced by `PaperLib.Metric.closedIntervalPartialDist` is the $L^1$
endpoint distance $|a_1 - b_1| + |a_2 - b_2|$. -/
theorem partialSymmDist_closedIntervalPartialDist (I J : NonemptyInterval ℝ) :
    partialSymmDist closedIntervalPartialDist I J = |I.fst - J.fst| + |I.snd - J.snd| := by
  rw [partialSymmDist_apply, closedIntervalPartialDist_apply,
    closedIntervalPartialDist_self, closedIntervalPartialDist_self]
  have h1 : I.fst + J.fst - 2 * min I.fst J.fst = |I.fst - J.fst| := by
    rcases le_total I.fst J.fst with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have h2 : 2 * max I.snd J.snd - I.snd - J.snd = |I.snd - J.snd| := by
    rcases le_total I.snd J.snd with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  linarith

/-- Convergence in `PaperLib.Metric.partialMetricTopology` does not imply convergence in the induced
symmetric metric: on `([0, ∞), maxNonneg)`, the constant sequence $0$ converges to $1$ in
`partialMetricTopology maxNonneg` but not in `partialSymmMetricSpace`. -/
theorem not_tendsto_partialSymm_of_tendsto_partialMetricTopology_maxNonneg :
    Tendsto (fun _ : ℕ ↦ (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) atTop
        (@nhds (Set.Ici (0 : ℝ)) (partialMetricTopology maxNonneg) ⟨1, zero_le_one⟩) ∧
      ¬ @Tendsto ℕ (Set.Ici (0 : ℝ)) (fun _ ↦ ⟨0, le_rfl⟩) atTop
        (@nhds (Set.Ici (0 : ℝ))
          isPartialMetric_maxNonneg.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
          ⟨1, zero_le_one⟩) := by
  constructor
  · rw [isPartialMetric_maxNonneg.tendsto_partialMetricTopology_iff, metricLikeConvergesTo_iff]
    have hval : (fun _ : ℕ ↦ maxNonneg ⟨0, le_rfl⟩ ⟨1, zero_le_one⟩) =
        fun _ : ℕ ↦ maxNonneg ⟨1, zero_le_one⟩ ⟨1, zero_le_one⟩ := by
      funext _
      norm_num [maxNonneg_apply]
    rw [hval]
    exact tendsto_const_nhds
  · intro ht
    rw [tendsto_partialSymm_iff_dist_zero isPartialMetric_maxNonneg] at ht
    have hconst : (fun _ : ℕ ↦ partialSymmDist maxNonneg ⟨0, le_rfl⟩ ⟨1, zero_le_one⟩) =
        fun _ : ℕ ↦ (1 : ℝ) := by
      funext _
      rw [partialSymmDist_maxNonneg]
      norm_num
    rw [hconst] at ht
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht tendsto_const_nhds
    norm_num at h01

end ExamplesAndWitnesses

end PaperLib.Metric
