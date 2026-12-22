/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Filter.IteratedLimit
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Double Sequences and Pringsheim Convergence

This module develops Pringsheim convergence `PaperLib.DoubleSequence.PringsheimTendsto` of double
sequences $x : \mathbb{N} \to \mathbb{N} \to X$ into a topological space along the product
upper-ray filter `Filter.atTop ×ˢ Filter.atTop`: uniqueness in Hausdorff spaces, constant
sequences, double subsequences along pairs of strictly increasing index maps, diagonal limits,
algebraic closure (`+`, `-`, `•`, `*`), metric and real $\varepsilon$-$N$ characterizations
(`PaperLib.DoubleSequence.atTop_prod_atTop_tendsto_iff`), iterated-limit and `Filter.limUnder`
commutation bridges via `PaperLib.Order.Filter.IteratedLimit`, and concrete witnesses illustrating
convergence, oscillation divergence, and equal iterated limits without Pringsheim convergence.

## Main definitions

* `PaperLib.DoubleSequence.PringsheimTendsto`: Pringsheim convergence along
  `Filter.atTop ×ˢ Filter.atTop`.

## Main results

* `PaperLib.DoubleSequence.pringsheimTendsto_def`, `PaperLib.DoubleSequence.pringsheimTendsto_iff`,
  `PaperLib.DoubleSequence.PringsheimTendsto.unique`,
  `PaperLib.DoubleSequence.pringsheimTendsto_const`,
  `PaperLib.DoubleSequence.PringsheimTendsto.subseq`,
  `PaperLib.DoubleSequence.PringsheimTendsto.tendsto_diag`: filter characterization, Hausdorff
  uniqueness, constants, double subsequences, and diagonal convergence.
* `PaperLib.DoubleSequence.PringsheimTendsto.add`,
  `PaperLib.DoubleSequence.PringsheimTendsto.neg`,
  `PaperLib.DoubleSequence.PringsheimTendsto.sub`,
  `PaperLib.DoubleSequence.PringsheimTendsto.smul`,
  `PaperLib.DoubleSequence.PringsheimTendsto.const_smul`,
  `PaperLib.DoubleSequence.PringsheimTendsto.mul`: continuity-based algebraic closure laws.
* `PaperLib.DoubleSequence.atTop_prod_atTop_tendsto_iff`,
  `PaperLib.DoubleSequence.pringsheimTendsto_iff_dist`,
  `PaperLib.DoubleSequence.pringsheimTendsto_real_iff`: $\varepsilon$-$N$ characterizations on
  pseudometric spaces and $\mathbb{R}$.
* `PaperLib.DoubleSequence.PringsheimTendsto.tendsto_col_limit`,
  `PaperLib.DoubleSequence.PringsheimTendsto.tendsto_row_limit`,
  `PaperLib.DoubleSequence.PringsheimTendsto.tendsto_limUnder_col`,
  `PaperLib.DoubleSequence.PringsheimTendsto.tendsto_limUnder_row`,
  `PaperLib.DoubleSequence.PringsheimTendsto.limUnder_col_eq`,
  `PaperLib.DoubleSequence.PringsheimTendsto.limUnder_row_eq`,
  `PaperLib.DoubleSequence.PringsheimTendsto.limUnder_comm`: iterated-limit and `Filter.limUnder`
  commutation bridges in regular and Hausdorff regular spaces.
* `PaperLib.DoubleSequence.pringsheimTendsto_inv_add_inv`,
  `PaperLib.DoubleSequence.not_pringsheimTendsto_neg_one_pow`,
  `PaperLib.DoubleSequence.tendsto_row_mul_div_sq_add_sq`,
  `PaperLib.DoubleSequence.tendsto_col_mul_div_sq_add_sq`,
  `PaperLib.DoubleSequence.not_pringsheimTendsto_mul_div_sq_add_sq`: concrete witnesses for
  convergence, oscillatory divergence, and equal iterated limits failing Pringsheim convergence.

## References

* A. Pringsheim, *Zur Theorie der zweifach unendlichen Zahlenfolgen*, Math. Ann. **53** (1900),
  289–321, `doi:10.1007/bf01448977`.
* G. H. Hardy, *On the Convergence of Certain Multiple Series*, Proc. London Math. Soc. (2) **1**
  (1904), 124–128, `doi:10.1112/plms/s2-1.1.124`.
* G. M. Robison, *Divergent double sequences and series*, Trans. Amer. Math. Soc. **28** (1926),
  50–73, `doi:10.1090/s0002-9947-1926-1501332-5`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford University Press
  (2000), `doi:10.1093/oso/9780198501657.001.0001`.
* Rahul Mondal, Nesar Hossain, *Rough Statistical Convergence of Double Sequences in
  Probabilistic Normed Spaces*, arXiv:2302.11142 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace PaperLib.DoubleSequence

/-! ### Pringsheim convergence and basic structural API -/

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- A double sequence $x : \mathbb{N} \to \mathbb{N} \to X$ converges in the sense of Pringsheim
to $l \in X$ if $(m, n) \mapsto x(m, n)$ tends to $l$ along `Filter.atTop ×ˢ Filter.atTop`. -/
@[expose] def PringsheimTendsto (x : ℕ → ℕ → X) (l : X) : Prop :=
  Filter.Tendsto (Function.uncurry x) (Filter.atTop ×ˢ Filter.atTop) (𝓝 l)

/-- Definitional unfolding of `PaperLib.DoubleSequence.PringsheimTendsto`. -/
lemma pringsheimTendsto_def (x : ℕ → ℕ → X) (l : X) :
    PringsheimTendsto x l =
      Filter.Tendsto (Function.uncurry x) (Filter.atTop ×ˢ Filter.atTop) (𝓝 l) := rfl

/-- Filter characterization of `PaperLib.DoubleSequence.PringsheimTendsto`. -/
@[simp, grind =]
lemma pringsheimTendsto_iff {x : ℕ → ℕ → X} {l : X} :
    PringsheimTendsto x l ↔
      Filter.Tendsto (Function.uncurry x) (Filter.atTop ×ˢ Filter.atTop) (𝓝 l) := Iff.rfl

/-- In a Hausdorff space $X$, the Pringsheim limit of a double sequence is unique. -/
theorem PringsheimTendsto.unique [T2Space X] {x : ℕ → ℕ → X} {l₁ l₂ : X}
    (h₁ : PringsheimTendsto x l₁) (h₂ : PringsheimTendsto x l₂) : l₁ = l₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A constant double sequence $(m, n) \mapsto c$ converges in the sense of Pringsheim to $c$. -/
theorem pringsheimTendsto_const (c : X) : PringsheimTendsto (fun _ _ ↦ c) c :=
  tendsto_const_nhds

/-- If $x$ converges in the sense of Pringsheim to $l$ and $j, k : \mathbb{N} \to \mathbb{N}$ are
strictly increasing, then the double subsequence $(p, q) \mapsto x(j(p), k(q))$ converges in the
sense of Pringsheim to $l$. -/
theorem PringsheimTendsto.subseq {x : ℕ → ℕ → X} {l : X} (hx : PringsheimTendsto x l)
    {j k : ℕ → ℕ} (hj : StrictMono j) (hk : StrictMono k) :
    PringsheimTendsto (fun p q ↦ x (j p) (k q)) l :=
  hx.comp (hj.tendsto_atTop.prodMap hk.tendsto_atTop)

/-- If $x$ converges in the sense of Pringsheim to $l$, then its diagonal sequence
$n \mapsto x(n, n)$ converges to $l$ along `Filter.atTop`. -/
theorem PringsheimTendsto.tendsto_diag {x : ℕ → ℕ → X} {l : X} (hx : PringsheimTendsto x l) :
    Filter.Tendsto (fun n ↦ x n n) Filter.atTop (𝓝 l) :=
  hx.comp (Filter.tendsto_id.prodMk Filter.tendsto_id)

end Basic

/-! ### Algebraic closure under continuous operations -/

section Algebraic

/-- Sum of two Pringsheim-convergent double sequences in a space with continuous addition. -/
theorem PringsheimTendsto.add {X : Type*} [TopologicalSpace X] [Add X] [ContinuousAdd X]
    {x y : ℕ → ℕ → X} {l₁ l₂ : X} (hx : PringsheimTendsto x l₁) (hy : PringsheimTendsto y l₂) :
    PringsheimTendsto (fun m n ↦ x m n + y m n) (l₁ + l₂) :=
  Filter.Tendsto.add hx hy

/-- Negation of a Pringsheim-convergent double sequence in a space with continuous negation. -/
theorem PringsheimTendsto.neg {X : Type*} [TopologicalSpace X] [Neg X] [ContinuousNeg X]
    {x : ℕ → ℕ → X} {l : X} (hx : PringsheimTendsto x l) :
    PringsheimTendsto (fun m n ↦ -x m n) (-l) :=
  Filter.Tendsto.neg hx

/-- Difference of two Pringsheim-convergent double sequences in a space with continuous
subtraction. -/
theorem PringsheimTendsto.sub {X : Type*} [TopologicalSpace X] [Sub X] [ContinuousSub X]
    {x y : ℕ → ℕ → X} {l₁ l₂ : X} (hx : PringsheimTendsto x l₁) (hy : PringsheimTendsto y l₂) :
    PringsheimTendsto (fun m n ↦ x m n - y m n) (l₁ - l₂) :=
  Filter.Tendsto.sub hx hy

/-- Scalar product of two Pringsheim-convergent double sequences under continuous scalar
multiplication. -/
theorem PringsheimTendsto.smul {R X : Type*} [TopologicalSpace R] [TopologicalSpace X]
    [SMul R X] [ContinuousSMul R X] {c : ℕ → ℕ → R} {x : ℕ → ℕ → X} {r : R} {l : X}
    (hc : PringsheimTendsto c r) (hx : PringsheimTendsto x l) :
    PringsheimTendsto (fun m n ↦ c m n • x m n) (r • l) :=
  Filter.Tendsto.smul hc hx

/-- Constant scalar multiplication of a Pringsheim-convergent double sequence under separately
continuous scalar multiplication. -/
theorem PringsheimTendsto.const_smul {R X : Type*} [TopologicalSpace X] [SMul R X]
    [ContinuousConstSMul R X] (c : R) {x : ℕ → ℕ → X} {l : X} (hx : PringsheimTendsto x l) :
    PringsheimTendsto (fun m n ↦ c • x m n) (c • l) :=
  Filter.Tendsto.const_smul hx c

/-- Product of two Pringsheim-convergent double sequences in a space with continuous
multiplication. -/
theorem PringsheimTendsto.mul {X : Type*} [TopologicalSpace X] [Mul X] [ContinuousMul X]
    {x y : ℕ → ℕ → X} {l₁ l₂ : X} (hx : PringsheimTendsto x l₁) (hy : PringsheimTendsto y l₂) :
    PringsheimTendsto (fun m n ↦ x m n * y m n) (l₁ * l₂) :=
  Filter.Tendsto.mul hx hy

end Algebraic

/-! ### Metric and real $\varepsilon$-$N$ characterizations -/

section MetricCharacterization

/-- Epsilon-index characterization of convergence along `Filter.atTop ×ˢ Filter.atTop` on
$\mathbb{R}$: $f(m, n) \to l$ along `Filter.atTop ×ˢ Filter.atTop` if and only if for every
$\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $|f(m, n) - l| < \varepsilon$ for
all $m, n \ge N$. -/
theorem atTop_prod_atTop_tendsto_iff {f : ℕ × ℕ → ℝ} {l : ℝ} :
    Filter.Tendsto f (Filter.atTop ×ˢ Filter.atTop) (𝓝 l) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |f (m, n) - l| < ε := by
  rw [Metric.tendsto_nhds]
  simp only [Filter.prod_atTop_atTop_eq, Filter.eventually_atTop_prod_self, Real.dist_eq]

/-- Metric $\varepsilon$-$N$ characterization of `DoubleSequence.PringsheimTendsto` in a
pseudometric space. -/
theorem pringsheimTendsto_iff_dist {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → ℕ → X} {l : X} :
    PringsheimTendsto x l ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → dist (x m n) l < ε := by
  rw [pringsheimTendsto_iff, Metric.tendsto_nhds]
  simp only [Filter.prod_atTop_atTop_eq, Filter.eventually_atTop_prod_self,
    Function.uncurry_apply_pair]

/-- Real $\varepsilon$-$N$ characterization of `DoubleSequence.PringsheimTendsto` on
$\mathbb{R}$. -/
theorem pringsheimTendsto_real_iff {x : ℕ → ℕ → ℝ} {l : ℝ} :
    PringsheimTendsto x l ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |x m n - l| < ε :=
  atTop_prod_atTop_tendsto_iff

end MetricCharacterization

/-! ### Iterated-limit and `Filter.limUnder` commutation bridges -/

section IteratedLimits

variable {X : Type*} [TopologicalSpace X] [RegularSpace X]

/-- In a regular topological space $X$, if $x$ converges in the sense of Pringsheim to $l$ and the
column limits $\lim_{i \to \infty} x(i, j) = g(j)$ exist for eventually all $j$, then
$\lim_{j \to \infty} g(j) = l$. -/
theorem PringsheimTendsto.tendsto_col_limit {x : ℕ → ℕ → X} {g : ℕ → X} {l : X}
    (hx : PringsheimTendsto x l)
    (hg : ∀ᶠ j in Filter.atTop, Filter.Tendsto (fun i ↦ x i j) Filter.atTop (𝓝 (g j))) :
    Filter.Tendsto g Filter.atTop (𝓝 l) :=
  Filter.tendsto_iterated_of_tendsto_prod_atTop (f := Function.uncurry x) hx hg

/-- In a regular topological space $X$, if $x$ converges in the sense of Pringsheim to $l$ and the
row limits $\lim_{j \to \infty} x(i, j) = h(i)$ exist for eventually all $i$, then
$\lim_{i \to \infty} h(i) = l$. -/
theorem PringsheimTendsto.tendsto_row_limit {x : ℕ → ℕ → X} {h : ℕ → X} {l : X}
    (hx : PringsheimTendsto x l)
    (hh : ∀ᶠ i in Filter.atTop, Filter.Tendsto (fun j ↦ x i j) Filter.atTop (𝓝 (h i))) :
    Filter.Tendsto h Filter.atTop (𝓝 l) :=
  Filter.tendsto_iterated_of_tendsto_prod_atTop_left (f := Function.uncurry x) hx hh

/-- In a nonempty regular space $X$, if $x$ converges in the sense of Pringsheim to $l$ and every
eventually large column $i \mapsto x(i, j)$ converges, then
$j \mapsto \lim_{i \to \infty} x(i, j)$ converges to $l$ along `Filter.atTop`. -/
theorem PringsheimTendsto.tendsto_limUnder_col [Nonempty X] {x : ℕ → ℕ → X} {l : X}
    (hx : PringsheimTendsto x l)
    (hg : ∀ᶠ j in Filter.atTop, ∃ y, Filter.Tendsto (fun i ↦ x i j) Filter.atTop (𝓝 y)) :
    Filter.Tendsto (fun j ↦ Filter.atTop.limUnder (fun i ↦ x i j)) Filter.atTop (𝓝 l) :=
  Filter.tendsto_limUnder_of_tendsto_prod (f := Function.uncurry x) hx hg

/-- In a nonempty regular space $X$, if $x$ converges in the sense of Pringsheim to $l$ and every
eventually large row $j \mapsto x(i, j)$ converges, then
$i \mapsto \lim_{j \to \infty} x(i, j)$ converges to $l$ along `Filter.atTop`. -/
theorem PringsheimTendsto.tendsto_limUnder_row [Nonempty X] {x : ℕ → ℕ → X} {l : X}
    (hx : PringsheimTendsto x l)
    (hh : ∀ᶠ i in Filter.atTop, ∃ y, Filter.Tendsto (fun j ↦ x i j) Filter.atTop (𝓝 y)) :
    Filter.Tendsto (fun i ↦ Filter.atTop.limUnder (fun j ↦ x i j)) Filter.atTop (𝓝 l) :=
  Filter.tendsto_limUnder_of_tendsto_prod_left (f := Function.uncurry x) hx hh

section Hausdorff

variable [T2Space X] [Nonempty X]

/-- In a nonempty Hausdorff regular space $X$, if $x$ converges in the sense of Pringsheim to $l$
and eventually all columns converge, then the iterated limit
$\lim_{j \to \infty} \lim_{i \to \infty} x(i, j)$ equals $l$. -/
theorem PringsheimTendsto.limUnder_col_eq {x : ℕ → ℕ → X} {l : X}
    (hx : PringsheimTendsto x l)
    (hg : ∀ᶠ j in Filter.atTop, ∃ y, Filter.Tendsto (fun i ↦ x i j) Filter.atTop (𝓝 y)) :
    Filter.atTop.limUnder (fun j ↦ Filter.atTop.limUnder (fun i ↦ x i j)) = l :=
  Filter.limUnder_limUnder_of_tendsto_prod (f := Function.uncurry x) hx hg

/-- In a nonempty Hausdorff regular space $X$, if $x$ converges in the sense of Pringsheim to $l$
and eventually all rows converge, then the iterated limit
$\lim_{i \to \infty} \lim_{j \to \infty} x(i, j)$ equals $l$. -/
theorem PringsheimTendsto.limUnder_row_eq {x : ℕ → ℕ → X} {l : X}
    (hx : PringsheimTendsto x l)
    (hh : ∀ᶠ i in Filter.atTop, ∃ y, Filter.Tendsto (fun j ↦ x i j) Filter.atTop (𝓝 y)) :
    Filter.atTop.limUnder (fun i ↦ Filter.atTop.limUnder (fun j ↦ x i j)) = l :=
  Filter.limUnder_limUnder_of_tendsto_prod_left (f := Function.uncurry x) hx hh

/-- In a nonempty Hausdorff regular space $X$, if $x$ converges in the sense of Pringsheim and
both eventually all columns and eventually all rows converge, then the two iterated limits
$\lim_{j \to \infty} \lim_{i \to \infty} x(i, j)$ and
$\lim_{i \to \infty} \lim_{j \to \infty} x(i, j)$ coincide. -/
theorem PringsheimTendsto.limUnder_comm {x : ℕ → ℕ → X} {l : X}
    (hx : PringsheimTendsto x l)
    (hg : ∀ᶠ j in Filter.atTop, ∃ y, Filter.Tendsto (fun i ↦ x i j) Filter.atTop (𝓝 y))
    (hh : ∀ᶠ i in Filter.atTop, ∃ y, Filter.Tendsto (fun j ↦ x i j) Filter.atTop (𝓝 y)) :
    Filter.atTop.limUnder (fun j ↦ Filter.atTop.limUnder (fun i ↦ x i j)) =
      Filter.atTop.limUnder (fun i ↦ Filter.atTop.limUnder (fun j ↦ x i j)) :=
  Filter.limUnder_limUnder_comm_of_tendsto_prod (f := Function.uncurry x) hx hg hh

end Hausdorff

end IteratedLimits

/-! ### Concrete convergence, divergence, and separation witnesses -/

section Witnesses

/-- Non-vacuity witness for `DoubleSequence.PringsheimTendsto`: the double sequence
$(m, n) \mapsto (m + 1)^{-1} + (n + 1)^{-1}$ converges in the sense of Pringsheim to $0$. -/
theorem pringsheimTendsto_inv_add_inv :
    PringsheimTendsto (fun m n : ℕ ↦ ((m : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹) 0 := by
  have hu : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h0 : (0 : ℝ) + 0 = 0 := zero_add 0
  rw [← h0, pringsheimTendsto_iff]
  exact (hu.comp Filter.tendsto_fst).add (hu.comp Filter.tendsto_snd)

/-- Divergence witness for `DoubleSequence.PringsheimTendsto`: the alternating double sequence
$(m, n) \mapsto (-1)^{m + n}$ has no Pringsheim limit in $\mathbb{R}$. -/
theorem not_pringsheimTendsto_neg_one_pow :
    ¬ ∃ l : ℝ, PringsheimTendsto (fun m n : ℕ ↦ (-1 : ℝ) ^ (m + n)) l := by
  rintro ⟨l, hl⟩
  have h_even : Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (n + n)) Filter.atTop (𝓝 l) :=
    hl.tendsto_diag
  have h_one : Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (n + n)) Filter.atTop (𝓝 1) := by
    refine Filter.Tendsto.congr (fun n ↦ ?_) tendsto_const_nhds
    rw [show n + n = 2 * n by omega, pow_mul]
    norm_num
  have hl1 : l = 1 := tendsto_nhds_unique h_even h_one
  have h_sub : PringsheimTendsto (fun p q : ℕ ↦ (-1 : ℝ) ^ (p + (q + 1))) l :=
    hl.subseq strictMono_id (strictMono_id.add_const 1)
  have h_odd : Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (n + (n + 1))) Filter.atTop (𝓝 l) :=
    h_sub.tendsto_diag
  have h_neg_one : Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (n + (n + 1))) Filter.atTop (𝓝 (-1)) := by
    refine Filter.Tendsto.congr (fun n ↦ ?_) tendsto_const_nhds
    rw [show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hl_neg1 : l = -1 := tendsto_nhds_unique h_odd h_neg_one
  norm_num [hl1] at hl_neg1

/-- For every fixed row $m \in \mathbb{N}$, the double sequence
$(m, n) \mapsto \frac{mn}{m^2 + n^2 + 1}$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_row_mul_div_sq_add_sq (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((m : ℝ) * n) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + 1))
      Filter.atTop (𝓝 0) := by
  have h_inv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_bound : Filter.Tendsto (fun n : ℕ ↦ (2 * (m : ℝ)) / ((n : ℝ) + 1))
      Filter.atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := 2 * (m : ℝ))).mul h_inv
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h_bound
  have hden : (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) - 1),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg ((n : ℝ) - 1)),
    sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]

/-- For every fixed column $n \in \mathbb{N}$, the double sequence
$(m, n) \mapsto \frac{mn}{m^2 + n^2 + 1}$ converges to $0$ as $m \to \infty$. -/
theorem tendsto_col_mul_div_sq_add_sq (n : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) * n) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + 1))
      Filter.atTop (𝓝 0) := by
  simpa only [mul_comm, add_comm ((n : ℝ) ^ 2)] using tendsto_row_mul_div_sq_add_sq n

/-- Separation witness showing that equality of both iterated limits does not imply Pringsheim
convergence: $(m, n) \mapsto \frac{mn}{m^2 + n^2 + 1}$ has both iterated limits equal to $0$, yet
admits no Pringsheim limit in $\mathbb{R}$. -/
theorem not_pringsheimTendsto_mul_div_sq_add_sq :
    ¬ ∃ l : ℝ,
      PringsheimTendsto (fun m n : ℕ ↦ ((m : ℝ) * n) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + 1)) l := by
  rintro ⟨l, hl⟩
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h_diag : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * n) / ((n : ℝ) ^ 2 + (n : ℝ) ^ 2 + 1)) Filter.atTop (𝓝 l) :=
    hl.tendsto_diag
  have h_half_lim : Filter.Tendsto (fun n : ℕ ↦ (2 + ((n : ℝ) ^ 2)⁻¹)⁻¹)
      Filter.atTop (𝓝 (1 / 2)) := by
    have hden : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) + ((n : ℝ) ^ 2)⁻¹) Filter.atTop (𝓝 2) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add hinv
    simpa only [one_div] using hden.inv₀ (by norm_num)
  have h_half : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * n) / ((n : ℝ) ^ 2 + (n : ℝ) ^ 2 + 1)) Filter.atTop (𝓝 (1 / 2)) := by
    refine h_half_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  have hl_half : l = 1 / 2 := tendsto_nhds_unique h_diag h_half
  have h_sub : PringsheimTendsto
      (fun p q : ℕ ↦ ((p : ℝ) * ((2 * q : ℕ) : ℝ)) /
        ((p : ℝ) ^ 2 + ((2 * q : ℕ) : ℝ) ^ 2 + 1)) l :=
    hl.subseq strictMono_id (fun _ _ hab ↦ by omega)
  have h_diag2 : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * ((2 * n : ℕ) : ℝ)) /
        ((n : ℝ) ^ 2 + ((2 * n : ℕ) : ℝ) ^ 2 + 1)) Filter.atTop (𝓝 l) :=
    h_sub.tendsto_diag
  have h_two_fifths_lim : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) * (5 + ((n : ℝ) ^ 2)⁻¹)⁻¹) Filter.atTop (𝓝 (2 / 5)) := by
    have hden : Filter.Tendsto (fun n : ℕ ↦ (5 : ℝ) + ((n : ℝ) ^ 2)⁻¹) Filter.atTop (𝓝 5) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (5 : ℝ))).add hinv
    simpa only [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (hden.inv₀ (by norm_num))
  have h_two_fifths : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * ((2 * n : ℕ) : ℝ)) /
        ((n : ℝ) ^ 2 + ((2 * n : ℕ) : ℝ) ^ 2 + 1)) Filter.atTop (𝓝 (2 / 5)) := by
    refine h_two_fifths_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  have hl_two_fifths : l = 2 / 5 := tendsto_nhds_unique h_diag2 h_two_fifths
  norm_num [hl_half] at hl_two_fifths

end Witnesses

end PaperLib.DoubleSequence
