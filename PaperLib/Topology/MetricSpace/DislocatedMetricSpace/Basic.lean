module

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Dislocated Metric Spaces, Partial Metrics, Zero-Diagonal Reduction, and Completeness

This module develops the foundational theory of Matthews–Hitzler–Seda dislocated metric spaces
$(X, \delta)$, their relationship with partial metrics and ordinary metrics via zeroing the
diagonal, both sequential convergence/completeness notions (zero-convergence and self-convergence),
and separating real and nonnegative real witnesses:

1. **Dislocated metrics and partial metrics**: `PaperLib.DislocatedMetric.IsDislocatedMetric`,
   `PaperLib.DislocatedMetric.IsDislocatedMetric.self_le_two_mul`, comparison with `MetricSpace`,
   and `PaperLib.DislocatedMetric.IsPartialMetric` together with
   `PaperLib.DislocatedMetric.IsPartialMetric.isDislocatedMetric`.
2. **Zero-diagonal metric reduction**: `PaperLib.DislocatedMetric.zeroDiagDist` and the induced
   ordinary metric space `PaperLib.DislocatedMetric.IsDislocatedMetric.zeroDiagMetricSpace`.
3. **Sequential convergence and completeness**: `PaperLib.DislocatedMetric.ConvergesToZero`,
   `PaperLib.DislocatedMetric.IsZeroCauchySeq`, `PaperLib.DislocatedMetric.IsZeroComplete`,
   `PaperLib.DislocatedMetric.ConvergesToSelf`, `PaperLib.DislocatedMetric.IsLimitCauchySeq`,
   `PaperLib.DislocatedMetric.IsSelfComplete`, uniqueness of $0$-limits, self-distance vanishing
   at $0$-limits, implication from self-completeness to $0$-completeness, and bridges with
   `zeroDiagMetricSpace`.
4. **Concrete separating examples**: `PaperLib.DislocatedMetric.scaledAbsMaxDist` on
   $\mathbb{R}_{\ge 0}$ (partial and dislocated when $a, b \ge 0$ and $a + b > 0$, failing when
   $a = b = 0$) and `PaperLib.DislocatedMetric.skewThreeHalvesDist` on $\mathbb{R}$ (a
   $0$-complete and self-complete dislocated metric that is neither a metric nor a partial
   metric).

## Main definitions

- `PaperLib.DislocatedMetric.IsDislocatedMetric`: dislocated metrics (nonnegative, symmetric,
  triangle inequality, zero-distance separation).
- `PaperLib.DislocatedMetric.IsPartialMetric`: Matthews partial metrics.
- `PaperLib.DislocatedMetric.zeroDiagDist`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.zeroDiagMetricSpace`: zero-diagonal reduction and
  induced ordinary metric space.
- `PaperLib.DislocatedMetric.ConvergesToZero`, `PaperLib.DislocatedMetric.IsZeroCauchySeq`,
  `PaperLib.DislocatedMetric.IsZeroComplete`: $0$-convergence, $0$-Cauchy sequences, and
  $0$-completeness.
- `PaperLib.DislocatedMetric.ConvergesToSelf`, `PaperLib.DislocatedMetric.IsLimitCauchySeq`,
  `PaperLib.DislocatedMetric.IsSelfComplete`: self-convergence, limit-Cauchy sequences, and
  self-completeness.
- `PaperLib.DislocatedMetric.scaledAbsMaxDist`, `PaperLib.DislocatedMetric.skewThreeHalvesDist`:
  concrete separating partial-metric and dislocated-metric families.

## Main results

- `PaperLib.DislocatedMetric.isDislocatedMetric_dist`,
  `PaperLib.DislocatedMetric.isDislocatedMetric_iff_metric_of_self_zero`,
  `PaperLib.DislocatedMetric.not_isDislocatedMetric_const_zero`,
  `PaperLib.DislocatedMetric.IsPartialMetric.isDislocatedMetric`.
- `PaperLib.DislocatedMetric.IsDislocatedMetric.zeroDiagDist_le`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.convergesToZero_unique`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.self_eq_zero_of_convergesToZero`,
  `PaperLib.DislocatedMetric.IsSelfComplete.isZeroComplete`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.convergesToZero_iff_tendsto_zeroDiagMetric`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isZeroComplete_iff_completeSpace_zeroDiagMetric`.
- `PaperLib.DislocatedMetric.isPartialMetric_scaledAbsMaxDist`,
  `PaperLib.DislocatedMetric.isDislocatedMetric_scaledAbsMaxDist`,
  `PaperLib.DislocatedMetric.not_isMetric_scaledAbsMaxDist`,
  `PaperLib.DislocatedMetric.not_isDislocatedMetric_scaledAbsMaxDist_zero_zero`,
  `PaperLib.DislocatedMetric.isDislocatedMetric_skewThreeHalvesDist`,
  `PaperLib.DislocatedMetric.not_isMetric_skewThreeHalvesDist`,
  `PaperLib.DislocatedMetric.not_isPartialMetric_skewThreeHalvesDist`,
  `PaperLib.DislocatedMetric.isZeroComplete_skewThreeHalvesDist`,
  `PaperLib.DislocatedMetric.isSelfComplete_skewThreeHalvesDist`.

## References

* S. G. Matthews, *Partial Metric Topology*, Ann. New York Acad. Sci. 728 (1994), 183–197,
  doi:10.1111/j.1749-6632.1994.tb44144.x.
* P. Hitzler and A. K. Seda, *Dislocated Topologies*, J. Electr. Eng. 51 (2000), 3–7.
* P. Hitzler and A. Seda, *Mathematical Aspects of Logic Programming Semantics*, CRC Press,
  Boca Raton, FL, 2011, ISBN:978-1-4398-2961-5.
* E. Karapınar and P. Salimi, *Dislocated metric space to metric spaces with some fixed point
  theorems*, Fixed Point Theory Appl. 2013 (2013), 222, doi:10.1186/1687-1812-2013-222.
* A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York, 2003, doi:10.1007/978-0-387-21593-8.
* Talat Nazir, Sergei Silvestrov, *Generalized Iterated Function System and Common Attractors of
  Generalized Hutchinson Operators in Dislocated Metric Spaces*, arXiv:2306.00729 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology NNReal

namespace PaperLib.DislocatedMetric

/-! ### Dislocated Metrics, Partial Metrics, and Zero-Diagonal Metric Reduction -/

section Definitions

variable {X : Type*}

/-- A function $\delta : X \times X \to \mathbb{R}$ is a *dislocated metric* if it is
nonnegative, $\delta(x, y) = 0 \implies x = y$, $\delta$ is symmetric, and $\delta$ satisfies the
triangle inequality $\delta(x, z) \le \delta(x, y) + \delta(y, z)$. Self-distances $\delta(x, x)$
need not vanish. -/
@[expose]
def IsDislocatedMetric (δ : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ δ x y) ∧ (∀ x y, δ x y = 0 → x = y) ∧
    (∀ x y, δ x y = δ y x) ∧ ∀ x y z, δ x z ≤ δ x y + δ y z

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsDislocatedMetric`. -/
lemma isDislocatedMetric_def (δ : X → X → ℝ) :
    IsDislocatedMetric δ =
      ((∀ x y, 0 ≤ δ x y) ∧ (∀ x y, δ x y = 0 → x = y) ∧
        (∀ x y, δ x y = δ y x) ∧ ∀ x y z, δ x z ≤ δ x y + δ y z) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsDislocatedMetric`. -/
@[grind =]
lemma isDislocatedMetric_iff {δ : X → X → ℝ} :
    IsDislocatedMetric δ ↔
      (∀ x y, 0 ≤ δ x y) ∧ (∀ x y, δ x y = 0 → x = y) ∧
        (∀ x y, δ x y = δ y x) ∧ ∀ x y z, δ x z ≤ δ x y + δ y z := Iff.rfl

/-- Every dislocated metric takes nonnegative values. -/
lemma IsDislocatedMetric.nonneg {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ) (x y : X) :
    0 ≤ δ x y :=
  hδ.1 x y

/-- If a dislocated metric vanishes at $(x, y)$, then $x = y$. -/
lemma IsDislocatedMetric.eq_of_zero {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ) {x y : X}
    (h : δ x y = 0) : x = y :=
  hδ.2.1 x y h

/-- Distinct points in a dislocated metric space have strictly positive distance. -/
lemma IsDislocatedMetric.pos_of_ne {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ) {x y : X}
    (hxy : x ≠ y) : 0 < δ x y :=
  lt_of_le_of_ne (hδ.nonneg x y) (Ne.symm (mt hδ.eq_of_zero hxy))

/-- Symmetry of a dislocated metric. -/
lemma IsDislocatedMetric.symm {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ) (x y : X) :
    δ x y = δ y x :=
  hδ.2.2.1 x y

/-- Triangle inequality of a dislocated metric. -/
lemma IsDislocatedMetric.triangle {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ) (x y z : X) :
    δ x z ≤ δ x y + δ y z :=
  hδ.2.2.2 x y z

/-- Self-distance bound in a dislocated metric space: $\delta(x, x) \le 2\,\delta(x, y)$. -/
theorem IsDislocatedMetric.self_le_two_mul {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ)
    (x y : X) : δ x x ≤ 2 * δ x y := by
  have htri := hδ.triangle x y x
  rw [hδ.symm y x] at htri
  linarith

/-- Every metric space $(X, \mathrm{dist})$ is a dislocated metric space. -/
theorem isDislocatedMetric_dist [MetricSpace X] :
    IsDislocatedMetric (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ eq_of_dist_eq_zero, dist_comm, dist_triangle⟩

/-- When all self-distances vanish, $\delta$ is a dislocated metric if and only if it satisfies
the ordinary metric axioms. -/
theorem isDislocatedMetric_iff_metric_of_self_zero {δ : X → X → ℝ}
    (hself : ∀ x, δ x x = 0) :
    IsDislocatedMetric δ ↔
      (∀ x y, 0 ≤ δ x y) ∧ (∀ x y, δ x y = 0 ↔ x = y) ∧
        (∀ x y, δ x y = δ y x) ∧ ∀ x y z, δ x z ≤ δ x y + δ y z :=
  ⟨fun h ↦ ⟨h.1, fun x y ↦ ⟨h.2.1 x y, fun hxy ↦ hxy ▸ hself x⟩, h.2.2⟩,
    fun h ↦ ⟨h.1, fun x y hxy ↦ (h.2.1 x y).mp hxy, h.2.2⟩⟩

/-- On any nontrivial carrier, the identically zero function is not a dislocated metric. -/
theorem not_isDislocatedMetric_const_zero [Nontrivial X] :
    ¬ IsDislocatedMetric (fun _ _ : X ↦ (0 : ℝ)) := by
  intro hδ
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  exact hxy (hδ.eq_of_zero rfl)

/-- A function $p : X \times X \to \mathbb{R}$ is a *partial metric* if it is nonnegative,
$x = y \iff p(x, x) = p(x, y) = p(y, y)$, $p(x, x) \le p(x, y)$, $p$ is symmetric, and
$p(x, z) \le p(x, y) + p(y, z) - p(y, y)$ for all $x, y, z \in X$. -/
@[expose]
def IsPartialMetric (p : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ (∀ x y, x = y ↔ p x x = p x y ∧ p x y = p y y) ∧
    (∀ x y, p x x ≤ p x y) ∧ (∀ x y, p x y = p y x) ∧
    ∀ x y z, p x z ≤ p x y + p y z - p y y

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsPartialMetric`. -/
lemma isPartialMetric_def (p : X → X → ℝ) :
    IsPartialMetric p =
      ((∀ x y, 0 ≤ p x y) ∧ (∀ x y, x = y ↔ p x x = p x y ∧ p x y = p y y) ∧
        (∀ x y, p x x ≤ p x y) ∧ (∀ x y, p x y = p y x) ∧
        ∀ x y z, p x z ≤ p x y + p y z - p y y) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsPartialMetric`. -/
@[grind =]
lemma isPartialMetric_iff {p : X → X → ℝ} :
    IsPartialMetric p ↔
      (∀ x y, 0 ≤ p x y) ∧ (∀ x y, x = y ↔ p x x = p x y ∧ p x y = p y y) ∧
        (∀ x y, p x x ≤ p x y) ∧ (∀ x y, p x y = p y x) ∧
        ∀ x y z, p x z ≤ p x y + p y z - p y y := Iff.rfl

/-- Every partial metric takes nonnegative values. -/
lemma IsPartialMetric.nonneg {p : X → X → ℝ} (hp : IsPartialMetric p) (x y : X) : 0 ≤ p x y :=
  hp.1 x y

/-- Indiscernibility characterization in a partial metric space:
$x = y \iff p(x, x) = p(x, y) = p(y, y)$. -/
lemma IsPartialMetric.eq_iff {p : X → X → ℝ} (hp : IsPartialMetric p) {x y : X} :
    x = y ↔ p x x = p x y ∧ p x y = p y y :=
  hp.2.1 x y

/-- Small self-distance property of a partial metric: $p(x, x) \le p(x, y)$. -/
lemma IsPartialMetric.self_le {p : X → X → ℝ} (hp : IsPartialMetric p) (x y : X) :
    p x x ≤ p x y :=
  hp.2.2.1 x y

/-- Symmetry of a partial metric. -/
lemma IsPartialMetric.symm {p : X → X → ℝ} (hp : IsPartialMetric p) (x y : X) :
    p x y = p y x :=
  hp.2.2.2.1 x y

/-- Partial metric triangle inequality: $p(x, z) \le p(x, y) + p(y, z) - p(y, y)$. -/
lemma IsPartialMetric.triangle {p : X → X → ℝ} (hp : IsPartialMetric p) (x y z : X) :
    p x z ≤ p x y + p y z - p y y :=
  hp.2.2.2.2 x y z

/-- Every partial metric is a dislocated metric. -/
theorem IsPartialMetric.isDislocatedMetric {p : X → X → ℝ} (hp : IsPartialMetric p) :
    IsDislocatedMetric p := by
  refine ⟨hp.nonneg, fun x y hxy ↦ ?_, hp.symm, fun x y z ↦ ?_⟩
  · have hxx : p x x = 0 := le_antisymm (by linarith [hp.self_le x y]) (hp.nonneg x x)
    have hyx : p y x = 0 := by rw [hp.symm y x, hxy]
    have hyy : p y y = 0 := le_antisymm (by linarith [hp.self_le y x]) (hp.nonneg y y)
    exact hp.eq_iff.mpr ⟨by linarith, by linarith⟩
  · linarith [hp.triangle x y z, hp.nonneg y y]

/-- The zero-diagonal modification of $\delta$: $0$ on the diagonal $x = y$, and $\delta(x, y)$
when $x \ne y$. -/
@[expose]
noncomputable def zeroDiagDist (δ : X → X → ℝ) (x y : X) : ℝ := by
  classical exact if x = y then 0 else δ x y

/-- Definitional unfolding of `PaperLib.DislocatedMetric.zeroDiagDist`. -/
lemma zeroDiagDist_def (δ : X → X → ℝ) (x y : X) :
    zeroDiagDist δ x y = by classical exact if x = y then 0 else δ x y := rfl

/-- On the diagonal, `PaperLib.DislocatedMetric.zeroDiagDist` vanishes. -/
@[simp]
lemma zeroDiagDist_self (δ : X → X → ℝ) (x : X) : zeroDiagDist δ x x = 0 := by
  classical
  change (if x = x then (0 : ℝ) else δ x x) = 0
  simp

/-- Off the diagonal, `PaperLib.DislocatedMetric.zeroDiagDist` agrees with $\delta$. -/
lemma zeroDiagDist_of_ne {δ : X → X → ℝ} {x y : X} (hxy : x ≠ y) :
    zeroDiagDist δ x y = δ x y := by
  classical
  change (if x = y then (0 : ℝ) else δ x y) = δ x y
  simp [hxy]

/-- The zero-diagonal distance is pointwise bounded above by any dislocated metric $\delta$. -/
theorem IsDislocatedMetric.zeroDiagDist_le {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ)
    (x y : X) : zeroDiagDist δ x y ≤ δ x y := by
  by_cases hxy : x = y
  · subst hxy
    simpa [zeroDiagDist_self] using hδ.nonneg x x
  · rw [zeroDiagDist_of_ne hxy]

/-- Nonnegativity of `PaperLib.DislocatedMetric.zeroDiagDist` for a dislocated metric. -/
lemma IsDislocatedMetric.zeroDiagDist_nonneg {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ)
    (x y : X) : 0 ≤ zeroDiagDist δ x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [zeroDiagDist_self]
  · rw [zeroDiagDist_of_ne hxy]
    exact hδ.nonneg x y

/-- Symmetry of `PaperLib.DislocatedMetric.zeroDiagDist` for a dislocated metric. -/
lemma IsDislocatedMetric.zeroDiagDist_comm {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ)
    (x y : X) : zeroDiagDist δ x y = zeroDiagDist δ y x := by
  by_cases hxy : x = y
  · subst hxy
    rfl
  · rw [zeroDiagDist_of_ne hxy, zeroDiagDist_of_ne (Ne.symm hxy), hδ.symm x y]

/-- Vanishing of `PaperLib.DislocatedMetric.zeroDiagDist` implies equality of points. -/
lemma IsDislocatedMetric.eq_of_zeroDiagDist_eq_zero {δ : X → X → ℝ}
    (hδ : IsDislocatedMetric δ) {x y : X} (h : zeroDiagDist δ x y = 0) : x = y := by
  by_contra hxy
  rw [zeroDiagDist_of_ne hxy] at h
  exact hxy (hδ.eq_of_zero h)

/-- Triangle inequality for `PaperLib.DislocatedMetric.zeroDiagDist` of a dislocated metric. -/
lemma IsDislocatedMetric.zeroDiagDist_triangle {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ)
    (x y z : X) : zeroDiagDist δ x z ≤ zeroDiagDist δ x y + zeroDiagDist δ y z := by
  by_cases hxz : x = z
  · subst hxz
    rw [zeroDiagDist_self]
    exact add_nonneg (hδ.zeroDiagDist_nonneg x y) (hδ.zeroDiagDist_nonneg y x)
  · rw [zeroDiagDist_of_ne hxz]
    by_cases hxy : x = y
    · subst hxy
      rw [zeroDiagDist_self, zero_add, zeroDiagDist_of_ne hxz]
    · by_cases hyz : y = z
      · subst hyz
        rw [zeroDiagDist_self, add_zero, zeroDiagDist_of_ne hxz]
      · rw [zeroDiagDist_of_ne hxy, zeroDiagDist_of_ne hyz]
        exact hδ.triangle x y z

/-- The ordinary `MetricSpace` structure on $X$ induced by the zero-diagonal distance
`PaperLib.DislocatedMetric.zeroDiagDist δ` of a dislocated metric $\delta$. -/
@[expose, instance_reducible]
noncomputable def IsDislocatedMetric.zeroDiagMetricSpace {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) : MetricSpace X where
  dist := zeroDiagDist δ
  dist_self := zeroDiagDist_self δ
  dist_comm := IsDislocatedMetric.zeroDiagDist_comm hd
  dist_triangle := IsDislocatedMetric.zeroDiagDist_triangle hd
  edist := fun x y ↦ ENNReal.ofReal (zeroDiagDist δ x y)
  edist_dist := fun _ _ ↦ rfl
  eq_of_dist_eq_zero := IsDislocatedMetric.eq_of_zeroDiagDist_eq_zero hd

/-- Explicit distance formula for
`PaperLib.DislocatedMetric.IsDislocatedMetric.zeroDiagMetricSpace`. -/
@[simp]
lemma IsDislocatedMetric.zeroDiagMetricSpace_dist {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (x y : X) : @dist X hd.zeroDiagMetricSpace.toDist x y = zeroDiagDist δ x y := rfl

end Definitions

/-! ### Sequential Convergence, Cauchy Sequences, and Completeness -/

section Sequences

variable {X : Type*}

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, \delta)$ *$0$-converges* to $l \in X$ if
$\lim_{n \to \infty} \delta(x_n, l) = 0$. -/
@[expose]
def ConvergesToZero (δ : X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ δ (x n) l) atTop (nhds 0)

/-- Definitional unfolding of `PaperLib.DislocatedMetric.ConvergesToZero`. -/
lemma convergesToZero_def (δ : X → X → ℝ) (x : ℕ → X) (l : X) :
    ConvergesToZero δ x l = Tendsto (fun n ↦ δ (x n) l) atTop (nhds 0) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.ConvergesToZero`. -/
@[grind =]
lemma convergesToZero_iff {δ : X → X → ℝ} {x : ℕ → X} {l : X} :
    ConvergesToZero δ x l ↔ Tendsto (fun n ↦ δ (x n) l) atTop (nhds 0) := Iff.rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, \delta)$ is *$0$-Cauchy* if for every
$\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $\delta(x_m, x_n) < \varepsilon$ for
all $m, n \ge N$. -/
@[expose]
def IsZeroCauchySeq (δ : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, δ (x m) (x n) < ε

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsZeroCauchySeq`. -/
lemma isZeroCauchySeq_def (δ : X → X → ℝ) (x : ℕ → X) :
    IsZeroCauchySeq δ x = (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, δ (x m) (x n) < ε) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsZeroCauchySeq`. -/
@[grind =]
lemma isZeroCauchySeq_iff {δ : X → X → ℝ} {x : ℕ → X} :
    IsZeroCauchySeq δ x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, δ (x m) (x n) < ε := Iff.rfl

/-- $(X, \delta)$ is *$0$-complete* if every $0$-Cauchy sequence in $(X, \delta)$ $0$-converges
to some limit $l \in X$. -/
@[expose]
def IsZeroComplete (δ : X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, IsZeroCauchySeq δ x → ∃ l : X, ConvergesToZero δ x l

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsZeroComplete`. -/
lemma isZeroComplete_def (δ : X → X → ℝ) :
    IsZeroComplete δ = (∀ x : ℕ → X, IsZeroCauchySeq δ x → ∃ l : X, ConvergesToZero δ x l) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsZeroComplete`. -/
@[grind =]
lemma isZeroComplete_iff {δ : X → X → ℝ} :
    IsZeroComplete δ ↔ ∀ x : ℕ → X, IsZeroCauchySeq δ x → ∃ l : X, ConvergesToZero δ x l :=
  Iff.rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, \delta)$ *self-converges* to $l \in X$ if
$\lim_{n \to \infty} \delta(x_n, l) = \delta(l, l)$. -/
@[expose]
def ConvergesToSelf (δ : X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ δ (x n) l) atTop (nhds (δ l l))

/-- Definitional unfolding of `PaperLib.DislocatedMetric.ConvergesToSelf`. -/
lemma convergesToSelf_def (δ : X → X → ℝ) (x : ℕ → X) (l : X) :
    ConvergesToSelf δ x l = Tendsto (fun n ↦ δ (x n) l) atTop (nhds (δ l l)) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.ConvergesToSelf`. -/
@[grind =]
lemma convergesToSelf_iff {δ : X → X → ℝ} {x : ℕ → X} {l : X} :
    ConvergesToSelf δ x l ↔ Tendsto (fun n ↦ δ (x n) l) atTop (nhds (δ l l)) := Iff.rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, \delta)$ is *limit-Cauchy* if there exists
$L \in \mathbb{R}$ such that $\lim_{m, n \to \infty} \delta(x_m, x_n) = L$. -/
@[expose]
def IsLimitCauchySeq (δ : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∃ L : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |δ (x m) (x n) - L| < ε

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsLimitCauchySeq`. -/
lemma isLimitCauchySeq_def (δ : X → X → ℝ) (x : ℕ → X) :
    IsLimitCauchySeq δ x =
      (∃ L : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |δ (x m) (x n) - L| < ε) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsLimitCauchySeq`. -/
@[grind =]
lemma isLimitCauchySeq_iff {δ : X → X → ℝ} {x : ℕ → X} :
    IsLimitCauchySeq δ x ↔
      ∃ L : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |δ (x m) (x n) - L| < ε := Iff.rfl

/-- $(X, \delta)$ is *self-complete* if whenever $\lim_{m, n \to \infty} \delta(x_m, x_n) = L$,
there exists $l \in X$ to which $(x_n)$ self-converges with $\delta(l, l) = L$. -/
@[expose]
def IsSelfComplete (δ : X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, ∀ L : ℝ,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |δ (x m) (x n) - L| < ε) →
    ∃ l : X, ConvergesToSelf δ x l ∧ δ l l = L

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsSelfComplete`. -/
lemma isSelfComplete_def (δ : X → X → ℝ) :
    IsSelfComplete δ =
      (∀ x : ℕ → X, ∀ L : ℝ,
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |δ (x m) (x n) - L| < ε) →
        ∃ l : X, ConvergesToSelf δ x l ∧ δ l l = L) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsSelfComplete`. -/
@[grind =]
lemma isSelfComplete_iff {δ : X → X → ℝ} :
    IsSelfComplete δ ↔
      ∀ x : ℕ → X, ∀ L : ℝ,
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |δ (x m) (x n) - L| < ε) →
        ∃ l : X, ConvergesToSelf δ x l ∧ δ l l = L := Iff.rfl

/-- Any limit-Cauchy sequence in a self-complete space admits a self-convergent limit. -/
theorem IsSelfComplete.exists_convergesToSelf {δ : X → X → ℝ} (hcomp : IsSelfComplete δ)
    {x : ℕ → X} (hx : IsLimitCauchySeq δ x) : ∃ l : X, ConvergesToSelf δ x l := by
  rcases hx with ⟨L, hL⟩
  rcases hcomp x L hL with ⟨l, hl, _⟩
  exact ⟨l, hl⟩

/-- $\varepsilon$-$N$ characterization of $0$-convergence in a dislocated metric space. -/
theorem IsDislocatedMetric.convergesToZero_iff_eps {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ)
    {x : ℕ → X} {l : X} :
    ConvergesToZero δ x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, δ (x n) l < ε := by
  rw [convergesToZero_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ.nonneg (x n) l)] at hdist
    exact hdist
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ.nonneg (x n) l)]
    exact hN n hn

/-- Limits of $0$-convergent sequences in a dislocated metric space are unique. -/
theorem IsDislocatedMetric.convergesToZero_unique {δ : X → X → ℝ} (hδ : IsDislocatedMetric δ)
    {x : ℕ → X} {l₁ l₂ : X} (hl₁ : ConvergesToZero δ x l₁) (hl₂ : ConvergesToZero δ x l₂) :
    l₁ = l₂ := by
  by_contra hne
  have hpos : 0 < δ l₁ l₂ := hδ.pos_of_ne hne
  have hε : 0 < δ l₁ l₂ / 3 := div_pos hpos (by norm_num)
  rcases hδ.convergesToZero_iff_eps.mp hl₁ _ hε with ⟨N₁, hN₁⟩
  rcases hδ.convergesToZero_iff_eps.mp hl₂ _ hε with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have h1 : δ (x N) l₁ < δ l₁ l₂ / 3 := hN₁ N (le_max_left _ _)
  have h2 : δ (x N) l₂ < δ l₁ l₂ / 3 := hN₂ N (le_max_right _ _)
  have htri : δ l₁ l₂ ≤ δ l₁ (x N) + δ (x N) l₂ := hδ.triangle l₁ (x N) l₂
  rw [hδ.symm l₁ (x N)] at htri
  linarith

/-- The self-distance of any $0$-limit in a dislocated metric space vanishes. -/
theorem IsDislocatedMetric.self_eq_zero_of_convergesToZero {δ : X → X → ℝ}
    (hδ : IsDislocatedMetric δ) {x : ℕ → X} {l : X} (hx : ConvergesToZero δ x l) :
    δ l l = 0 := by
  refine le_antisymm ?_ (hδ.nonneg l l)
  have hmul : Tendsto (fun n ↦ 2 * δ (x n) l) atTop (nhds 0) := by
    simpa using hx.const_mul 2
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hmul fun n ↦ ?_
  have hbound := hδ.self_le_two_mul l (x n)
  rwa [hδ.symm l (x n)] at hbound

/-- Every $0$-convergent sequence in a dislocated metric space is $0$-Cauchy. -/
theorem IsDislocatedMetric.isZeroCauchySeq_of_convergesToZero {δ : X → X → ℝ}
    (hδ : IsDislocatedMetric δ) {x : ℕ → X} {l : X} (hx : ConvergesToZero δ x l) :
    IsZeroCauchySeq δ x := by
  intro ε hε
  rcases hδ.convergesToZero_iff_eps.mp hx (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have htri : δ (x m) (x n) ≤ δ (x m) l + δ l (x n) := hδ.triangle (x m) l (x n)
  rw [hδ.symm l (x n)] at htri
  linarith [hN m hm, hN n hn]

/-- A self-convergent sequence whose limit has vanishing self-distance is $0$-convergent. -/
theorem IsDislocatedMetric.convergesToZero_of_self {δ : X → X → ℝ}
    (hδ : IsDislocatedMetric δ) {x : ℕ → X} {l : X}
    (hs : ConvergesToSelf δ x l) (hll : δ l l = 0) : ConvergesToZero δ x l := by
  refine hδ.convergesToZero_iff_eps.mpr fun ε hε ↦ ?_
  rcases Metric.tendsto_atTop.mp hs ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rwa [hll, Real.dist_eq, sub_zero, abs_of_nonneg (hδ.nonneg (x n) l)] at hdist

/-- Every $0$-convergent sequence in a dislocated metric space also self-converges. -/
theorem IsDislocatedMetric.convergesToSelf_of_convergesToZero {δ : X → X → ℝ}
    (hδ : IsDislocatedMetric δ) {x : ℕ → X} {l : X} (hx : ConvergesToZero δ x l) :
    ConvergesToSelf δ x l := by
  rwa [convergesToSelf_iff, hδ.self_eq_zero_of_convergesToZero hx]

/-- Every self-complete dislocated metric space is $0$-complete. -/
theorem IsSelfComplete.isZeroComplete {δ : X → X → ℝ} (hcomp : IsSelfComplete δ)
    (hδ : IsDislocatedMetric δ) : IsZeroComplete δ := by
  intro x hx
  have hlim : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |δ (x m) (x n) - 0| < ε := by
    intro ε hε
    rcases hx ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [sub_zero, abs_of_nonneg (hδ.nonneg (x m) (x n))]
    exact hN m hm n hn
  rcases hcomp x 0 hlim with ⟨l, hl, hll⟩
  exact ⟨l, hδ.convergesToZero_of_self hl hll⟩

/-- A sequence $0$-converges to $l$ in $(X, \delta)$ if and only if it converges to $l$ in the
induced zero-diagonal metric space
`PaperLib.DislocatedMetric.IsDislocatedMetric.zeroDiagMetricSpace` and $\delta(l, l) = 0$. -/
theorem IsDislocatedMetric.convergesToZero_iff_tendsto_zeroDiagMetric {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {x : ℕ → X} {l : X} :
    ConvergesToZero δ x l ↔
      @Tendsto ℕ X x atTop (@nhds X hd.zeroDiagMetricSpace.toUniformSpace.toTopologicalSpace l) ∧
        δ l l = 0 := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  constructor
  · intro hx
    have hll : δ l l = 0 := hd.self_eq_zero_of_convergesToZero hx
    refine ⟨?_, hll⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
      (fun _ ↦ dist_nonneg) (fun n ↦ hd.zeroDiagDist_le (x n) l)
  · rintro ⟨ht, hll⟩
    rw [tendsto_iff_dist_tendsto_zero] at ht
    have heq : (fun n ↦ δ (x n) l) = fun n ↦ dist (x n) l := by
      funext n
      by_cases hn : x n = l
      · subst hn
        simp [hll]
      · exact (zeroDiagDist_of_ne hn).symm
    rw [convergesToZero_iff, heq]
    exact ht

/-- A dislocated metric space $(X, \delta)$ is $0$-complete if and only if its induced
zero-diagonal metric space `PaperLib.DislocatedMetric.IsDislocatedMetric.zeroDiagMetricSpace` is
complete. -/
theorem IsDislocatedMetric.isZeroComplete_iff_completeSpace_zeroDiagMetric {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) :
    IsZeroComplete δ ↔ @CompleteSpace X hd.zeroDiagMetricSpace.toUniformSpace := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  constructor
  · intro hcomp
    refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
    by_cases hconst : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, x m = x n
    · rcases hconst with ⟨N, hN⟩
      refine ⟨x N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
      simpa [hN n hn N le_rfl] using hε
    · push Not at hconst
      have hzc : IsZeroCauchySeq δ x := by
        intro ε hε
        rcases Metric.cauchySeq_iff.mp hx (ε / 2) (half_pos hε) with ⟨N, hN⟩
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        by_cases hmn : x m = x n
        · rcases hconst N with ⟨p, hp, q, hq, hpq⟩
          have hk : ∃ k ≥ N, x m ≠ x k := by
            by_cases hmp : x m = x p
            · exact ⟨q, hq, fun hmq ↦ hpq (hmp.symm.trans hmq)⟩
            · exact ⟨p, hp, hmp⟩
          rcases hk with ⟨k, hk, hmk⟩
          have hnk : x k ≠ x n := fun hkn ↦ hmk (hmn.trans hkn.symm)
          have htri : δ (x m) (x n) ≤ δ (x m) (x k) + δ (x k) (x n) :=
            hd.triangle (x m) (x k) (x n)
          rw [← zeroDiagDist_of_ne (δ := δ) hmk, ← zeroDiagDist_of_ne (δ := δ) hnk] at htri
          have h1 : zeroDiagDist δ (x m) (x k) < ε / 2 := hN m hm k hk
          have h2 : zeroDiagDist δ (x k) (x n) < ε / 2 := hN k hk n hn
          linarith
        · rw [← zeroDiagDist_of_ne (δ := δ) hmn]
          have h1 : zeroDiagDist δ (x m) (x n) < ε / 2 := hN m hm n hn
          linarith
      rcases hcomp x hzc with ⟨l, hl⟩
      exact ⟨l, (hd.convergesToZero_iff_tendsto_zeroDiagMetric.mp hl).1⟩
  · intro hcomp x hx
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases hx ε hε with ⟨N, hN⟩
      exact ⟨N, fun m hm n hn ↦ (hd.zeroDiagDist_le (x m) (x n)).trans_lt (hN m hm n hn)⟩
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨l, hl⟩
    have hll : δ l l = 0 := by
      refine le_antisymm ?_ (hd.nonneg l l)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      by_cases hev : ∃ N : ℕ, ∀ n ≥ N, x n = l
      · rcases hev with ⟨N, hN⟩
        rcases hx ε hε with ⟨M, hM⟩
        let K := max N M
        have hK : x K = l := hN K (le_max_left _ _)
        have hlt := hM K (le_max_right _ _) K (le_max_right _ _)
        rw [hK] at hlt
        exact hlt.le
      · push Not at hev
        rcases Metric.tendsto_atTop.mp hl (ε / 2) (half_pos hε) with ⟨N, hN⟩
        rcases hev N with ⟨n, hn, hnl⟩
        have hlt : zeroDiagDist δ (x n) l < ε / 2 := hN n hn
        rw [zeroDiagDist_of_ne hnl] at hlt
        have hself := hd.self_le_two_mul l (x n)
        rw [hd.symm l (x n)] at hself
        linarith
    exact ⟨l, hd.convergesToZero_iff_tendsto_zeroDiagMetric.mpr ⟨hl, hll⟩⟩

end Sequences

/-! ### Concrete Separating Examples -/

/-- Weighted $\ell^1$/maximum partial-metric family on $\mathbb{R}_{\ge 0}$:
$p_{a, b}(x, y) = a\,|x - y| + b\,\max(x, y)$. -/
@[expose]
def scaledAbsMaxDist (a b : ℝ) (x y : ℝ≥0) : ℝ :=
  a * |(x : ℝ) - y| + b * max (x : ℝ) y

/-- Definitional unfolding of `PaperLib.DislocatedMetric.scaledAbsMaxDist`. -/
lemma scaledAbsMaxDist_def (a b : ℝ) (x y : ℝ≥0) :
    scaledAbsMaxDist a b x y = a * |(x : ℝ) - y| + b * max (x : ℝ) y := rfl

/-- Pointwise formula for `PaperLib.DislocatedMetric.scaledAbsMaxDist`. -/
@[grind =]
lemma scaledAbsMaxDist_apply (a b : ℝ) (x y : ℝ≥0) :
    scaledAbsMaxDist a b x y = a * |(x : ℝ) - y| + b * max (x : ℝ) y := rfl

/-- Whenever $a, b \ge 0$ and $a + b > 0$, `PaperLib.DislocatedMetric.scaledAbsMaxDist a b` is a
partial metric on $\mathbb{R}_{\ge 0}$. -/
theorem isPartialMetric_scaledAbsMaxDist {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : IsPartialMetric (scaledAbsMaxDist a b) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ⟨?_, ?_⟩, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · have hmax : 0 ≤ max (x : ℝ) y := le_trans x.val_nonneg (le_max_left _ _)
    exact add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb hmax)
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    simp only [scaledAbsMaxDist_apply, sub_self, abs_zero, mul_zero, zero_add,
      max_self] at h1 h2
    rcases hb.eq_or_lt with rfl | hbpos
    · have hapos : 0 < a := by linarith
      simp only [zero_mul, add_zero] at h1
      have habs : |(x : ℝ) - y| = 0 := (mul_eq_zero.mp h1.symm).resolve_left hapos.ne'
      exact NNReal.eq (sub_eq_zero.mp (abs_eq_zero.mp habs))
    · have ha_nonneg : 0 ≤ a * |(x : ℝ) - y| := mul_nonneg ha (abs_nonneg _)
      have hbx : b * max (x : ℝ) y ≤ b * (x : ℝ) := by linarith
      have hby : b * max (x : ℝ) y ≤ b * (y : ℝ) := by linarith
      have hx_ge : max (x : ℝ) y ≤ x := (mul_le_mul_iff_right₀ hbpos).mp hbx
      have hy_ge : max (x : ℝ) y ≤ y := (mul_le_mul_iff_right₀ hbpos).mp hby
      exact NNReal.eq (le_antisymm ((le_max_left _ _).trans hy_ge)
        ((le_max_right _ _).trans hx_ge))
  · simp only [scaledAbsMaxDist_apply, sub_self, abs_zero, mul_zero, zero_add, max_self]
    have h1 : b * x ≤ b * max (x : ℝ) y := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
    have h2 : 0 ≤ a * |(x : ℝ) - y| := mul_nonneg ha (abs_nonneg _)
    linarith
  · simp only [scaledAbsMaxDist_apply, abs_sub_comm (x : ℝ) y, max_comm (x : ℝ) y]
  · simp only [scaledAbsMaxDist_apply, sub_self, abs_zero, mul_zero, zero_add, max_self]
    have habs : |(x : ℝ) - z| ≤ |(x : ℝ) - y| + |(y : ℝ) - z| := abs_sub_le _ _ _
    have ha_ineq : a * |(x : ℝ) - z| ≤ a * |(x : ℝ) - y| + a * |(y : ℝ) - z| := by
      simpa [mul_add] using mul_le_mul_of_nonneg_left habs ha
    have hmax_ineq : max (x : ℝ) z + y ≤ max (x : ℝ) y + max (y : ℝ) z := by
      rcases le_total (x : ℝ) z with hxz | hzx
      · rw [max_eq_right hxz]
        linarith [le_max_right (x : ℝ) y, le_max_right (y : ℝ) z]
      · rw [max_eq_left hzx]
        linarith [le_max_left (x : ℝ) y, le_max_left (y : ℝ) z]
    have hb_ineq : b * max (x : ℝ) z ≤ b * max (x : ℝ) y + b * max (y : ℝ) z - b * y := by
      have hmul := mul_le_mul_of_nonneg_left hmax_ineq hb
      linarith
    linarith

/-- Whenever $a, b \ge 0$ and $a + b > 0$, `PaperLib.DislocatedMetric.scaledAbsMaxDist a b` is a
dislocated metric on $\mathbb{R}_{\ge 0}$. -/
theorem isDislocatedMetric_scaledAbsMaxDist {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : IsDislocatedMetric (scaledAbsMaxDist a b) :=
  (isPartialMetric_scaledAbsMaxDist ha hb hab).isDislocatedMetric

/-- Whenever $b > 0$, `PaperLib.DislocatedMetric.scaledAbsMaxDist a b` is not a metric on
$\mathbb{R}_{\ge 0}$, since $\delta_{a, b}(1, 1) = b \ne 0$. -/
theorem not_isMetric_scaledAbsMaxDist {a b : ℝ} (hb : 0 < b) :
    ¬ ((∀ x y : ℝ≥0, 0 ≤ scaledAbsMaxDist a b x y) ∧
      (∀ x y : ℝ≥0, scaledAbsMaxDist a b x y = 0 ↔ x = y) ∧
      (∀ x y : ℝ≥0, scaledAbsMaxDist a b x y = scaledAbsMaxDist a b y x) ∧
      ∀ x y z : ℝ≥0,
        scaledAbsMaxDist a b x z ≤ scaledAbsMaxDist a b x y + scaledAbsMaxDist a b y z) := by
  rintro ⟨_, hzero, _⟩
  have h1 := (hzero 1 1).mpr rfl
  simp only [scaledAbsMaxDist_apply, NNReal.coe_one, sub_self, abs_zero, mul_zero, zero_add,
    max_self, mul_one] at h1
  exact hb.ne' h1

/-- At $(a, b) = (0, 0)$, `PaperLib.DislocatedMetric.scaledAbsMaxDist 0 0` vanishes identically
and is not a dislocated metric on $\mathbb{R}_{\ge 0}$. -/
theorem not_isDislocatedMetric_scaledAbsMaxDist_zero_zero :
    ¬ IsDislocatedMetric (scaledAbsMaxDist 0 0) := by
  have heq : scaledAbsMaxDist 0 0 = fun _ _ : ℝ≥0 ↦ (0 : ℝ) := by
    funext x y
    simp [scaledAbsMaxDist_apply]
  rw [heq]
  exact not_isDislocatedMetric_const_zero

/-- The skew $3/2$-diagonal distance on $\mathbb{R}$: $\delta_{3/2}(x, x) = \frac{3}{2}|x|$ on
the diagonal and $\delta_{3/2}(x, y) = |x| + |y|$ for $x \ne y$. -/
@[expose]
noncomputable def skewThreeHalvesDist (x y : ℝ) : ℝ := by
  classical exact if x = y then (3 / 2 : ℝ) * |x| else |x| + |y|

/-- Definitional unfolding of `PaperLib.DislocatedMetric.skewThreeHalvesDist`. -/
lemma skewThreeHalvesDist_def (x y : ℝ) :
    skewThreeHalvesDist x y = by
      classical exact if x = y then (3 / 2 : ℝ) * |x| else |x| + |y| := rfl

/-- Diagonal formula for `PaperLib.DislocatedMetric.skewThreeHalvesDist`. -/
@[simp]
lemma skewThreeHalvesDist_self (x : ℝ) : skewThreeHalvesDist x x = (3 / 2 : ℝ) * |x| := by
  classical
  change (if x = x then (3 / 2 : ℝ) * |x| else |x| + |x|) = (3 / 2 : ℝ) * |x|
  simp

/-- Off-diagonal formula for `PaperLib.DislocatedMetric.skewThreeHalvesDist`. -/
lemma skewThreeHalvesDist_of_ne {x y : ℝ} (hxy : x ≠ y) :
    skewThreeHalvesDist x y = |x| + |y| := by
  classical
  change (if x = y then (3 / 2 : ℝ) * |x| else |x| + |y|) = |x| + |y|
  simp [hxy]

private lemma abs_le_skewThreeHalvesDist_left (x y : ℝ) : |x| ≤ skewThreeHalvesDist x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [skewThreeHalvesDist_self]
    linarith [abs_nonneg x]
  · rw [skewThreeHalvesDist_of_ne hxy]
    linarith [abs_nonneg y]

private lemma abs_le_skewThreeHalvesDist_right (x y : ℝ) : |y| ≤ skewThreeHalvesDist x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [skewThreeHalvesDist_self]
    linarith [abs_nonneg x]
  · rw [skewThreeHalvesDist_of_ne hxy]
    linarith [abs_nonneg x]

/-- `PaperLib.DislocatedMetric.skewThreeHalvesDist` is a dislocated metric on $\mathbb{R}$. -/
theorem isDislocatedMetric_skewThreeHalvesDist : IsDislocatedMetric skewThreeHalvesDist := by
  refine ⟨fun x y ↦ ?_, fun x y hxy ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact le_trans (abs_nonneg x) (abs_le_skewThreeHalvesDist_left x y)
  · by_contra hne
    rw [skewThreeHalvesDist_of_ne hne] at hxy
    have hx : x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x, abs_nonneg y])
    have hy : y = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x, abs_nonneg y])
    exact hne (hx.trans hy.symm)
  · by_cases hxy : x = y
    · subst hxy
      rfl
    · rw [skewThreeHalvesDist_of_ne hxy, skewThreeHalvesDist_of_ne (Ne.symm hxy), add_comm]
  · by_cases hxz : x = z
    · subst hxz
      rw [skewThreeHalvesDist_self]
      by_cases hxy : x = y
      · subst hxy
        rw [skewThreeHalvesDist_self]
        linarith [abs_nonneg x]
      · rw [skewThreeHalvesDist_of_ne hxy, skewThreeHalvesDist_of_ne (Ne.symm hxy)]
        linarith [abs_nonneg x, abs_nonneg y]
    · rw [skewThreeHalvesDist_of_ne hxz]
      exact add_le_add (abs_le_skewThreeHalvesDist_left x y)
        (abs_le_skewThreeHalvesDist_right y z)

/-- `PaperLib.DislocatedMetric.skewThreeHalvesDist` does not satisfy the ordinary metric axioms
on $\mathbb{R}$, since $\delta_{3/2}(1, 1) = 3/2 \ne 0$. -/
theorem not_isMetric_skewThreeHalvesDist :
    ¬ ((∀ x y, 0 ≤ skewThreeHalvesDist x y) ∧
      (∀ x y, skewThreeHalvesDist x y = 0 ↔ x = y) ∧
      (∀ x y, skewThreeHalvesDist x y = skewThreeHalvesDist y x) ∧
      ∀ x y z, skewThreeHalvesDist x z ≤ skewThreeHalvesDist x y + skewThreeHalvesDist y z) := by
  rintro ⟨_, hzero, _⟩
  have h1 := (hzero 1 1).mpr rfl
  norm_num [skewThreeHalvesDist_self] at h1

/-- There is no `MetricSpace ℝ` structure whose distance function equals
`PaperLib.DislocatedMetric.skewThreeHalvesDist`. -/
theorem not_exists_metricSpace_skewThreeHalvesDist :
    ¬ ∃ m : MetricSpace ℝ, ∀ x y, m.dist x y = skewThreeHalvesDist x y := by
  rintro ⟨m, hm⟩
  have h := hm 1 1
  rw [@dist_self ℝ m.toPseudoMetricSpace 1, skewThreeHalvesDist_self] at h
  norm_num at h

/-- `PaperLib.DislocatedMetric.skewThreeHalvesDist` is not a partial metric on $\mathbb{R}$,
since $\delta_{3/2}(1, 1) = 3/2 > 1 = \delta_{3/2}(1, 0)$. -/
theorem not_isPartialMetric_skewThreeHalvesDist : ¬ IsPartialMetric skewThreeHalvesDist := by
  intro hp
  have hle := hp.self_le 1 0
  rw [skewThreeHalvesDist_self, skewThreeHalvesDist_of_ne one_ne_zero] at hle
  norm_num at hle

/-- $(\mathbb{R}, \delta_{3/2})$ is $0$-complete: every $0$-Cauchy sequence converges to $0$. -/
theorem isZeroComplete_skewThreeHalvesDist : IsZeroComplete skewThreeHalvesDist := by
  intro x hx
  refine ⟨0, isDislocatedMetric_skewThreeHalvesDist.convergesToZero_iff_eps.mpr fun ε hε ↦ ?_⟩
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiag : (3 / 2 : ℝ) * |x n| < ε := by
    simpa [skewThreeHalvesDist_self] using hN n hn n hn
  have h0 : skewThreeHalvesDist (x n) 0 = |x n| := by
    by_cases hxn : x n = 0
    · simp [hxn]
    · simp [skewThreeHalvesDist_of_ne hxn]
  rw [h0]
  linarith [abs_nonneg (x n)]

/-- $(\mathbb{R}, \delta_{3/2})$ is self-complete. -/
theorem isSelfComplete_skewThreeHalvesDist : IsSelfComplete skewThreeHalvesDist := by
  intro x L hlim
  by_cases hconst : ∃ N : ℕ, ∀ n ≥ N, x n = x N
  · rcases hconst with ⟨N, hN⟩
    have hL_eq : L = (3 / 2 : ℝ) * |x N| := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      rcases hlim ε hε with ⟨M, hM⟩
      let K := max N M
      have hK : x K = x N := hN K (le_max_left _ _)
      have hlt := hM K (le_max_right _ _) K (le_max_right _ _)
      rw [hK, skewThreeHalvesDist_self] at hlt
      simpa [Real.dist_eq, abs_sub_comm] using hlt.le
    refine ⟨x N, ?_, by rw [skewThreeHalvesDist_self, hL_eq]⟩
    rw [convergesToSelf_iff, Metric.tendsto_atTop]
    intro ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    simp [hN n hn, hε]
  · push Not at hconst
    have hL0 : L = 0 := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        rcases hlim (ε / 7) (by positivity) with ⟨N, hN⟩
        have hneq : ∃ m ≥ N, ∃ n ≥ N, x m ≠ x n := by
          rcases hconst N with ⟨m, hm, hmx⟩
          exact ⟨m, hm, N, le_rfl, hmx⟩
        rcases hneq with ⟨m, hm, n, hn, hmn⟩
        have hmm := hN m hm m hm
        have hnn := hN n hn n hn
        have hmn' := hN m hm n hn
        rw [skewThreeHalvesDist_self] at hmm hnn
        rw [skewThreeHalvesDist_of_ne hmn] at hmn'
        rcases abs_lt.mp hmm with ⟨hmm1, _⟩
        rcases abs_lt.mp hnn with ⟨hnn1, _⟩
        rcases abs_lt.mp hmn' with ⟨_, hmn2⟩
        linarith
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rcases hlim ε hε with ⟨N, hN⟩
        have hNN := hN N le_rfl N le_rfl
        rw [skewThreeHalvesDist_self] at hNN
        rcases abs_lt.mp hNN with ⟨_, hNN2⟩
        linarith [abs_nonneg (x N)]
    have hto0 : Tendsto (fun n ↦ |x n|) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases hlim ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      have hnn := hN n hn n hn
      rw [skewThreeHalvesDist_self, hL0, sub_zero, abs_of_nonneg (by positivity)] at hnn
      rw [Real.dist_eq, sub_zero, abs_abs]
      linarith [abs_nonneg (x n)]
    refine ⟨0, ?_, by simp [hL0]⟩
    have heq : (fun n ↦ skewThreeHalvesDist (x n) 0) = fun n ↦ |x n| := by
      funext n
      by_cases hxn : x n = 0
      · simp [hxn]
      · simp [skewThreeHalvesDist_of_ne hxn]
    rw [convergesToSelf_iff, heq]
    simpa using hto0

end PaperLib.DislocatedMetric
