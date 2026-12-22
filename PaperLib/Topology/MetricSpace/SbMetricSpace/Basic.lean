module

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.SMetricSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

/-!
# $S$-Metric and $S_b$-Metric Spaces

This module develops the foundational theory of Sedghi–Shobe–Aliouche $S$-metric spaces and
Souayah–Mlaiki $S_b$-metric spaces $(X, S)$ with relaxed triangle constant $b \ge 1$, their
bidirectional bridges with Bakhtin–Czerwik $b$-metric spaces, the general $p$-power sum
construction, and concrete separating and sharpness witnesses:

1. **Core $S_b$-metric, $S$-metric, and symmetry predicates**: `PaperLib.SbMetric.IsSbMetric`,
   `PaperLib.SbMetric.IsSMetric` (abbreviating `PaperLib.SMetric.IsSMetric`),
   `PaperLib.SbMetric.IsSymmetric`, equivalence `PaperLib.SbMetric.isSMetric_iff_isSbMetric_one`
   at $b = 1$, unconditional symmetry `PaperLib.SbMetric.IsSMetric.symm` of $S$-metrics,
   monotonicity in $b$, injective pullback invariance, and non-existence of identically zero
   $S_b$-metrics on nontrivial carriers.
2. **Bridges with $b$-metrics and ordinary metrics**: the constant-preserving bridge
   `PaperLib.SbMetric.ofBMetric` (`d x z + d y z`) from $b$-metrics to symmetric $S_b$-metrics,
   and the diagonal $b$-metric `PaperLib.SbMetric.inducedBMetric` (`S x x y`) satisfying
   `BMetric.IsBMetric` with the sharp constant $(3 / 2) b$
   (`PaperLib.SbMetric.IsSbMetric.isBMetric_three_halves_mul`) as well as $2 b$.
3. **Power-sum construction (`PaperLib.SbMetric.powSumMetric`)**: for every $b$-metric $d$ with
   constant $s \ge 1$ and exponent $p > 1$, `(d x y + d y z + d x z) ^ p` is a symmetric
   $S_b$-metric with constant $3^{p - 1} s^p$.
4. **Concrete witnesses and sharpness counterexamples**: `PaperLib.SbMetric.realSqSbMetric`
   (valid at $b = 3$ and $b = 4$, failing $S$-metricity), `PaperLib.SbMetric.absLinearSMetric`
   (a genuine $S$-metric on $\mathbb{R}$), and `PaperLib.SbMetric.threePtScaledSbMetric` on
   `Fin 3` witnessing that the induced $b$-metric constant in
   `PaperLib.SbMetric.IsSbMetric.isBMetric_three_halves_mul` cannot in general be improved to $b$.

## Main definitions

- `PaperLib.SbMetric.IsSbMetric`, `PaperLib.SbMetric.IsSMetric`, `PaperLib.SbMetric.IsSymmetric`:
  core $S_b$-metric, $S$-metric, and diagonal symmetry predicates.
- `PaperLib.SbMetric.ofBMetric`, `PaperLib.SbMetric.inducedBMetric`,
  `PaperLib.SbMetric.powSumMetric`: $b$-metric bridges and $p$-power sum construction.
- `PaperLib.SbMetric.realSqSbMetric`, `PaperLib.SbMetric.absLinearSMetric`,
  `PaperLib.SbMetric.threePtScaledSbMetric`: separating and sharpness witnesses.

## Main results

- `PaperLib.SbMetric.isSMetric_iff_isSbMetric_one`, `PaperLib.SbMetric.IsSMetric.symm`,
  `PaperLib.SbMetric.not_isSbMetric_const_zero`.
- `PaperLib.SbMetric.isSbMetric_ofBMetric`, `PaperLib.SbMetric.isSymmetric_ofBMetric`,
  `PaperLib.SbMetric.isSMetric_ofDist`,
  `PaperLib.SbMetric.IsSbMetric.isBMetric_three_halves_mul`,
  `PaperLib.SbMetric.IsSbMetric.isBMetric_two_mul`, `PaperLib.SbMetric.IsSbMetric.exists_isBMetric`.
- `PaperLib.SbMetric.isSbMetric_powSumMetric_of_isBMetric`,
  `PaperLib.SbMetric.isSymmetric_powSumMetric_of_isBMetric`,
  `PaperLib.SbMetric.isSbMetric_powSumMetric_dist`.
- `PaperLib.SbMetric.isSbMetric_three_realSqSbMetric`,
  `PaperLib.SbMetric.isSbMetric_four_realSqSbMetric`,
  `PaperLib.SbMetric.not_isSMetric_realSqSbMetric`,
  `PaperLib.SbMetric.isSMetric_absLinearSMetric`,
  `PaperLib.SbMetric.isSbMetric_threePtScaledSbMetric`,
  `PaperLib.SbMetric.not_isBMetric_same_const_threePtScaledSbMetric`.

## References

- S. Sedghi, N. Shobe, and A. Aliouche, *A generalization of fixed point theorems in $S$-metric
  spaces*, Mat. Vesnik 64 (2012), no. 3, 258–266.
- N. Souayah and N. Mlaiki, *A fixed point theorem in $S_b$-metric spaces*, J. Math. Comput. Sci.
  16 (2016), no. 2, 131–139, doi:10.22436/jmcs.016.02.01.
- S. Czerwik, *Contraction mappings in $b$-metric spaces*, Acta Math. Inform. Univ. Ostraviensis
  1 (1993), 5–11.
- I. A. Bakhtin, *The contraction mapping principle in almost metric spaces*, Functional Analysis,
  Ulyanovsk State Pedagogical Institute, 30 (1989), 26–37.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, New York, 2003,
  doi:10.1007/978-0-387-21593-8.
- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  ISBN:0-13-181629-2.
* Hülya Aytimur, Nihal Taş, *A Geometric Interpretation to Fixed-Point Theory on $S_{b}$-Metric
  Spaces*, arXiv:2108.03516 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace PaperLib.SbMetric

/-! ### $S_b$-Metrics, $S$-Metrics, and Diagonal Symmetry -/

section Definition

variable {X : Type*}

/-- A function $S : X^3 \to \mathbb{R}$ is an *$S_b$-metric* with constant $b$ if $b \ge 1$,
$S$ is nonnegative, $S(x, y, z) = 0 \iff x = y = z$, and
$S(x, y, z) \le b (S(x, x, a) + S(y, y, a) + S(z, z, a))$ for all $x, y, z, a \in X$. -/
@[expose]
def IsSbMetric (b : ℝ) (S : X → X → X → ℝ) : Prop :=
  1 ≤ b ∧ (∀ x y z, 0 ≤ S x y z) ∧ (∀ x y z, S x y z = 0 ↔ x = y ∧ y = z) ∧
    ∀ x y z a, S x y z ≤ b * (S x x a + S y y a + S z z a)

/-- Definitional unfolding of `SbMetric.IsSbMetric`. -/
lemma isSbMetric_def (b : ℝ) (S : X → X → X → ℝ) :
    IsSbMetric b S =
      (1 ≤ b ∧ (∀ x y z, 0 ≤ S x y z) ∧ (∀ x y z, S x y z = 0 ↔ x = y ∧ y = z) ∧
        ∀ x y z a, S x y z ≤ b * (S x x a + S y y a + S z z a)) := rfl

/-- Unfolding characterization of `SbMetric.IsSbMetric`. -/
@[grind =]
lemma isSbMetric_iff {b : ℝ} {S : X → X → X → ℝ} :
    IsSbMetric b S ↔
      1 ≤ b ∧ (∀ x y z, 0 ≤ S x y z) ∧ (∀ x y z, S x y z = 0 ↔ x = y ∧ y = z) ∧
        ∀ x y z a, S x y z ≤ b * (S x x a + S y y a + S z z a) := Iff.rfl

/-- The constant $b$ of an $S_b$-metric satisfies $1 \le b$. -/
lemma IsSbMetric.one_le {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) : 1 ≤ b := hS.1

/-- The constant $b$ of an $S_b$-metric is strictly positive. -/
lemma IsSbMetric.pos {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) : 0 < b :=
  zero_lt_one.trans_le hS.one_le

/-- The constant $b$ of an $S_b$-metric is nonnegative. -/
lemma IsSbMetric.b_nonneg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) : 0 ≤ b := hS.pos.le

/-- Every $S_b$-metric takes nonnegative values. -/
lemma IsSbMetric.nonneg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x y z : X) :
    0 ≤ S x y z :=
  hS.2.1 x y z

/-- An $S_b$-metric vanishes if and only if all three arguments coincide. -/
lemma IsSbMetric.eq_zero_iff {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) {x y z : X} :
    S x y z = 0 ↔ x = y ∧ y = z :=
  hS.2.2.1 x y z

/-- Every triple $(x, x, x)$ has zero $S_b$-distance. -/
lemma IsSbMetric.self {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x : X) : S x x x = 0 :=
  hS.eq_zero_iff.mpr ⟨rfl, rfl⟩

/-- If $x \ne z$, then $S(x, y, z) > 0$ in any $S_b$-metric space. -/
lemma IsSbMetric.pos_of_ne_left {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) {x y z : X}
    (hxz : x ≠ z) : 0 < S x y z := by
  refine lt_of_le_of_ne (hS.nonneg x y z) fun h ↦ ?_
  rcases hS.eq_zero_iff.mp h.symm with ⟨hxy, hyz⟩
  exact hxz (hxy.trans hyz)

/-- If $y \ne z$, then $S(x, y, z) > 0$ in any $S_b$-metric space. -/
lemma IsSbMetric.pos_of_ne_right {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) {x y z : X}
    (hyz : y ≠ z) : 0 < S x y z := by
  refine lt_of_le_of_ne (hS.nonneg x y z) fun h ↦ ?_
  rcases hS.eq_zero_iff.mp h.symm with ⟨_, hyz'⟩
  exact hyz hyz'

/-- If $x \ne y$ or $y \ne z$, then $S(x, y, z) > 0$ in any $S_b$-metric space. -/
lemma IsSbMetric.pos_of_ne {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) {x y z : X}
    (hne : x ≠ y ∨ y ≠ z) : 0 < S x y z := by
  refine lt_of_le_of_ne (hS.nonneg x y z) fun h ↦ ?_
  rcases hS.eq_zero_iff.mp h.symm with ⟨hxy, hyz⟩
  rcases hne with hne | hne
  · exact hne hxy
  · exact hne hyz

/-- Distinct points have strictly positive diagonal $S_b$-distance $S(x, x, y) > 0$. -/
lemma IsSbMetric.pos_diag_of_ne {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) {x y : X}
    (hxy : x ≠ y) : 0 < S x x y :=
  hS.pos_of_ne (Or.inr hxy)

/-- Relaxed $S_b$-triangle inequality with constant $b$. -/
lemma IsSbMetric.triangle {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x y z a : X) :
    S x y z ≤ b * (S x x a + S y y a + S z z a) :=
  hS.2.2.2 x y z a

/-- Two-term diagonal specialization of the $S_b$-triangle inequality:
$S(x, x, z) \le b (2 S(x, x, y) + S(z, z, y))$. -/
lemma IsSbMetric.triangle_two {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x y z : X) :
    S x x z ≤ b * (2 * S x x y + S z z y) := by
  simpa [two_mul] using hS.triangle x x z y

/-- Relaxed symmetry bound $S(x, x, y) \le b S(y, y, x)$ valid in every $S_b$-metric space. -/
lemma IsSbMetric.symm_le {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x y : X) :
    S x x y ≤ b * S y y x := by
  simpa [hS.self x] using hS.triangle x x y x

/-- Monotonicity in the $S_b$-metric constant: if $S$ is an $S_b$-metric with constant $b$ and
$b \le b'$, then $S$ is also an $S_b$-metric with constant $b'$. -/
theorem IsSbMetric.mono_const {b b' : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hbb' : b ≤ b') : IsSbMetric b' S := by
  refine ⟨hS.one_le.trans hbb', hS.nonneg, fun _ _ _ ↦ hS.eq_zero_iff, fun x y z a ↦ ?_⟩
  have hsum : 0 ≤ S x x a + S y y a + S z z a :=
    add_nonneg (add_nonneg (hS.nonneg x x a) (hS.nonneg y y a)) (hS.nonneg z z a)
  exact (hS.triangle x y z a).trans (mul_le_mul_of_nonneg_right hbb' hsum)

/-- Pullback along an injective map preserves `SbMetric.IsSbMetric` with the same constant $b$. -/
theorem IsSbMetric.comp_injective {Y : Type*} {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {f : Y → X} (hf : Function.Injective f) :
    IsSbMetric b (fun x y z ↦ S (f x) (f y) (f z)) := by
  refine ⟨hS.one_le, fun x y z ↦ hS.nonneg (f x) (f y) (f z), fun x y z ↦ ?_,
    fun x y z a ↦ hS.triangle (f x) (f y) (f z) (f a)⟩
  rw [hS.eq_zero_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hf h1, hf h2⟩, fun ⟨h1, h2⟩ ↦ ⟨congrArg f h1, congrArg f h2⟩⟩

/-- On any nontrivial carrier, the identically zero function is not an $S_b$-metric for any
constant $b \in \mathbb{R}$. -/
theorem not_isSbMetric_const_zero [Nontrivial X] (b : ℝ) :
    ¬ IsSbMetric b (fun _ _ _ : X ↦ (0 : ℝ)) := by
  intro hS
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  exact (lt_irrefl (0 : ℝ)) (hS.pos_diag_of_ne hxy)

/-- A function $S : X^3 \to \mathbb{R}$ is an *$S$-metric* if it is nonnegative, vanishes exactly
on the full diagonal $x = y = z$, and satisfies
$S(x, y, z) \le S(x, x, a) + S(y, y, a) + S(z, z, a)$ for all $x, y, z, a \in X$
(abbreviating `PaperLib.SMetric.IsSMetric`). -/
abbrev IsSMetric (S : X → X → X → ℝ) : Prop :=
  SMetric.IsSMetric S

/-- Definitional unfolding of `PaperLib.SbMetric.IsSMetric`. -/
lemma isSMetric_def (S : X → X → X → ℝ) :
    IsSMetric S =
      ((∀ x y z, 0 ≤ S x y z) ∧ (∀ x y z, S x y z = 0 ↔ x = y ∧ y = z) ∧
        ∀ x y z a, S x y z ≤ S x x a + S y y a + S z z a) :=
  SMetric.isSMetric_def S

/-- Unfolding characterization of `PaperLib.SbMetric.IsSMetric`. -/
@[grind =]
lemma isSMetric_iff {S : X → X → X → ℝ} :
    IsSMetric S ↔
      (∀ x y z, 0 ≤ S x y z) ∧ (∀ x y z, S x y z = 0 ↔ x = y ∧ y = z) ∧
        ∀ x y z a, S x y z ≤ S x x a + S y y a + S z z a :=
  SMetric.isSMetric_iff

/-- A function $S : X^3 \to \mathbb{R}$ is an $S$-metric (`PaperLib.SMetric.IsSMetric`) if and
only if it is an $S_b$-metric with constant $b = 1$. -/
theorem isSMetric_iff_isSbMetric_one {S : X → X → X → ℝ} :
    IsSMetric S ↔ IsSbMetric 1 S := by
  simp [isSMetric_iff, isSbMetric_iff]

/-- Every $S$-metric is an $S_b$-metric with constant $b = 1$. -/
lemma IsSMetric.isSbMetric {S : X → X → X → ℝ} (hS : IsSMetric S) : IsSbMetric 1 S :=
  isSMetric_iff_isSbMetric_one.mp hS

/-- Every $S$-metric takes nonnegative values. -/
lemma IsSMetric.nonneg {S : X → X → X → ℝ} (hS : IsSMetric S) (x y z : X) : 0 ≤ S x y z :=
  SMetric.IsSMetric.nonneg hS x y z

/-- An $S$-metric vanishes if and only if all three arguments coincide. -/
lemma IsSMetric.eq_zero_iff {S : X → X → X → ℝ} (hS : IsSMetric S) {x y z : X} :
    S x y z = 0 ↔ x = y ∧ y = z :=
  SMetric.IsSMetric.eq_zero_iff hS

/-- Every triple $(x, x, x)$ has zero $S$-distance. -/
lemma IsSMetric.self {S : X → X → X → ℝ} (hS : IsSMetric S) (x : X) : S x x x = 0 :=
  SMetric.IsSMetric.self hS x

/-- If $x \ne y$ or $y \ne z$, then $S(x, y, z) > 0$ in any $S$-metric space. -/
lemma IsSMetric.pos_of_ne {S : X → X → X → ℝ} (hS : IsSMetric S) {x y z : X}
    (hne : x ≠ y ∨ y ≠ z) : 0 < S x y z :=
  SMetric.IsSMetric.pos_of_ne hS fun ⟨h1, h2⟩ ↦ hne.elim (· h1) (· h2)

/-- Distinct points have strictly positive diagonal $S$-distance $S(x, x, y) > 0$. -/
lemma IsSMetric.pos_diag_of_ne {S : X → X → X → ℝ} (hS : IsSMetric S) {x y : X} (hxy : x ≠ y) :
    0 < S x x y :=
  SMetric.IsSMetric.pos_of_pair_ne hS hxy

/-- Triangle inequality of an $S$-metric. -/
lemma IsSMetric.triangle {S : X → X → X → ℝ} (hS : IsSMetric S) (x y z a : X) :
    S x y z ≤ S x x a + S y y a + S z z a :=
  SMetric.IsSMetric.triangle hS x y z a

/-- Every $S$-metric satisfies the diagonal symmetry identity $S(x, x, y) = S(y, y, x)$
unconditionally. -/
theorem IsSMetric.symm {S : X → X → X → ℝ} (hS : IsSMetric S) (x y : X) :
    S x x y = S y y x :=
  SMetric.IsSMetric.symm_self hS x y

/-- Pullback along an injective map preserves `PaperLib.SbMetric.IsSMetric`. -/
theorem IsSMetric.comp_injective {Y : Type*} {S : X → X → X → ℝ} (hS : IsSMetric S)
    {f : Y → X} (hf : Function.Injective f) :
    IsSMetric (fun x y z ↦ S (f x) (f y) (f z)) :=
  SMetric.IsSMetric.restrict hS hf

/-- A function $S : X^3 \to \mathbb{R}$ is *diagonally symmetric* (`IsSymmetric S`) if
$S(x, x, y) = S(y, y, x)$ for all $x, y \in X$. -/
@[expose]
def IsSymmetric (S : X → X → X → ℝ) : Prop :=
  ∀ x y, S x x y = S y y x

/-- Definitional unfolding of `PaperLib.SbMetric.IsSymmetric`. -/
lemma isSymmetric_def (S : X → X → X → ℝ) :
    IsSymmetric S = (∀ x y, S x x y = S y y x) := rfl

/-- Unfolding characterization of `PaperLib.SbMetric.IsSymmetric`. -/
@[grind =]
lemma isSymmetric_iff {S : X → X → X → ℝ} :
    IsSymmetric S ↔ ∀ x y, S x x y = S y y x := Iff.rfl

/-- Applying `PaperLib.SbMetric.IsSymmetric` at a pair $(x, y)$. -/
lemma IsSymmetric.apply {S : X → X → X → ℝ} (hS : IsSymmetric S) (x y : X) :
    S x x y = S y y x :=
  hS x y

/-- Every $S$-metric is diagonally symmetric. -/
theorem IsSMetric.isSymmetric {S : X → X → X → ℝ} (hS : IsSMetric S) : IsSymmetric S :=
  hS.symm

/-- Every $S_b$-metric with constant $b = 1$ is diagonally symmetric. -/
theorem IsSbMetric.isSymmetric_of_one {S : X → X → X → ℝ} (hS : IsSbMetric 1 S) :
    IsSymmetric S :=
  (isSMetric_iff_isSbMetric_one.mpr hS).isSymmetric

/-- Precomposition with an arbitrary map $f : Y \to X$ preserves
`PaperLib.SbMetric.IsSymmetric`. -/
theorem IsSymmetric.comp {Y : Type*} {S : X → X → X → ℝ} (hS : IsSymmetric S) (f : Y → X) :
    IsSymmetric (fun x y z ↦ S (f x) (f y) (f z)) :=
  fun x y ↦ hS (f x) (f y)

end Definition

/-! ### Bridges with $b$-Metrics and Metric Spaces -/

section Bridges

variable {X : Type*}

/-- The canonical $S_b$-metric associated with a function $d : X \times X \to \mathbb{R}$, given by
$S_d(x, y, z) = d(x, z) + d(y, z)$. -/
@[expose]
def ofBMetric (d : X → X → ℝ) (x y z : X) : ℝ :=
  d x z + d y z

/-- Definitional unfolding of `PaperLib.SbMetric.ofBMetric`. -/
lemma ofBMetric_def (d : X → X → ℝ) (x y z : X) : ofBMetric d x y z = d x z + d y z := rfl

/-- Pointwise formula for `PaperLib.SbMetric.ofBMetric`. -/
@[simp, grind =]
lemma ofBMetric_apply (d : X → X → ℝ) (x y z : X) : ofBMetric d x y z = d x z + d y z := rfl

/-- Diagonal evaluation of `SbMetric.ofBMetric`: $S_d(x, x, y) = 2 d(x, y)$. -/
lemma ofBMetric_diag (d : X → X → ℝ) (x y : X) : ofBMetric d x x y = 2 * d x y := by
  simp [two_mul]

/-- Every $b$-metric $d$ with constant $b$ induces an $S_b$-metric `SbMetric.ofBMetric d` with the
same constant $b$. -/
theorem isSbMetric_ofBMetric {b : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric b d) :
    IsSbMetric b (ofBMetric d) := by
  refine ⟨hd.one_le, fun x y z ↦ add_nonneg (hd.nonneg x z) (hd.nonneg y z), fun x y z ↦ ?_,
    fun x y z a ↦ ?_⟩
  · constructor
    · intro h
      have hsum := (add_eq_zero_iff_of_nonneg (hd.nonneg x z) (hd.nonneg y z)).mp h
      have hxz : x = z := hd.eq_zero_iff.mp hsum.1
      have hyz : y = z := hd.eq_zero_iff.mp hsum.2
      exact ⟨hxz.trans hyz.symm, hyz⟩
    · rintro ⟨rfl, rfl⟩
      simp [hd.self]
  · have hxz : d x z ≤ b * (d x a + d a z) := hd.triangle x z a
    have hyz : d y z ≤ b * (d y a + d a z) := hd.triangle y z a
    have h1 : d x z + d y z ≤ b * (d x a + d y a + 2 * d z a) := by
      rw [hd.symm a z] at hxz hyz
      linarith
    have h2 : d x a + d y a + 2 * d z a ≤ 2 * d x a + 2 * d y a + 2 * d z a := by
      linarith [hd.nonneg x a, hd.nonneg y a]
    have h3 : b * (d x a + d y a + 2 * d z a) ≤ b * (2 * d x a + 2 * d y a + 2 * d z a) :=
      mul_le_mul_of_nonneg_left h2 hd.s_nonneg
    calc
      ofBMetric d x y z = d x z + d y z := rfl
      _ ≤ b * (2 * d x a + 2 * d y a + 2 * d z a) := h1.trans h3
      _ = b * (ofBMetric d x x a + ofBMetric d y y a + ofBMetric d z z a) := by
        simp only [ofBMetric_apply]
        ring

/-- For any $b$-metric $d$, `SbMetric.ofBMetric d` is diagonally symmetric. -/
theorem isSymmetric_ofBMetric {b : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric b d) :
    IsSymmetric (ofBMetric d) := by
  intro x y
  simp [hd.symm x y]

/-- On any metric space, `SbMetric.ofBMetric dist` is an $S$-metric. -/
theorem isSMetric_ofDist [MetricSpace X] : IsSMetric (ofBMetric (dist : X → X → ℝ)) :=
  isSMetric_iff_isSbMetric_one.mpr (isSbMetric_ofBMetric BMetric.isBMetric_dist)

/-- The diagonal function $d_S(x, y) = S(x, x, y)$ induced by a ternary function
$S : X^3 \to \mathbb{R}$. -/
@[expose]
def inducedBMetric (S : X → X → X → ℝ) (x y : X) : ℝ :=
  S x x y

/-- Definitional unfolding of `PaperLib.SbMetric.inducedBMetric`. -/
lemma inducedBMetric_def (S : X → X → X → ℝ) (x y : X) :
    inducedBMetric S x y = S x x y := rfl

/-- Pointwise formula for `PaperLib.SbMetric.inducedBMetric`. -/
@[simp, grind =]
lemma inducedBMetric_apply (S : X → X → X → ℝ) (x y : X) :
    inducedBMetric S x y = S x x y := rfl

/-- For any diagonally symmetric $S_b$-metric $S$ with constant $b$, the induced diagonal function
`PaperLib.SbMetric.inducedBMetric S` is a $b$-metric with constant $\frac{3}{2} b$. -/
theorem IsSbMetric.isBMetric_three_halves_mul {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) :
    BMetric.IsBMetric (3 / 2 * b) (inducedBMetric S) := by
  refine ⟨by linarith [hS.one_le], fun x y ↦ hS.nonneg x x y, fun x y ↦ ?_,
    fun x y ↦ hSymm.apply x y, fun x y z ↦ ?_⟩
  · constructor
    · intro h
      exact (hS.eq_zero_iff.mp h).2
    · rintro rfl
      exact hS.self x
  · have h1 : S x x y ≤ b * (2 * S x x z + S z z y) := by
      have htri := hS.triangle_two x z y
      rwa [hSymm.apply y z] at htri
    have h2 : S x x y ≤ b * (2 * S z z y + S x x z) := by
      have htri := hS.triangle_two y z x
      rwa [← hSymm.apply x y, hSymm.apply y z] at htri
    have hadd : 2 * S x x y ≤ b * (2 * S x x z + S z z y) + b * (2 * S z z y + S x x z) := by
      linarith
    calc
      inducedBMetric S x y = (2 * S x x y) / 2 := by simp [inducedBMetric_apply]
      _ ≤ (b * (2 * S x x z + S z z y) + b * (2 * S z z y + S x x z)) / 2 := by linarith [hadd]
      _ = 3 / 2 * b * (inducedBMetric S x z + inducedBMetric S z y) := by
        simp only [inducedBMetric_apply]
        ring

/-- For any diagonally symmetric $S_b$-metric $S$ with constant $b$, the induced diagonal function
`PaperLib.SbMetric.inducedBMetric S` is a $b$-metric with constant $2 b$. -/
theorem IsSbMetric.isBMetric_two_mul {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) :
    BMetric.IsBMetric (2 * b) (inducedBMetric S) :=
  (hS.isBMetric_three_halves_mul hSymm).mono_const (by linarith [hS.b_nonneg])

/-- Every diagonally symmetric $S_b$-metric induces a $b$-metric structure on its diagonal. -/
theorem IsSbMetric.exists_isBMetric {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) :
    ∃ s, BMetric.IsBMetric s (inducedBMetric S) :=
  ⟨3 / 2 * b, hS.isBMetric_three_halves_mul hSymm⟩

end Bridges

/-! ### Power-Sum Construction $(d(x, y) + d(y, z) + d(x, z))^p$ -/

section PowSum

variable {X : Type*}

/-- The $p$-power sum function $S_{d, p}(x, y, z) = (d(x, y) + d(y, z) + d(x, z))^p$. -/
@[expose]
noncomputable def powSumMetric (d : X → X → ℝ) (p : ℝ) (x y z : X) : ℝ :=
  (d x y + d y z + d x z) ^ p

/-- Definitional unfolding of `PaperLib.SbMetric.powSumMetric`. -/
lemma powSumMetric_def (d : X → X → ℝ) (p : ℝ) (x y z : X) :
    powSumMetric d p x y z = (d x y + d y z + d x z) ^ p := rfl

/-- Pointwise formula for `PaperLib.SbMetric.powSumMetric`. -/
@[simp, grind =]
lemma powSumMetric_apply (d : X → X → ℝ) (p : ℝ) (x y z : X) :
    powSumMetric d p x y z = (d x y + d y z + d x z) ^ p := rfl

/-- Diagonal evaluation of `PaperLib.SbMetric.powSumMetric` when $d(x, x) = 0$. -/
lemma powSumMetric_diag {d : X → X → ℝ} {p : ℝ} {x y : X} (hx : d x x = 0) :
    powSumMetric d p x x y = (2 * d x y) ^ p := by
  simp [powSumMetric_apply, hx, two_mul]

private lemma add_three_rpow_le {p : ℝ} (hp : 1 ≤ p) {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (u + v + w) ^ p ≤ (3 : ℝ) ^ (p - 1) * (u ^ p + v ^ p + w ^ p) := by
  lift u to ℝ≥0 using hu
  lift v to ℝ≥0 using hv
  lift w to ℝ≥0 using hw
  have hw_sum : ∑ _i : Fin 3, (1 / 3 : ℝ≥0) = 1 := by simp
  have hmean := NNReal.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin 3 ↦ (1 / 3 : ℝ≥0)) ![3 * u, 3 * v, 3 * w] hw_sum hp
  have hlhs : ∑ i : Fin 3, (1 / 3 : ℝ≥0) * ![3 * u, 3 * v, 3 * w] i = u + v + w := by
    simp [Fin.sum_univ_three]
  have hrhs : ∑ i : Fin 3, (1 / 3 : ℝ≥0) * (![3 * u, 3 * v, 3 * w] i) ^ p =
      (3 : ℝ≥0) ^ (p - 1) * (u ^ p + v ^ p + w ^ p) := by
    have h3 : (1 / 3 : ℝ≥0) * (3 : ℝ≥0) ^ p = (3 : ℝ≥0) ^ (p - 1) := by
      rw [NNReal.rpow_sub (by norm_num : (3 : ℝ≥0) ≠ 0), NNReal.rpow_one]
      ring
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, NNReal.mul_rpow]
    calc
      (1 / 3 : ℝ≥0) * ((3 : ℝ≥0) ^ p * u ^ p) +
          (1 / 3 : ℝ≥0) * ((3 : ℝ≥0) ^ p * v ^ p) +
          (1 / 3 : ℝ≥0) * ((3 : ℝ≥0) ^ p * w ^ p)
        = ((1 / 3 : ℝ≥0) * (3 : ℝ≥0) ^ p) * (u ^ p + v ^ p + w ^ p) := by ring
      _ = (3 : ℝ≥0) ^ (p - 1) * (u ^ p + v ^ p + w ^ p) := by rw [h3]
  rw [hlhs, hrhs] at hmean
  exact_mod_cast hmean

/-- For any $b$-metric $d$ with constant $s \ge 1$ and any $p > 1$, the $p$-power sum function
`PaperLib.SbMetric.powSumMetric d p` is an $S_b$-metric with constant $3^{p - 1} s^p$. -/
theorem isSbMetric_powSumMetric_of_isBMetric {s p : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hp : 1 < p) :
    IsSbMetric ((3 : ℝ) ^ (p - 1) * s ^ p) (powSumMetric d p) := by
  have hp_ge : 1 ≤ p := hp.le
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_nn : 0 ≤ p := hp_pos.le
  have hb1 : 1 ≤ (3 : ℝ) ^ (p - 1) * s ^ p := by
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (p - 1) :=
      Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp_ge)
    have hs : (1 : ℝ) ≤ s ^ p := Real.one_le_rpow hd.one_le hp_nn
    exact one_le_mul_of_one_le_of_one_le h3 hs
  refine ⟨hb1, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z a ↦ ?_⟩
  · exact Real.rpow_nonneg
      (add_nonneg (add_nonneg (hd.nonneg x y) (hd.nonneg y z)) (hd.nonneg x z)) p
  · have hsum_nn : 0 ≤ d x y + d y z + d x z :=
      add_nonneg (add_nonneg (hd.nonneg x y) (hd.nonneg y z)) (hd.nonneg x z)
    rw [powSumMetric_apply, Real.rpow_eq_zero hsum_nn hp_pos.ne']
    constructor
    · intro hsum
      have h12 : d x y + d y z = 0 ∧ d x z = 0 :=
        (add_eq_zero_iff_of_nonneg (add_nonneg (hd.nonneg x y) (hd.nonneg y z))
          (hd.nonneg x z)).mp hsum
      have h1 : d x y = 0 ∧ d y z = 0 :=
        (add_eq_zero_iff_of_nonneg (hd.nonneg x y) (hd.nonneg y z)).mp h12.1
      exact ⟨hd.eq_zero_iff.mp h1.1, hd.eq_zero_iff.mp h1.2⟩
    · rintro ⟨rfl, rfl⟩
      simp [hd.self]
  · have hsum_nn : 0 ≤ d x y + d y z + d x z :=
      add_nonneg (add_nonneg (hd.nonneg x y) (hd.nonneg y z)) (hd.nonneg x z)
    have htri_xy : d x y ≤ s * (d x a + d y a) := by
      simpa [hd.symm a y] using hd.triangle x y a
    have htri_yz : d y z ≤ s * (d y a + d z a) := by
      simpa [hd.symm a z] using hd.triangle y z a
    have htri_xz : d x z ≤ s * (d x a + d z a) := by
      simpa [hd.symm a z] using hd.triangle x z a
    have hsum_le : d x y + d y z + d x z ≤ s * (2 * d x a + 2 * d y a + 2 * d z a) := by
      linarith
    have h2x : 0 ≤ 2 * d x a := mul_nonneg (by norm_num) (hd.nonneg x a)
    have h2y : 0 ≤ 2 * d y a := mul_nonneg (by norm_num) (hd.nonneg y a)
    have h2z : 0 ≤ 2 * d z a := mul_nonneg (by norm_num) (hd.nonneg z a)
    have hpow_le : (d x y + d y z + d x z) ^ p ≤
        (s * (2 * d x a + 2 * d y a + 2 * d z a)) ^ p :=
      Real.rpow_le_rpow hsum_nn hsum_le hp_nn
    have hmul_pow : (s * (2 * d x a + 2 * d y a + 2 * d z a)) ^ p =
        s ^ p * (2 * d x a + 2 * d y a + 2 * d z a) ^ p :=
      Real.mul_rpow hd.s_nonneg (add_nonneg (add_nonneg h2x h2y) h2z)
    have hmean := add_three_rpow_le hp_ge h2x h2y h2z
    have hs_pow_nn : 0 ≤ s ^ p := Real.rpow_nonneg hd.s_nonneg p
    calc
      powSumMetric d p x y z = (d x y + d y z + d x z) ^ p := rfl
      _ ≤ (s * (2 * d x a + 2 * d y a + 2 * d z a)) ^ p := hpow_le
      _ = s ^ p * (2 * d x a + 2 * d y a + 2 * d z a) ^ p := hmul_pow
      _ ≤ s ^ p * ((3 : ℝ) ^ (p - 1) *
          ((2 * d x a) ^ p + (2 * d y a) ^ p + (2 * d z a) ^ p)) :=
        mul_le_mul_of_nonneg_left hmean hs_pow_nn
      _ = (3 : ℝ) ^ (p - 1) * s ^ p *
          (powSumMetric d p x x a + powSumMetric d p y y a + powSumMetric d p z z a) := by
        rw [powSumMetric_diag (hd.self x), powSumMetric_diag (hd.self y),
          powSumMetric_diag (hd.self z)]
        ring

/-- For any $b$-metric $d$, `PaperLib.SbMetric.powSumMetric d p` is diagonally symmetric for every
exponent $p \in \mathbb{R}$. -/
theorem isSymmetric_powSumMetric_of_isBMetric {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (p : ℝ) : IsSymmetric (powSumMetric d p) := by
  intro x y
  rw [powSumMetric_diag (hd.self x), powSumMetric_diag (hd.self y), hd.symm x y]

/-- On any metric space, `PaperLib.SbMetric.powSumMetric dist p` is an $S_b$-metric with constant
$3^{p - 1}$ for every $p > 1$. -/
theorem isSbMetric_powSumMetric_dist [MetricSpace X] {p : ℝ} (hp : 1 < p) :
    IsSbMetric ((3 : ℝ) ^ (p - 1)) (powSumMetric (dist : X → X → ℝ) p) := by
  simpa using isSbMetric_powSumMetric_of_isBMetric (BMetric.isBMetric_dist (X := X)) hp

/-- On any metric space, `PaperLib.SbMetric.powSumMetric dist p` is diagonally symmetric for every
$p \in \mathbb{R}$. -/
theorem isSymmetric_powSumMetric_dist [MetricSpace X] (p : ℝ) :
    IsSymmetric (powSumMetric (dist : X → X → ℝ) p) :=
  isSymmetric_powSumMetric_of_isBMetric (BMetric.isBMetric_dist (X := X)) p

end PowSum

/-! ### Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Scaled squared perimeter $S(x, y, z) = \frac{1}{16}(|x - y| + |y - z| + |x - z|)^2$ on
$\mathbb{R}$, an $S_b$-metric with constant $b = 3$ (and hence $b = 4$) that fails to be an
$S$-metric. -/
@[expose]
noncomputable def realSqSbMetric (x y z : ℝ) : ℝ :=
  1 / 16 * (|x - y| + |y - z| + |x - z|) ^ 2

/-- Definitional unfolding of `PaperLib.SbMetric.realSqSbMetric`. -/
lemma realSqSbMetric_def (x y z : ℝ) :
    realSqSbMetric x y z = 1 / 16 * (|x - y| + |y - z| + |x - z|) ^ 2 := rfl

/-- Pointwise formula for `PaperLib.SbMetric.realSqSbMetric`. -/
@[simp, grind =]
lemma realSqSbMetric_apply (x y z : ℝ) :
    realSqSbMetric x y z = 1 / 16 * (|x - y| + |y - z| + |x - z|) ^ 2 := rfl

/-- `PaperLib.SbMetric.realSqSbMetric` is an $S_b$-metric on $\mathbb{R}$ with constant $b = 3$. -/
theorem isSbMetric_three_realSqSbMetric : IsSbMetric 3 realSqSbMetric := by
  refine ⟨by norm_num, fun x y z ↦ by simp only [realSqSbMetric_apply]; positivity,
    fun x y z ↦ ?_, fun x y z a ↦ ?_⟩
  · simp only [realSqSbMetric_apply, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
      false_or, ne_eq, not_false_eq_true, pow_eq_zero_iff]
    constructor
    · intro h
      have h12 : |x - y| + |y - z| = 0 ∧ |x - z| = 0 :=
        (add_eq_zero_iff_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (abs_nonneg _)).mp h
      have h1 : |x - y| = 0 ∧ |y - z| = 0 :=
        (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp h12.1
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h1.1), sub_eq_zero.mp (abs_eq_zero.mp h1.2)⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · have hxy : |x - y| ≤ |x - a| + |y - a| := by
      simpa [abs_sub_comm a y] using abs_sub_le x a y
    have hyz : |y - z| ≤ |y - a| + |z - a| := by
      simpa [abs_sub_comm a z] using abs_sub_le y a z
    have hxz : |x - z| ≤ |x - a| + |z - a| := by
      simpa [abs_sub_comm a z] using abs_sub_le x a z
    have hsum_le : |x - y| + |y - z| + |x - z| ≤ 2 * (|x - a| + |y - a| + |z - a|) := by
      linarith
    have hsum_nn : 0 ≤ |x - y| + |y - z| + |x - z| := by positivity
    have hsq1 : (|x - y| + |y - z| + |x - z|) ^ 2 ≤
        4 * (|x - a| + |y - a| + |z - a|) ^ 2 := by
      nlinarith [hsum_le, hsum_nn]
    have hsq2 : (|x - a| + |y - a| + |z - a|) ^ 2 ≤
        3 * (|x - a| ^ 2 + |y - a| ^ 2 + |z - a| ^ 2) := by
      nlinarith [sq_nonneg (|x - a| - |y - a|), sq_nonneg (|y - a| - |z - a|),
        sq_nonneg (|z - a| - |x - a|)]
    simp only [realSqSbMetric_apply, sub_self, abs_zero, zero_add, ← two_mul]
    nlinarith

/-- `PaperLib.SbMetric.realSqSbMetric` is also an $S_b$-metric on $\mathbb{R}$ with constant
$b = 4$. -/
theorem isSbMetric_four_realSqSbMetric : IsSbMetric 4 realSqSbMetric :=
  isSbMetric_three_realSqSbMetric.mono_const (by norm_num)

/-- `PaperLib.SbMetric.realSqSbMetric` is not an $S$-metric on $\mathbb{R}$, witnessed at
$(0, 0, 2)$ with anchor $a = 1$. -/
theorem not_isSMetric_realSqSbMetric : ¬ IsSMetric realSqSbMetric := by
  intro hS
  have htri := hS.triangle 0 0 2 1
  norm_num [realSqSbMetric_apply] at htri

/-- `PaperLib.SbMetric.realSqSbMetric` is diagonally symmetric on $\mathbb{R}$. -/
theorem isSymmetric_realSqSbMetric : IsSymmetric realSqSbMetric := by
  intro x y
  simp [realSqSbMetric_apply, abs_sub_comm x y]

/-- The Sedghi–Shobe–Aliouche $S$-metric $S(x, y, z) = |x - z| + |x + z - 2 y|$ on
$\mathbb{R}$. -/
@[expose]
def absLinearSMetric (x y z : ℝ) : ℝ :=
  |x - z| + |x + z - 2 * y|

/-- Definitional unfolding of `PaperLib.SbMetric.absLinearSMetric`. -/
lemma absLinearSMetric_def (x y z : ℝ) :
    absLinearSMetric x y z = |x - z| + |x + z - 2 * y| := rfl

/-- Pointwise formula for `PaperLib.SbMetric.absLinearSMetric`. -/
@[simp, grind =]
lemma absLinearSMetric_apply (x y z : ℝ) :
    absLinearSMetric x y z = |x - z| + |x + z - 2 * y| := rfl

/-- Diagonal evaluation of `PaperLib.SbMetric.absLinearSMetric`: $S(x, x, y) = 2 |x - y|$. -/
lemma absLinearSMetric_diag (x y : ℝ) : absLinearSMetric x x y = 2 * |x - y| := by
  simp only [absLinearSMetric_apply]
  rw [show x + y - 2 * x = -(x - y) by ring, abs_neg]
  ring

/-- `PaperLib.SbMetric.absLinearSMetric` is a genuine $S$-metric on $\mathbb{R}$. -/
theorem isSMetric_absLinearSMetric : IsSMetric absLinearSMetric := by
  refine ⟨fun x y z ↦ by simp only [absLinearSMetric_apply]; positivity,
    fun x y z ↦ ?_, fun x y z a ↦ ?_⟩
  · constructor
    · intro h
      have h12 : |x - z| = 0 ∧ |x + z - 2 * y| = 0 :=
        (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp h
      have hxz : x = z := sub_eq_zero.mp (abs_eq_zero.mp h12.1)
      have hyz : x + z - 2 * y = 0 := abs_eq_zero.mp h12.2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      simp [absLinearSMetric_apply, show x + x - 2 * x = 0 by ring]
  · have h1 : |x - z| ≤ |x - a| + |z - a| := by
      simpa [abs_sub_comm a z] using abs_sub_le x a z
    have h2 : |x + z - 2 * y| ≤ |x - a| + |z - a| + 2 * |y - a| := by
      have hid : x + z - 2 * y = (x - a) + (z - a) - 2 * (y - a) := by ring
      rw [hid]
      calc
        |(x - a) + (z - a) - 2 * (y - a)|
          ≤ |(x - a) + (z - a)| + |2 * (y - a)| := abs_sub _ _
        _ ≤ |x - a| + |z - a| + 2 * |y - a| := by
          gcongr
          · exact abs_add_le _ _
          · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [absLinearSMetric_apply, absLinearSMetric_diag, absLinearSMetric_diag,
      absLinearSMetric_diag]
    linarith

/-- Three-point sharpness witness on `Fin 3` parametrized by $b \in \mathbb{R}$, taking value $0$
on the diagonal $x = y = z$, $3 b$ at $(0, 0, 2)$ and $(2, 2, 0)$, and $1$ elsewhere. -/
@[expose]
def threePtScaledSbMetric (b : ℝ) (x y z : Fin 3) : ℝ :=
  if x = y ∧ y = z then 0
  else if (x = 0 ∧ y = 0 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 0) then 3 * b
  else 1

/-- Definitional unfolding of `PaperLib.SbMetric.threePtScaledSbMetric`. -/
lemma threePtScaledSbMetric_def (b : ℝ) (x y z : Fin 3) :
    threePtScaledSbMetric b x y z =
      if x = y ∧ y = z then 0
      else if (x = 0 ∧ y = 0 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 0) then 3 * b
      else 1 := rfl

/-- Pointwise formula for `PaperLib.SbMetric.threePtScaledSbMetric`. -/
@[grind =]
lemma threePtScaledSbMetric_apply (b : ℝ) (x y z : Fin 3) :
    threePtScaledSbMetric b x y z =
      if x = y ∧ y = z then 0
      else if (x = 0 ∧ y = 0 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 0) then 3 * b
      else 1 := rfl

private lemma threePtScaledSbMetric_one_le_of_ne {b : ℝ} (hb : 1 ≤ b) {u v : Fin 3}
    (huv : u ≠ v) : 1 ≤ threePtScaledSbMetric b u u v := by
  rw [threePtScaledSbMetric_def]
  split_ifs with h1 h2
  · exact absurd h1.2 huv
  · linarith
  · exact le_rfl

private lemma threePtScaledSbMetric_nonneg {b : ℝ} (hb : 1 ≤ b) (x y z : Fin 3) :
    0 ≤ threePtScaledSbMetric b x y z := by
  rw [threePtScaledSbMetric_def]
  split_ifs <;> linarith

/-- For every $b \ge 1$, `PaperLib.SbMetric.threePtScaledSbMetric b` is an $S_b$-metric on
`Fin 3`. -/
theorem isSbMetric_threePtScaledSbMetric {b : ℝ} (hb : 1 ≤ b) :
    IsSbMetric b (threePtScaledSbMetric b) := by
  refine ⟨hb, threePtScaledSbMetric_nonneg hb, fun x y z ↦ ?_, fun x y z a ↦ ?_⟩
  · rw [threePtScaledSbMetric_def]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
    · constructor
      · intro h
        exfalso
        linarith
      · exact fun h ↦ absurd h h1
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h1⟩
  · by_cases hdiag : x = y ∧ y = z
    · have hzero : threePtScaledSbMetric b x y z = 0 := by
        simp [threePtScaledSbMetric_def, hdiag]
      rw [hzero]
      exact mul_nonneg (zero_le_one.trans hb)
        (add_nonneg (add_nonneg (threePtScaledSbMetric_nonneg hb x x a)
          (threePtScaledSbMetric_nonneg hb y y a)) (threePtScaledSbMetric_nonneg hb z z a))
    · by_cases hspec : (x = 0 ∧ y = 0 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 0)
      · rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · fin_cases a <;> simp [threePtScaledSbMetric_def] <;> nlinarith
        · fin_cases a <;> simp [threePtScaledSbMetric_def] <;> nlinarith
      · have hval : threePtScaledSbMetric b x y z = 1 := by
          simp [threePtScaledSbMetric_def, hdiag, hspec]
        rw [hval]
        have hne : x ≠ a ∨ y ≠ a ∨ z ≠ a := by
          by_contra hall
          push Not at hall
          exact hdiag ⟨hall.1.trans hall.2.1.symm, hall.2.1.trans hall.2.2.symm⟩
        have hsum1 : 1 ≤ threePtScaledSbMetric b x x a + threePtScaledSbMetric b y y a +
            threePtScaledSbMetric b z z a := by
          have hx_nn := threePtScaledSbMetric_nonneg hb x x a
          have hy_nn := threePtScaledSbMetric_nonneg hb y y a
          have hz_nn := threePtScaledSbMetric_nonneg hb z z a
          rcases hne with hne | hne | hne
          · linarith [threePtScaledSbMetric_one_le_of_ne hb hne]
          · linarith [threePtScaledSbMetric_one_le_of_ne hb hne]
          · linarith [threePtScaledSbMetric_one_le_of_ne hb hne]
        exact one_le_mul_of_one_le_of_one_le hb hsum1

/-- `PaperLib.SbMetric.threePtScaledSbMetric b` is diagonally symmetric on `Fin 3` for every
$b \in \mathbb{R}$. -/
theorem isSymmetric_threePtScaledSbMetric (b : ℝ) :
    IsSymmetric (threePtScaledSbMetric b) := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [threePtScaledSbMetric_def]

/-- For every $b \ge 1$, the induced diagonal function
`PaperLib.SbMetric.inducedBMetric (PaperLib.SbMetric.threePtScaledSbMetric b)` is not a
$b$-metric with the same constant $b$, showing that the constant $\frac{3}{2} b$ in
`PaperLib.SbMetric.IsSbMetric.isBMetric_three_halves_mul` cannot in general be lowered to $b$. -/
theorem not_isBMetric_same_const_threePtScaledSbMetric {b : ℝ} (hb : 1 ≤ b) :
    ¬ BMetric.IsBMetric b (inducedBMetric (threePtScaledSbMetric b)) := by
  intro hd
  have htri := hd.triangle 0 2 1
  simp [inducedBMetric_apply, threePtScaledSbMetric_def] at htri
  linarith

end Witnesses

end PaperLib.SbMetric
