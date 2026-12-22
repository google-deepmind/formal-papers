module

public import PaperLib.Topology.UniformSpace.Premetric
public import PaperLib.Topology.MetricSpace.WeakPrecompact
public import Mathlib.Topology.MetricSpace.Completion

/-!
# $T_0$-Quasi-Metrics, Symmetrization, Bicompletion, and Asymmetric Norms

This module develops $T_0$-quasi-metrics (`PaperLib.Metric.IsT0QuasiMetric`), their maximum and
additive symmetrizations (`Metric.symmetrizeDist`, `PaperLib.Metric.sumSymmetrizeDist`), the
canonical symmetrized metric carrier (`PaperLib.Metric.Symmetrized`) and specialization
partial-order carrier (`PaperLib.Metric.ZeroDist`), directed quasi-nonexpansive and quasi-metric
isometric maps (`PaperLib.Metric.IsQuasiNonexpansive`, `PaperLib.Metric.IsQuasiMetricEmbedding`,
`PaperLib.Metric.IsQuasiMetricIsometry`, `PaperLib.Metric.QuasiMetricEquiv`), contractions
(`PaperLib.Metric.IsQuasiContractionWith`, `PaperLib.Metric.IsQuasiContraction`), bicompleteness
and canonical Hausdorff bicompletion (`PaperLib.Metric.IsBicomplete`,
`PaperLib.Metric.Bicompletion`, `PaperLib.Metric.bicompletionDist`), unique extension of
quasi-nonexpansive maps from $d^s$-dense subsets, asymmetric norms on real vector spaces
(`PaperLib.Metric.AsymmetricNorm`), subspace restrictions (`PaperLib.Metric.restrictQuasiMetric`),
and the canonical upper and lower $T_0$-quasi-metrics on $\mathbb{R}$, $\mathbb{Z}$,
$\mathbb{R} \times \mathbb{R}$, and $\mathrm{Fin}\,n \to \mathbb{R}$.

## Main definitions

- `PaperLib.Metric.IsT0QuasiMetric`, `PaperLib.Metric.sumSymmetrizeDist`: `Prop`-valued typeclass
  for quasi-pseudometrics satisfying $T_0$ point separation and additive symmetrization.
- `PaperLib.Metric.Symmetrized`, `PaperLib.Metric.toSymm`, `PaperLib.Metric.ofSymm`,
  `PaperLib.Metric.isometryEquivSymmetrized`, `PaperLib.Metric.sumSymmetrizeMetricSpace`:
  canonical `MetricSpace` type synonym for $d^s$, isometric bridge to ambient metric spaces, and
  additive symmetrized `MetricSpace`.
- `PaperLib.Metric.ZeroDist`, `PaperLib.Metric.toZeroDist`, `PaperLib.Metric.ofZeroDist`:
  specialization partial-order type synonym ordered by $p \le q \iff d(q, p) = 0$.
- `PaperLib.Metric.IsQuasiNonexpansive`, `PaperLib.Metric.IsQuasiMetricEmbedding`,
  `PaperLib.Metric.IsQuasiMetricIsometry`, `PaperLib.Metric.QuasiMetricEquiv`,
  `PaperLib.Metric.IsQuasiContractionWith`, `PaperLib.Metric.IsQuasiContraction`: directed
  morphisms, bundled equivalences, and directed contractions.
- `PaperLib.Metric.IsBicomplete`, `PaperLib.Metric.Bicompletion`,
  `PaperLib.Metric.bicompletionCoe`, `PaperLib.Metric.bicompletionDist`: bicompleteness and
  canonical Hausdorff bicompletion extending $d$ via `UniformSpace.Completion.extension₂`.
- `PaperLib.Metric.AsymmetricNorm`, `PaperLib.Metric.restrictQuasiMetric`,
  `PaperLib.Metric.restrictSymmIsometryEquiv`, `PaperLib.Metric.upperQuasiMetric`,
  `PaperLib.Metric.lowerQuasiMetric`, `PaperLib.Metric.upperQuasiMetricInt`,
  `PaperLib.Metric.upperQuasiMetricProd`, `PaperLib.Metric.upperQuasiMetricPi`: asymmetric norms,
  subspace restrictions, and canonical upper and lower $T_0$-quasi-metrics.

## Main results

- `PaperLib.Metric.isMetricDist_symmetrizeDist`, `PaperLib.Metric.isMetricDist_sumSymmetrizeDist`,
  `PaperLib.Metric.abs_sub_le_symmetrizeDist_add`: metric symmetrizations and joint $d^s$-Lipschitz
  continuity.
- `PaperLib.Metric.instIsT0QuasiMetricBicompletionDist`,
  `PaperLib.Metric.isBicomplete_bicompletionDist`,
  `PaperLib.Metric.existsUnique_quasiNonexpansive_extension`: bicompletion properties and unique
  quasi-nonexpansive extension from $d^s$-dense subsets into bicomplete targets.
- `PaperLib.Metric.not_isWeakMetric_upperQuasiMetric`,
  `PaperLib.Metric.not_isBicomplete_restrictQuasiMetric_Ioi`: asymmetry and non-bicompleteness
  benchmarks.

## References

- W. A. Wilson, *On Quasi-Metric Spaces*, Amer. J. Math. 53 (1931), 675–684,
  DOI: `10.2307/2371174`.
- P. Fletcher and W. F. Lindgren, *Quasi-Uniform Spaces*, Marcel Dekker, New York, 1982,
  ISBN: `978-0-8247-1839-8`.
- Ș. Cobzaș, *Functional Analysis in Asymmetric Normed Spaces*, Springer Basel, 2013,
  DOI: `10.1007/978-3-0348-0478-3`.
- J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, Cambridge Univ. Press, 2013,
  DOI: `10.1017/cbo9781139524438`.
* Collins Amburo Agyingi, *Nonexpansive Bijections in $T_0$-Quasi-Metric Spaces and Their
  $q$-Hyperconvex Hulls*, arXiv:2610.10077 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set UniformSpace
open scoped NNReal Topology Uniformity

namespace PaperLib.Metric

/-! ### $T_0$-Quasi-Metrics, Continuity Estimate, and Additive Symmetrization -/

section T0QuasiMetric

variable {X Y : Type*}

/-- A real-valued binary function $d : X \to X \to \mathbb{R}$ is a *$T_0$-quasi-metric* on $X$ if
it is a quasi-pseudometric satisfying $T_0$ point separation: $d(x, y) = 0$ and $d(y, x) = 0$
together imply $x = y$. -/
class IsT0QuasiMetric {X : Type*} (d : X → X → ℝ) : Prop where
  /-- Underlying quasi-pseudometric axioms (nonnegativity, zero diagonal, oriented triangle
  inequality). -/
  isQuasiPseudometric : QuasiUniformity.IsQuasiPseudometric d
  /-- Mutual zero-distance point separation: $d(x, y) = 0$ and $d(y, x) = 0$ imply $x = y$. -/
  eq_of_eq_zero : ∀ ⦃x y : X⦄, d x y = 0 → d y x = 0 → x = y

/-- Characterization of `PaperLib.Metric.IsT0QuasiMetric` via
`QuasiUniformity.IsQuasiPseudometric` and mutual zero-distance separation. -/
@[grind =]
theorem isT0QuasiMetric_iff {d : X → X → ℝ} :
    IsT0QuasiMetric d ↔
      QuasiUniformity.IsQuasiPseudometric d ∧ ∀ ⦃x y : X⦄, d x y = 0 → d y x = 0 → x = y :=
  ⟨fun h ↦ ⟨h.isQuasiPseudometric, h.eq_of_eq_zero⟩, fun ⟨hq, hs⟩ ↦ ⟨hq, hs⟩⟩

/-- Every $T_0$-quasi-metric is a premetric. -/
theorem IsT0QuasiMetric.isPremetric (d : X → X → ℝ) [hd : IsT0QuasiMetric d] :
    QuasiUniformity.IsPremetric d := hd.isQuasiPseudometric.isPremetric

/-- Nonnegativity $0 \le d(x, y)$ of a $T_0$-quasi-metric. -/
theorem IsT0QuasiMetric.nonneg (d : X → X → ℝ) [hd : IsT0QuasiMetric d] (x y : X) :
    0 ≤ d x y := hd.isQuasiPseudometric.isPremetric.nonneg x y

/-- Zero diagonal $d(x, x) = 0$ of a $T_0$-quasi-metric. -/
theorem IsT0QuasiMetric.self (d : X → X → ℝ) [hd : IsT0QuasiMetric d] (x : X) :
    d x x = 0 := hd.isQuasiPseudometric.isPremetric.self x

/-- Oriented triangle inequality $d(x, z) \le d(x, y) + d(y, z)$ for a $T_0$-quasi-metric. -/
theorem IsT0QuasiMetric.triangle (d : X → X → ℝ) [hd : IsT0QuasiMetric d] (x y z : X) :
    d x z ≤ d x y + d y z := hd.isQuasiPseudometric.triangle x y z

/-- Mutual vanishing characterization $d(x, y) = 0 \wedge d(y, x) = 0 \iff x = y$ for a
$T_0$-quasi-metric. -/
theorem IsT0QuasiMetric.eq_zero_and_eq_zero_iff {d : X → X → ℝ} [IsT0QuasiMetric d] {x y : X} :
    d x y = 0 ∧ d y x = 0 ↔ x = y :=
  ⟨fun ⟨h₁, h₂⟩ ↦ IsT0QuasiMetric.eq_of_eq_zero h₁ h₂,
    fun h ↦ h ▸ ⟨IsT0QuasiMetric.self d x, IsT0QuasiMetric.self d x⟩⟩

/-- Distinct points in a $T_0$-quasi-metric space have at least one strictly positive directed
distance: $x \ne y \implies 0 < d(x, y) \vee 0 < d(y, x)$. -/
theorem IsT0QuasiMetric.pos_or_pos_of_ne (d : X → X → ℝ) [IsT0QuasiMetric d] {x y : X}
    (hxy : x ≠ y) : 0 < d x y ∨ 0 < d y x := by
  by_contra! h
  exact hxy (IsT0QuasiMetric.eq_of_eq_zero
    (le_antisymm h.1 (IsT0QuasiMetric.nonneg d x y))
    (le_antisymm h.2 (IsT0QuasiMetric.nonneg d y x)))

/-- Every weak metric ($T_1$ quasi-metric) is a $T_0$-quasi-metric. -/
theorem IsWeakMetric.isT0QuasiMetric {d : X → X → ℝ} (hd : IsWeakMetric d) : IsT0QuasiMetric d :=
  ⟨hd.isQuasiPseudometric, fun _ _ h _ ↦ hd.eq_of_eq_zero h⟩

/-- On any metric space $X$, `dist` is a $T_0$-quasi-metric. -/
instance instIsT0QuasiMetricDist [MetricSpace X] : IsT0QuasiMetric (dist : X → X → ℝ) :=
  IsWeakMetric.isT0QuasiMetric (isWeakMetric_dist X)

/-- The dual function $d^*(x, y) = d(y, x)$ of a $T_0$-quasi-metric is a $T_0$-quasi-metric. -/
instance instIsT0QuasiMetricDualPremetric {d : X → X → ℝ} [hd : IsT0QuasiMetric d] :
    IsT0QuasiMetric (QuasiUniformity.dualPremetric d) where
  isQuasiPseudometric := QuasiUniformity.isQuasiPseudometric_dualPremetric_iff.mpr
    hd.isQuasiPseudometric
  eq_of_eq_zero {_ _} h₁ h₂ := hd.eq_of_eq_zero h₂ h₁

/-- The maximum symmetrization $d^s(x, y) = \max(d(x, y), d(y, x))$ of a $T_0$-quasi-metric is a
$T_0$-quasi-metric. -/
instance isT0QuasiMetric_symmetrizeDist {d : X → X → ℝ} [hd : IsT0QuasiMetric d] :
    IsT0QuasiMetric (symmetrizeDist d) where
  isQuasiPseudometric := isQuasiPseudometric_symmetrizeDist hd.isQuasiPseudometric
  eq_of_eq_zero {x y} hxy _ :=
    hd.eq_of_eq_zero
      (le_antisymm ((le_symmetrizeDist_left d x y).trans_eq hxy) (IsT0QuasiMetric.nonneg d x y))
      (le_antisymm ((le_symmetrizeDist_right d x y).trans_eq hxy) (IsT0QuasiMetric.nonneg d y x))

/-- For any $T_0$-quasi-metric $d$, the maximum symmetrization `Metric.symmetrizeDist d` is a
metric distance function (`QuasiUniformity.IsMetricDist`). -/
theorem isMetricDist_symmetrizeDist (d : X → X → ℝ) [hd : IsT0QuasiMetric d] :
    QuasiUniformity.IsMetricDist (symmetrizeDist d) :=
  ⟨QuasiUniformity.isPseudometric_symmetrizeDist hd.isQuasiPseudometric, fun {_ _} hxy ↦
    IsT0QuasiMetric.eq_of_eq_zero (d := symmetrizeDist d) hxy
      ((symmetrizeDist_comm d _ _).trans hxy)⟩

/-- Pulling back a $T_0$-quasi-metric along an injective map $f : Y \to X$ yields a
$T_0$-quasi-metric on $Y$. -/
theorem IsT0QuasiMetric.pullback (d : X → X → ℝ) [IsT0QuasiMetric d] {f : Y → X}
    (hf : Injective f) : IsT0QuasiMetric (fun y₁ y₂ ↦ d (f y₁) (f y₂)) where
  isQuasiPseudometric :=
    ⟨⟨fun y₁ y₂ ↦ IsT0QuasiMetric.nonneg d (f y₁) (f y₂),
      fun y ↦ IsT0QuasiMetric.self d (f y)⟩,
      fun y₁ y₂ y₃ ↦ IsT0QuasiMetric.triangle d (f y₁) (f y₂) (f y₃)⟩
  eq_of_eq_zero {_ _} h₁ h₂ := hf (IsT0QuasiMetric.eq_of_eq_zero h₁ h₂)

/-- Joint Lipschitz continuity estimate for any quasi-pseudometric $d$ with respect to its
maximum symmetrization $d^s$: $|d(x, y) - d(x', y')| \le d^s(x, x') + d^s(y, y')$. -/
theorem abs_sub_le_symmetrizeDist_add {d : X → X → ℝ} (hd : QuasiUniformity.IsQuasiPseudometric d)
    (x y x' y' : X) :
    |d x y - d x' y'| ≤ symmetrizeDist d x x' + symmetrizeDist d y y' := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hd.triangle x x' y, hd.triangle x' y' y,
      le_symmetrizeDist_left d x x', le_symmetrizeDist_right d y y'],
    by linarith [hd.triangle x' x y', hd.triangle x y y',
      le_symmetrizeDist_right d x x', le_symmetrizeDist_left d y y']⟩

/-- Additive symmetrization $d^+(x, y) = d(x, y) + d(y, x)$ of $d : X \to X \to \mathbb{R}$,
defined via the canonical `Metric.symmetrizeSumDist`. -/
@[expose]
def sumSymmetrizeDist (d : X → X → ℝ) (x y : X) : ℝ := symmetrizeSumDist d x y

lemma sumSymmetrizeDist_def (d : X → X → ℝ) : sumSymmetrizeDist d = fun x y ↦ d x y + d y x := rfl

@[simp, grind =] lemma sumSymmetrizeDist_apply (d : X → X → ℝ) (x y : X) :
    sumSymmetrizeDist d x y = d x y + d y x := rfl

/-- Symmetry of `PaperLib.Metric.sumSymmetrizeDist`: $d^+(x, y) = d^+(y, x)$. -/
theorem sumSymmetrizeDist_comm (d : X → X → ℝ) (x y : X) :
    sumSymmetrizeDist d x y = sumSymmetrizeDist d y x := symmetrizeSumDist_comm d x y

/-- Lower comparison $d^s(x, y) \le d^+(x, y)$ between maximum and additive symmetrizations of a
premetric $d$. -/
theorem symmetrizeDist_le_sumSymmetrizeDist {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    (x y : X) : symmetrizeDist d x y ≤ sumSymmetrizeDist d x y :=
  symmetrizeDist_le_symmetrizeSumDist hd x y

/-- Upper comparison $d^+(x, y) \le 2 \, d^s(x, y)$ between additive and maximum symmetrizations. -/
theorem sumSymmetrizeDist_le_two_mul_symmetrizeDist (d : X → X → ℝ) (x y : X) :
    sumSymmetrizeDist d x y ≤ 2 * symmetrizeDist d x y :=
  symmetrizeSumDist_le_two_mul_symmetrizeDist d x y

/-- For any $T_0$-quasi-metric $d$, the additive symmetrization
`PaperLib.Metric.sumSymmetrizeDist d` is a metric distance function
(`QuasiUniformity.IsMetricDist`). -/
theorem isMetricDist_sumSymmetrizeDist (d : X → X → ℝ) [IsT0QuasiMetric d] :
    QuasiUniformity.IsMetricDist (sumSymmetrizeDist d) := by
  refine ⟨⟨⟨⟨fun x y ↦ add_nonneg (IsT0QuasiMetric.nonneg d x y) (IsT0QuasiMetric.nonneg d y x),
    fun x ↦ by simp [IsT0QuasiMetric.self d x]⟩, fun x y z ↦ ?_⟩, sumSymmetrizeDist_comm d⟩,
    fun {x y} hxy ↦ ?_⟩
  · simp only [sumSymmetrizeDist_apply]
    linarith [IsT0QuasiMetric.triangle d x y z, IsT0QuasiMetric.triangle d z y x]
  · simp only [sumSymmetrizeDist_apply] at hxy
    exact IsT0QuasiMetric.eq_of_eq_zero
      (le_antisymm (by linarith [IsT0QuasiMetric.nonneg d y x]) (IsT0QuasiMetric.nonneg d x y))
      (le_antisymm (by linarith [IsT0QuasiMetric.nonneg d x y]) (IsT0QuasiMetric.nonneg d y x))

end T0QuasiMetric

/-! ### Canonical `Symmetrized` Metric Carrier and `ZeroDist` Partial-Order Carrier -/

section Carriers

universe u
variable {X : Type u}

/-- Type synonym for $X$ equipped with the canonical `MetricSpace` structure induced by the maximum
symmetrization $d^s(x, y) = \max(d(x, y), d(y, x))$ of a $T_0$-quasi-metric $d$. -/
@[expose]
def Symmetrized {X : Type u} (_d : X → X → ℝ) : Type u := X

/-- Canonical equivalence from $X$ to `Metric.Symmetrized d`. -/
@[expose]
def toSymm (d : X → X → ℝ) : X ≃ Symmetrized d := Equiv.refl X

/-- Canonical equivalence from `Metric.Symmetrized d` back to $X$. -/
@[expose]
def ofSymm (d : X → X → ℝ) : Symmetrized d ≃ X := Equiv.refl X

@[simp, grind =] lemma toSymm_symm (d : X → X → ℝ) : (toSymm d).symm = ofSymm d := rfl

@[simp, grind =] lemma ofSymm_symm (d : X → X → ℝ) : (ofSymm d).symm = toSymm d := rfl

@[simp, grind =] lemma toSymm_ofSymm (d : X → X → ℝ) (x : Symmetrized d) :
    toSymm d (ofSymm d x) = x := rfl

@[simp, grind =] lemma ofSymm_toSymm (d : X → X → ℝ) (x : X) : ofSymm d (toSymm d x) = x := rfl

/-- Nonemptiness transfers to `Metric.Symmetrized d`. -/
instance instNonemptySymmetrized (d : X → X → ℝ) [Nonempty X] : Nonempty (Symmetrized d) :=
  (ofSymm d).nonempty

/-- Nontriviality transfers to `Metric.Symmetrized d`. -/
instance instNontrivialSymmetrized (d : X → X → ℝ) [Nontrivial X] : Nontrivial (Symmetrized d) :=
  (toSymm d).injective.nontrivial

/-- Countability transfers to `Metric.Symmetrized d`. -/
instance instCountableSymmetrized (d : X → X → ℝ) [Countable X] : Countable (Symmetrized d) :=
  (ofSymm d).injective.countable

/-- Canonical `MetricSpace` structure on `Metric.Symmetrized d` with distance
$d^s(x, y) = \max(d(x, y), d(y, x))$. -/
instance instMetricSpaceSymmetrized {X : Type u} (d : X → X → ℝ) [hd : IsT0QuasiMetric d] :
    MetricSpace (Symmetrized d) where
  dist x y := symmetrizeDist d (ofSymm d x) (ofSymm d y)
  dist_self x := by simp [IsT0QuasiMetric.self d (ofSymm d x)]
  dist_comm x y := symmetrizeDist_comm d (ofSymm d x) (ofSymm d y)
  dist_triangle x y z :=
    (isQuasiPseudometric_symmetrizeDist hd.isQuasiPseudometric).triangle
      (ofSymm d x) (ofSymm d y) (ofSymm d z)
  eq_of_dist_eq_zero hxy :=
    (ofSymm d).injective ((isMetricDist_symmetrizeDist d).eq_of_eq_zero hxy)

/-- The distance between `toSymm d x` and `toSymm d y` in `Symmetrized d` is `symmetrizeDist d x y`.
-/
@[simp, grind =]
theorem dist_toSymm {d : X → X → ℝ} [IsT0QuasiMetric d] (x y : X) :
    dist (toSymm d x) (toSymm d y) = symmetrizeDist d x y := rfl

lemma dist_symmetrized_def {d : X → X → ℝ} [IsT0QuasiMetric d] (x y : Symmetrized d) :
    dist x y = symmetrizeDist d (ofSymm d x) (ofSymm d y) := rfl

/-- Isometric equivalence `X ≃ᵢ Symmetrized d` when an ambient `MetricSpace X` has distance equal
to `Metric.symmetrizeDist d`. -/
@[expose]
def isometryEquivSymmetrized [MetricSpace X] (d : X → X → ℝ) [IsT0QuasiMetric d]
    (h : ∀ x y : X, dist x y = symmetrizeDist d x y) : X ≃ᵢ Symmetrized d where
  toEquiv := toSymm d
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ (h x y).symm

@[simp] lemma isometryEquivSymmetrized_toEquiv [MetricSpace X] (d : X → X → ℝ) [IsT0QuasiMetric d]
    (h : ∀ x y : X, dist x y = symmetrizeDist d x y) :
    (isometryEquivSymmetrized d h).toEquiv = toSymm d := rfl

@[simp] lemma isometryEquivSymmetrized_apply [MetricSpace X] (d : X → X → ℝ) [IsT0QuasiMetric d]
    (h : ∀ x y : X, dist x y = symmetrizeDist d x y) (x : X) :
    isometryEquivSymmetrized d h x = toSymm d x := rfl

@[simp] lemma isometryEquivSymmetrized_symm_apply [MetricSpace X] (d : X → X → ℝ)
    [IsT0QuasiMetric d] (h : ∀ x y : X, dist x y = symmetrizeDist d x y) (x : Symmetrized d) :
    (isometryEquivSymmetrized d h).symm x = ofSymm d x := rfl

/-- Reducible `MetricSpace` structure on $X$ induced by the additive symmetrization
$d^+(x, y) = d(x, y) + d(y, x)$ of a $T_0$-quasi-metric $d$. -/
@[expose, instance_reducible]
def sumSymmetrizeMetricSpace {X : Type u} (d : X → X → ℝ) [IsT0QuasiMetric d] : MetricSpace X where
  dist := symmetrizeSumDist d
  dist_self x := by simp [IsT0QuasiMetric.self d x]
  dist_comm x y := sumSymmetrizeDist_comm d x y
  dist_triangle x y z :=
    (isMetricDist_sumSymmetrizeDist d).isPseudometric.isQuasiPseudometric.triangle x y z
  eq_of_dist_eq_zero hxy := (isMetricDist_sumSymmetrizeDist d).eq_of_eq_zero hxy

@[simp]
theorem dist_sumSymmetrizeMetricSpace (d : X → X → ℝ) [IsT0QuasiMetric d] (x y : X) :
    @dist X (sumSymmetrizeMetricSpace d).toDist x y = sumSymmetrizeDist d x y := rfl

/-- Type synonym for $X$ equipped with the specialization `PartialOrder` of a $T_0$-quasi-metric
$d$, defined by $p \le q \iff d(q, p) = 0$. -/
@[expose]
def ZeroDist {X : Type u} (_d : X → X → ℝ) : Type u := X

/-- Canonical equivalence from $X$ to `Metric.ZeroDist d`. -/
@[expose]
def toZeroDist (d : X → X → ℝ) : X ≃ ZeroDist d := Equiv.refl X

/-- Canonical equivalence from `Metric.ZeroDist d` back to $X$. -/
@[expose]
def ofZeroDist (d : X → X → ℝ) : ZeroDist d ≃ X := Equiv.refl X

@[simp, grind =] lemma toZeroDist_symm (d : X → X → ℝ) : (toZeroDist d).symm = ofZeroDist d := rfl

@[simp, grind =] lemma ofZeroDist_symm (d : X → X → ℝ) : (ofZeroDist d).symm = toZeroDist d := rfl

@[simp, grind =] lemma toZeroDist_ofZeroDist (d : X → X → ℝ) (x : ZeroDist d) :
    toZeroDist d (ofZeroDist d x) = x := rfl

@[simp, grind =] lemma ofZeroDist_toZeroDist (d : X → X → ℝ) (x : X) :
    ofZeroDist d (toZeroDist d x) = x := rfl

/-- Nonemptiness transfers to `Metric.ZeroDist d`. -/
instance instNonemptyZeroDist (d : X → X → ℝ) [Nonempty X] : Nonempty (ZeroDist d) :=
  (ofZeroDist d).nonempty

/-- Nontriviality transfers to `Metric.ZeroDist d`. -/
instance instNontrivialZeroDist (d : X → X → ℝ) [Nontrivial X] : Nontrivial (ZeroDist d) :=
  (toZeroDist d).injective.nontrivial

/-- Countability transfers to `Metric.ZeroDist d`. -/
instance instCountableZeroDist (d : X → X → ℝ) [Countable X] : Countable (ZeroDist d) :=
  (ofZeroDist d).injective.countable

/-- Specialization `PartialOrder` on `Metric.ZeroDist d` ordered by $p \le q \iff d(q, p) = 0$. -/
instance instPartialOrderZeroDist {X : Type u} (d : X → X → ℝ) [IsT0QuasiMetric d] :
    PartialOrder (ZeroDist d) where
  le p q := d (ofZeroDist d q) (ofZeroDist d p) = 0
  le_refl p := IsT0QuasiMetric.self d (ofZeroDist d p)
  le_trans p q r hpq hqr :=
    le_antisymm
      ((IsT0QuasiMetric.triangle d (ofZeroDist d r) (ofZeroDist d q) (ofZeroDist d p)).trans_eq
        (by rw [hqr, hpq, add_zero]))
      (IsT0QuasiMetric.nonneg d (ofZeroDist d r) (ofZeroDist d p))
  le_antisymm p q hpq hqp :=
    (ofZeroDist d).injective (IsT0QuasiMetric.eq_of_eq_zero hqp hpq)

/-- In `Metric.ZeroDist d`, `toZeroDist d p ≤ toZeroDist d q` holds iff `d q p = 0`. -/
@[simp, grind =]
theorem toZeroDist_le_iff {d : X → X → ℝ} [IsT0QuasiMetric d] {p q : X} :
    toZeroDist d p ≤ toZeroDist d q ↔ d q p = 0 := Iff.rfl

end Carriers

/-! ### Directed Morphisms, Contractions, and `QuasiMetricEquiv` -/

section Morphisms

variable {X Y Z : Type*}

/-- A map $F : X \to Y$ is *quasi-nonexpansive* from $(X, d_X)$ to $(Y, d_Y)$ if
$d_Y(F(x), F(y)) \le d_X(x, y)$ for all $x, y \in X$. -/
@[expose]
def IsQuasiNonexpansive (dX : X → X → ℝ) (dY : Y → Y → ℝ) (F : X → Y) : Prop :=
  ∀ x y, dY (F x) (F y) ≤ dX x y

lemma isQuasiNonexpansive_def (dX : X → X → ℝ) (dY : Y → Y → ℝ) (F : X → Y) :
    IsQuasiNonexpansive dX dY F = ∀ x y, dY (F x) (F y) ≤ dX x y := rfl

@[grind =] lemma isQuasiNonexpansive_iff {dX : X → X → ℝ} {dY : Y → Y → ℝ} {F : X → Y} :
    IsQuasiNonexpansive dX dY F ↔ ∀ x y, dY (F x) (F y) ≤ dX x y := Iff.rfl

/-- The identity map is quasi-nonexpansive. -/
protected theorem IsQuasiNonexpansive.id (dX : X → X → ℝ) :
    IsQuasiNonexpansive dX dX (id : X → X) := fun _ _ ↦ le_rfl

/-- Composition of quasi-nonexpansive maps is quasi-nonexpansive. -/
protected theorem IsQuasiNonexpansive.comp {dX : X → X → ℝ} {dY : Y → Y → ℝ} {dZ : Z → Z → ℝ}
    {G : Y → Z} {F : X → Y} (hG : IsQuasiNonexpansive dY dZ G)
    (hF : IsQuasiNonexpansive dX dY F) : IsQuasiNonexpansive dX dZ (G ∘ F) :=
  fun x y ↦ (hG (F x) (F y)).trans (hF x y)

/-- A quasi-nonexpansive map is also quasi-nonexpansive with respect to `dualPremetric`. -/
theorem IsQuasiNonexpansive.dualPremetric {dX : X → X → ℝ} {dY : Y → Y → ℝ} {F : X → Y}
    (hF : IsQuasiNonexpansive dX dY F) :
    IsQuasiNonexpansive (QuasiUniformity.dualPremetric dX) (QuasiUniformity.dualPremetric dY) F :=
  fun x y ↦ hF y x

/-- Every quasi-nonexpansive map is nonexpansive with respect to `Metric.symmetrizeDist`:
$d_Y^s(F(x), F(y)) \le d_X^s(x, y)$. -/
theorem IsQuasiNonexpansive.symmetrizeDist {dX : X → X → ℝ} {dY : Y → Y → ℝ} {F : X → Y}
    (hF : IsQuasiNonexpansive dX dY F) :
    IsQuasiNonexpansive (symmetrizeDist dX) (symmetrizeDist dY) F :=
  fun x y ↦ max_le ((hF x y).trans (le_symmetrizeDist_left dX x y))
    ((hF y x).trans (le_symmetrizeDist_right dX x y))

/-- Every quasi-nonexpansive map between $T_0$-quasi-metric spaces is $1$-Lipschitz between their
`Metric.Symmetrized` metric spaces. -/
theorem IsQuasiNonexpansive.lipschitzWith_symmetrized {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    [IsT0QuasiMetric dX] [IsT0QuasiMetric dY] {F : X → Y} (hF : IsQuasiNonexpansive dX dY F) :
    LipschitzWith 1 (toSymm dY ∘ F ∘ ofSymm dX) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, comp_apply, comp_apply, comp_apply, comp_apply, dist_toSymm,
      dist_symmetrized_def]
    exact hF.symmetrizeDist (ofSymm dX p) (ofSymm dX q)

/-- Every quasi-nonexpansive map is nonexpansive with respect to
`PaperLib.Metric.sumSymmetrizeDist`. -/
theorem IsQuasiNonexpansive.sumSymmetrizeDist {dX : X → X → ℝ} {dY : Y → Y → ℝ} {F : X → Y}
    (hF : IsQuasiNonexpansive dX dY F) :
    IsQuasiNonexpansive (sumSymmetrizeDist dX) (sumSymmetrizeDist dY) F :=
  fun x y ↦ add_le_add (hF x y) (hF y x)

/-- Every quasi-nonexpansive map between $T_0$-quasi-metric spaces is monotone with respect to the
specialization orders on `Metric.ZeroDist`. -/
theorem IsQuasiNonexpansive.monotone_zeroDist {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    [IsT0QuasiMetric dX] [IsT0QuasiMetric dY] {F : X → Y} (hF : IsQuasiNonexpansive dX dY F) :
    Monotone (toZeroDist dY ∘ F ∘ ofZeroDist dX) :=
  fun p q hpq ↦ le_antisymm
    ((hF (ofZeroDist dX q) (ofZeroDist dX p)).trans_eq hpq)
    (IsT0QuasiMetric.nonneg dY (F (ofZeroDist dX q)) (F (ofZeroDist dX p)))

/-- A map $F : X \to Y$ is a *quasi-metric isometric embedding* from $(X, d_X)$ into $(Y, d_Y)$ if
$d_Y(F(x), F(y)) = d_X(x, y)$ for all $x, y \in X$. -/
@[expose]
def IsQuasiMetricEmbedding (dX : X → X → ℝ) (dY : Y → Y → ℝ) (F : X → Y) : Prop :=
  ∀ x y, dY (F x) (F y) = dX x y

lemma isQuasiMetricEmbedding_def (dX : X → X → ℝ) (dY : Y → Y → ℝ) (F : X → Y) :
    IsQuasiMetricEmbedding dX dY F = ∀ x y, dY (F x) (F y) = dX x y := rfl

@[grind =] lemma isQuasiMetricEmbedding_iff {dX : X → X → ℝ} {dY : Y → Y → ℝ} {F : X → Y} :
    IsQuasiMetricEmbedding dX dY F ↔ ∀ x y, dY (F x) (F y) = dX x y := Iff.rfl

/-- The identity map is a quasi-metric isometric embedding. -/
protected theorem IsQuasiMetricEmbedding.id (dX : X → X → ℝ) :
    IsQuasiMetricEmbedding dX dX (id : X → X) := fun _ _ ↦ rfl

/-- Composition of quasi-metric isometric embeddings is a quasi-metric isometric embedding. -/
protected theorem IsQuasiMetricEmbedding.comp {dX : X → X → ℝ} {dY : Y → Y → ℝ} {dZ : Z → Z → ℝ}
    {G : Y → Z} {F : X → Y} (hG : IsQuasiMetricEmbedding dY dZ G)
    (hF : IsQuasiMetricEmbedding dX dY F) : IsQuasiMetricEmbedding dX dZ (G ∘ F) :=
  fun x y ↦ (hG (F x) (F y)).trans (hF x y)

/-- Every quasi-metric isometric embedding is quasi-nonexpansive. -/
theorem IsQuasiMetricEmbedding.isQuasiNonexpansive {dX : X → X → ℝ} {dY : Y → Y → ℝ} {F : X → Y}
    (hF : IsQuasiMetricEmbedding dX dY F) : IsQuasiNonexpansive dX dY F :=
  fun x y ↦ (hF x y).le

/-- Every quasi-metric isometric embedding out of a $T_0$-quasi-metric space is injective. -/
theorem IsQuasiMetricEmbedding.injective {dX : X → X → ℝ} {dY : Y → Y → ℝ} [IsT0QuasiMetric dX]
    {F : X → Y} (hF : IsQuasiMetricEmbedding dX dY F) : Injective F := by
  intro x y hxy
  have h₁ : dX x y = 0 := by rw [← hF x y, hxy, hF y y, IsT0QuasiMetric.self dX y]
  have h₂ : dX y x = 0 := by rw [← hF y x, hxy, hF y y, IsT0QuasiMetric.self dX y]
  exact IsT0QuasiMetric.eq_of_eq_zero h₁ h₂

/-- A quasi-metric isometric embedding preserves `Metric.symmetrizeDist`. -/
theorem IsQuasiMetricEmbedding.symmetrizeDist {dX : X → X → ℝ} {dY : Y → Y → ℝ} {F : X → Y}
    (hF : IsQuasiMetricEmbedding dX dY F) :
    IsQuasiMetricEmbedding (symmetrizeDist dX) (symmetrizeDist dY) F :=
  fun x y ↦ by simp only [symmetrizeDist_apply, hF x y, hF y x]

/-- A map $F : X \to Y$ is a *quasi-metric isometry* between $(X, d_X)$ and $(Y, d_Y)$ if it is a
bijective quasi-metric isometric embedding. -/
@[expose]
def IsQuasiMetricIsometry (dX : X → X → ℝ) (dY : Y → Y → ℝ) (F : X → Y) : Prop :=
  Bijective F ∧ IsQuasiMetricEmbedding dX dY F

lemma isQuasiMetricIsometry_def (dX : X → X → ℝ) (dY : Y → Y → ℝ) (F : X → Y) :
    IsQuasiMetricIsometry dX dY F = (Bijective F ∧ IsQuasiMetricEmbedding dX dY F) := rfl

@[simp, grind =] lemma isQuasiMetricIsometry_iff {dX : X → X → ℝ} {dY : Y → Y → ℝ} {F : X → Y} :
    IsQuasiMetricIsometry dX dY F ↔ Bijective F ∧ IsQuasiMetricEmbedding dX dY F := Iff.rfl

/-- The identity map is a quasi-metric isometry. -/
protected theorem IsQuasiMetricIsometry.id (dX : X → X → ℝ) :
    IsQuasiMetricIsometry dX dX (id : X → X) := ⟨bijective_id, IsQuasiMetricEmbedding.id dX⟩

/-- Composition of quasi-metric isometries is a quasi-metric isometry. -/
protected theorem IsQuasiMetricIsometry.comp {dX : X → X → ℝ} {dY : Y → Y → ℝ} {dZ : Z → Z → ℝ}
    {G : Y → Z} {F : X → Y} (hG : IsQuasiMetricIsometry dY dZ G)
    (hF : IsQuasiMetricIsometry dX dY F) : IsQuasiMetricIsometry dX dZ (G ∘ F) :=
  ⟨hG.1.comp hF.1, hG.2.comp hF.2⟩

/-- Bundled directed isometric equivalence between $(X, d_X)$ and $(Y, d_Y)$. -/
structure QuasiMetricEquiv {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) extends X ≃ Y where
  /-- Exact preservation of directed distances: $d_Y(e(x), e(y)) = d_X(x, y)$. -/
  map_dist' : ∀ x y, dY (toFun x) (toFun y) = dX x y

namespace QuasiMetricEquiv

section Basic

variable {dX : X → X → ℝ} {dY : Y → Y → ℝ} {dZ : Z → Z → ℝ}

/-- `EquivLike` instance for `Metric.QuasiMetricEquiv`. -/
instance instEquivLike : EquivLike (QuasiMetricEquiv dX dY) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective'
    | ⟨_, _⟩, ⟨_, _⟩, h, _ => by congr; exact Equiv.coe_fn_injective h

@[ext] theorem ext ⦃e₁ e₂ : QuasiMetricEquiv dX dY⦄ (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] lemma coe_toEquiv (e : QuasiMetricEquiv dX dY) : ⇑e.toEquiv = e := rfl

@[simp] lemma coe_mk (e : X ≃ Y) (h : ∀ x y, dY (e x) (e y) = dX x y) : ⇑(mk e h) = e := rfl

/-- Pointwise preservation of directed distances by a `Metric.QuasiMetricEquiv`. -/
theorem map_dist (e : QuasiMetricEquiv dX dY) (x y : X) : dY (e x) (e y) = dX x y :=
  e.map_dist' x y

/-- Every `Metric.QuasiMetricEquiv` is a quasi-metric isometric embedding. -/
theorem isQuasiMetricEmbedding (e : QuasiMetricEquiv dX dY) : IsQuasiMetricEmbedding dX dY e :=
  e.map_dist

/-- Every `Metric.QuasiMetricEquiv` is a quasi-metric isometry. -/
theorem isQuasiMetricIsometry (e : QuasiMetricEquiv dX dY) : IsQuasiMetricIsometry dX dY e :=
  ⟨EquivLike.bijective e, e.map_dist⟩

/-- Identity `Metric.QuasiMetricEquiv` on $(X, d_X)$. -/
@[expose]
protected def refl (dX : X → X → ℝ) : QuasiMetricEquiv dX dX where
  toEquiv := Equiv.refl X
  map_dist' _ _ := rfl

@[simp] lemma refl_apply (dX : X → X → ℝ) (x : X) : QuasiMetricEquiv.refl dX x = x := rfl

/-- Inverse of a `Metric.QuasiMetricEquiv`. -/
@[expose]
protected def symm (e : QuasiMetricEquiv dX dY) : QuasiMetricEquiv dY dX where
  toEquiv := e.toEquiv.symm
  map_dist' y₁ y₂ :=
    (e.map_dist _ _).symm.trans (congrArg₂ dY (e.right_inv y₁) (e.right_inv y₂))

@[simp] lemma symm_apply_apply (e : QuasiMetricEquiv dX dY) (x : X) : e.symm (e x) = x :=
  e.left_inv x

@[simp] lemma apply_symm_apply (e : QuasiMetricEquiv dX dY) (y : Y) : e (e.symm y) = y :=
  e.right_inv y

@[simp] lemma symm_symm (e : QuasiMetricEquiv dX dY) : e.symm.symm = e := rfl

/-- Composition of `Metric.QuasiMetricEquiv` equivalences. -/
@[expose]
protected def trans (e₁ : QuasiMetricEquiv dX dY) (e₂ : QuasiMetricEquiv dY dZ) :
    QuasiMetricEquiv dX dZ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_dist' x y := (e₂.map_dist (e₁ x) (e₁ y)).trans (e₁.map_dist x y)

@[simp] lemma trans_apply (e₁ : QuasiMetricEquiv dX dY) (e₂ : QuasiMetricEquiv dY dZ) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Promote an unbundled `Metric.IsQuasiMetricIsometry` bijection $F : X \to Y$ to a bundled
`Metric.QuasiMetricEquiv`. -/
@[expose]
noncomputable def ofBijectiveIsometry {F : X → Y} (hF : IsQuasiMetricIsometry dX dY F) :
    QuasiMetricEquiv dX dY where
  toEquiv := Equiv.ofBijective F hF.1
  map_dist' x y := hF.2 x y

@[simp] lemma ofBijectiveIsometry_apply {F : X → Y} (hF : IsQuasiMetricIsometry dX dY F) (x : X) :
    ofBijectiveIsometry hF x = F x := rfl

/-- Induced `IsometryEquiv` between `Symmetrized dX` and `Symmetrized dY`. -/
@[expose]
def toSymmIsometryEquiv [IsT0QuasiMetric dX] [IsT0QuasiMetric dY] (e : QuasiMetricEquiv dX dY) :
    Symmetrized dX ≃ᵢ Symmetrized dY where
  toEquiv := (ofSymm dX).trans (e.toEquiv.trans (toSymm dY))
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    change dist (toSymm dY (e (ofSymm dX p))) (toSymm dY (e (ofSymm dX q))) = dist p q
    rw [dist_toSymm, dist_symmetrized_def]
    exact e.isQuasiMetricEmbedding.symmetrizeDist (ofSymm dX p) (ofSymm dX q)

@[simp] lemma toSymmIsometryEquiv_apply [IsT0QuasiMetric dX] [IsT0QuasiMetric dY]
    (e : QuasiMetricEquiv dX dY) (p : Symmetrized dX) :
    e.toSymmIsometryEquiv p = toSymm dY (e (ofSymm dX p)) := rfl

@[simp] lemma toSymmIsometryEquiv_symm_apply [IsT0QuasiMetric dX] [IsT0QuasiMetric dY]
    (e : QuasiMetricEquiv dX dY) (q : Symmetrized dY) :
    e.toSymmIsometryEquiv.symm q = toSymm dX (e.symm (ofSymm dY q)) := rfl

/-- Induced `OrderIso` between the specialization posets `ZeroDist dX` and `ZeroDist dY`. -/
@[expose]
def toZeroDistOrderIso [IsT0QuasiMetric dX] [IsT0QuasiMetric dY] (e : QuasiMetricEquiv dX dY) :
    ZeroDist dX ≃o ZeroDist dY where
  toEquiv := (ofZeroDist dX).trans (e.toEquiv.trans (toZeroDist dY))
  map_rel_iff' {p q} := by
    change toZeroDist dY (e (ofZeroDist dX p)) ≤ toZeroDist dY (e (ofZeroDist dX q)) ↔ p ≤ q
    rw [toZeroDist_le_iff, e.map_dist]; rfl

@[simp] lemma toZeroDistOrderIso_apply [IsT0QuasiMetric dX] [IsT0QuasiMetric dY]
    (e : QuasiMetricEquiv dX dY) (p : ZeroDist dX) :
    e.toZeroDistOrderIso p = toZeroDist dY (e (ofZeroDist dX p)) := rfl

@[simp] lemma toZeroDistOrderIso_symm_apply [IsT0QuasiMetric dX] [IsT0QuasiMetric dY]
    (e : QuasiMetricEquiv dX dY) (q : ZeroDist dY) :
    e.toZeroDistOrderIso.symm q = toZeroDist dX (e.symm (ofZeroDist dY q)) := rfl

end Basic

end QuasiMetricEquiv

/-- A self-map $T : X \to X$ is a *quasi-contraction with constant $c$* for $d$ if
$d(T(x), T(y)) \le c \, d(x, y)$ for all $x, y \in X$. -/
@[expose]
def IsQuasiContractionWith (d : X → X → ℝ) (c : ℝ) (T : X → X) : Prop :=
  ∀ x y, d (T x) (T y) ≤ c * d x y

lemma isQuasiContractionWith_def (d : X → X → ℝ) (c : ℝ) (T : X → X) :
    IsQuasiContractionWith d c T = ∀ x y, d (T x) (T y) ≤ c * d x y := rfl

@[grind =] lemma isQuasiContractionWith_iff {d : X → X → ℝ} {c : ℝ} {T : X → X} :
    IsQuasiContractionWith d c T ↔ ∀ x y, d (T x) (T y) ≤ c * d x y := Iff.rfl

/-- For $c \ge 0$, a $c$-quasi-contraction is also a $c$-contraction for `symmetrizeDist d`. -/
theorem IsQuasiContractionWith.symmetrizeDist {d : X → X → ℝ} {c : ℝ} {T : X → X} (hc : 0 ≤ c)
    (hT : IsQuasiContractionWith d c T) : IsQuasiContractionWith (symmetrizeDist d) c T :=
  fun x y ↦ max_le
    ((hT x y).trans (mul_le_mul_of_nonneg_left (le_symmetrizeDist_left d x y) hc))
    ((hT y x).trans (mul_le_mul_of_nonneg_left (le_symmetrizeDist_right d x y) hc))

/-- A self-map $T : X \to X$ is a *strict quasi-contraction* for $d$ if there exists $c \in (0, 1)$
such that `IsQuasiContractionWith d c T` holds. -/
@[expose]
def IsQuasiContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ c, 0 < c ∧ c < 1 ∧ IsQuasiContractionWith d c T

lemma isQuasiContraction_def (d : X → X → ℝ) (T : X → X) :
    IsQuasiContraction d T = ∃ c, 0 < c ∧ c < 1 ∧ IsQuasiContractionWith d c T := rfl

@[grind =] lemma isQuasiContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsQuasiContraction d T ↔ ∃ c, 0 < c ∧ c < 1 ∧ IsQuasiContractionWith d c T := Iff.rfl

/-- Every strict quasi-contraction with respect to a premetric $d$ is quasi-nonexpansive. -/
theorem IsQuasiContraction.isQuasiNonexpansive_of_isPremetric {d : X → X → ℝ}
    (hd : QuasiUniformity.IsPremetric d) {T : X → X} (hT : IsQuasiContraction d T) :
    IsQuasiNonexpansive d d T := by
  obtain ⟨c, _, hc₁, hTc⟩ := hT
  exact fun x y ↦ (hTc x y).trans (mul_le_of_le_one_left (hd.nonneg x y) hc₁.le)

/-- Every strict quasi-contraction on a $T_0$-quasi-metric space is quasi-nonexpansive. -/
theorem IsQuasiContraction.isQuasiNonexpansive {d : X → X → ℝ} [IsT0QuasiMetric d] {T : X → X}
    (hT : IsQuasiContraction d T) : IsQuasiNonexpansive d d T :=
  hT.isQuasiNonexpansive_of_isPremetric (IsT0QuasiMetric.isPremetric d)

/-- Every strict quasi-contraction induces a strict contraction for `Metric.symmetrizeDist`. -/
theorem IsQuasiContraction.symmetrizeDist {d : X → X → ℝ} {T : X → X}
    (hT : IsQuasiContraction d T) : IsQuasiContraction (symmetrizeDist d) T := by
  obtain ⟨c, hc₀, hc₁, hTc⟩ := hT
  exact ⟨c, hc₀, hc₁, hTc.symmetrizeDist hc₀.le⟩

end Morphisms

/-! ### Subspace Restriction -/

section Restriction

variable {X : Type*}

/-- Subspace restriction of $d : X \to X \to \mathbb{R}$ to a subset $A \subseteq X$. -/
@[expose]
def restrictQuasiMetric (d : X → X → ℝ) (A : Set X) (x y : A) : ℝ := d x.val y.val

lemma restrictQuasiMetric_def (d : X → X → ℝ) (A : Set X) :
    restrictQuasiMetric d A = fun x y : A ↦ d x.val y.val := rfl

@[simp, grind =] lemma restrictQuasiMetric_apply (d : X → X → ℝ) (A : Set X) (x y : A) :
    restrictQuasiMetric d A x y = d x.val y.val := rfl

/-- Restricting a $T_0$-quasi-metric to any subset $A \subseteq X$ yields a $T_0$-quasi-metric on
$A$. -/
instance instIsT0QuasiMetricRestrictQuasiMetric {d : X → X → ℝ} [IsT0QuasiMetric d] (A : Set X) :
    IsT0QuasiMetric (restrictQuasiMetric d A) :=
  IsT0QuasiMetric.pullback d Subtype.val_injective

/-- The subtype inclusion `Subtype.val : A → X` is a quasi-metric isometric embedding. -/
theorem isQuasiMetricEmbedding_subtypeVal (d : X → X → ℝ) (A : Set X) :
    IsQuasiMetricEmbedding (restrictQuasiMetric d A) d (Subtype.val : A → X) := fun _ _ ↦ rfl

/-- Canonical isometric equivalence `Symmetrized (restrictQuasiMetric d A) ≃ᵢ (toSymm d '' A)`
identifying the symmetrized metric of a restricted $T_0$-quasi-metric with the metric subspace
`toSymm d '' A` of `Symmetrized d`. -/
@[expose]
def restrictSymmIsometryEquiv {d : X → X → ℝ} [IsT0QuasiMetric d] (A : Set X) :
    Symmetrized (restrictQuasiMetric d A) ≃ᵢ (toSymm d '' A) where
  toFun p :=
    ⟨toSymm d (ofSymm (restrictQuasiMetric d A) p).val,
      (ofSymm (restrictQuasiMetric d A) p).val, (ofSymm (restrictQuasiMetric d A) p).property, rfl⟩
  invFun q :=
    toSymm (restrictQuasiMetric d A)
      ⟨ofSymm d q.val, by obtain ⟨x, hx, hxq⟩ := q.property; simpa [← hxq] using hx⟩
  left_inv p := by simp
  right_inv q := Subtype.ext (by simp)
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

@[simp] lemma restrictSymmIsometryEquiv_coe_apply {d : X → X → ℝ} [IsT0QuasiMetric d] (A : Set X)
    (p : Symmetrized (restrictQuasiMetric d A)) :
    ((restrictSymmIsometryEquiv A p : toSymm d '' A) : Symmetrized d) =
      toSymm d (ofSymm (restrictQuasiMetric d A) p).val := rfl

end Restriction

/-! ### Bicompleteness, Canonical Bicompletion, and Dense Nonexpansive Extension -/

section Bicompletion

universe u v
variable {X : Type u} {Y : Type v}

/-- A $T_0$-quasi-metric $d$ on $X$ is *bicomplete* if its symmetrized metric space
`Metric.Symmetrized d` is complete (`CompleteSpace (Symmetrized d)`). -/
@[expose]
def IsBicomplete {X : Type*} (d : X → X → ℝ) [IsT0QuasiMetric d] : Prop :=
  CompleteSpace (Symmetrized d)

lemma isBicomplete_def (d : X → X → ℝ) [IsT0QuasiMetric d] :
    IsBicomplete d = CompleteSpace (Symmetrized d) := rfl

@[simp, grind =] lemma isBicomplete_iff {d : X → X → ℝ} [IsT0QuasiMetric d] :
    IsBicomplete d ↔ CompleteSpace (Symmetrized d) := Iff.rfl

/-- When an ambient `MetricSpace X` satisfies `dist x y = symmetrizeDist d x y`, bicompleteness of
$d$ is equivalent to `CompleteSpace X`. -/
theorem isBicomplete_iff_completeSpace [MetricSpace X] (d : X → X → ℝ) [IsT0QuasiMetric d]
    (h : ∀ x y : X, dist x y = symmetrizeDist d x y) : IsBicomplete d ↔ CompleteSpace X :=
  (isometryEquivSymmetrized d h).completeSpace_iff.symm

/-- On any metric space $X$, `IsBicomplete dist` is equivalent to `CompleteSpace X`. -/
theorem isBicomplete_dist_iff_completeSpace [MetricSpace X] :
    IsBicomplete (dist : X → X → ℝ) ↔ CompleteSpace X :=
  isBicomplete_iff_completeSpace (dist : X → X → ℝ) fun x y ↦ by
    simp [symmetrizeDist_apply, dist_comm]

/-- Bicompleteness is preserved along `Metric.QuasiMetricEquiv`. -/
theorem QuasiMetricEquiv.isBicomplete_iff {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    [IsT0QuasiMetric dX] [IsT0QuasiMetric dY] (e : QuasiMetricEquiv dX dY) :
    IsBicomplete dX ↔ IsBicomplete dY := e.toSymmIsometryEquiv.completeSpace_iff

/-- A $T_0$-quasi-metric $d$ is bicomplete iff its dual `QuasiUniformity.dualPremetric d` is
bicomplete. -/
theorem isBicomplete_dualPremetric_iff {d : X → X → ℝ} [IsT0QuasiMetric d] :
    IsBicomplete (QuasiUniformity.dualPremetric d) ↔ IsBicomplete d := by
  let e : Symmetrized (QuasiUniformity.dualPremetric d) ≃ᵢ Symmetrized d :=
    { toEquiv := (ofSymm (QuasiUniformity.dualPremetric d)).trans (toSymm d)
      isometry_toFun := Isometry.of_dist_eq fun p q ↦ by simp [dist_symmetrized_def, max_comm] }
  exact e.completeSpace_iff

/-- Joint $2$-Lipschitz property of $(x, y) \mapsto d(\mathrm{ofSymm}\,x, \mathrm{ofSymm}\,y)$ on
`Symmetrized d × Symmetrized d`. -/
theorem lipschitzWith_uncurry_symmetrized (d : X → X → ℝ) [hd : IsT0QuasiMetric d] :
    LipschitzWith 2 (uncurry fun x y : Symmetrized d ↦ d (ofSymm d x) (ofSymm d y)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq, uncurry, uncurry, NNReal.coe_ofNat, Prod.dist_eq]
  have h := abs_sub_le_symmetrizeDist_add hd.isQuasiPseudometric
    (ofSymm d p.1) (ofSymm d p.2) (ofSymm d q.1) (ofSymm d q.2)
  rw [← dist_symmetrized_def, ← dist_symmetrized_def] at h
  linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]

/-- Uniform continuity in two variables of
$(x, y) \mapsto d(\mathrm{ofSymm}\,x, \mathrm{ofSymm}\,y)$ on `Symmetrized d`. -/
theorem uniformContinuous₂_symmetrized (d : X → X → ℝ) [IsT0QuasiMetric d] :
    UniformContinuous₂ (fun x y : Symmetrized d ↦ d (ofSymm d x) (ofSymm d y)) :=
  (lipschitzWith_uncurry_symmetrized d).uniformContinuous

/-- Canonical Hausdorff bicompletion of $(X, d)$, realized as the uniform completion
`UniformSpace.Completion (Symmetrized d)` of its symmetrized metric space. -/
abbrev Bicompletion (d : X → X → ℝ) [IsT0QuasiMetric d] : Type u :=
  UniformSpace.Completion (Symmetrized d)

/-- Canonical embedding of $X$ into `Metric.Bicompletion d`. -/
@[expose]
def bicompletionCoe (d : X → X → ℝ) [IsT0QuasiMetric d] (x : X) : Bicompletion d :=
  (toSymm d x : UniformSpace.Completion (Symmetrized d))

lemma bicompletionCoe_def (d : X → X → ℝ) [IsT0QuasiMetric d] (x : X) :
    bicompletionCoe d x = (toSymm d x : UniformSpace.Completion (Symmetrized d)) := rfl

/-- Canonical $T_0$-quasi-metric on `Metric.Bicompletion d`, obtained by extending $d$ along the
uniform completion of `Symmetrized d`. -/
@[expose]
noncomputable def bicompletionDist (d : X → X → ℝ) [IsT0QuasiMetric d] :
    Bicompletion d → Bicompletion d → ℝ :=
  UniformSpace.Completion.extension₂ (fun x y : Symmetrized d ↦ d (ofSymm d x) (ofSymm d y))

lemma bicompletionDist_def (d : X → X → ℝ) [IsT0QuasiMetric d] :
    bicompletionDist d = UniformSpace.Completion.extension₂
      (fun x y : Symmetrized d ↦ d (ofSymm d x) (ofSymm d y)) := rfl

/-- Evaluation of `Metric.bicompletionDist` on embedded points recovers $d(x, y)$. -/
@[simp, grind =]
theorem bicompletionDist_coe {d : X → X → ℝ} [IsT0QuasiMetric d] (x y : X) :
    bicompletionDist d (bicompletionCoe d x) (bicompletionCoe d y) = d x y :=
  UniformSpace.Completion.extension₂_coe_coe (uniformContinuous₂_symmetrized d)
    (toSymm d x) (toSymm d y)

private lemma bicompletionDist_coe_symm {d : X → X → ℝ} [IsT0QuasiMetric d]
    (a b : Symmetrized d) :
    bicompletionDist d (a : Bicompletion d) (b : Bicompletion d) = d (ofSymm d a) (ofSymm d b) :=
  UniformSpace.Completion.extension₂_coe_coe (uniformContinuous₂_symmetrized d) a b

/-- Uniform continuity of `Metric.bicompletionDist` on `Bicompletion d × Bicompletion d`. -/
theorem uniformContinuous₂_bicompletionDist (d : X → X → ℝ) [IsT0QuasiMetric d] :
    UniformContinuous₂ (bicompletionDist d) :=
  UniformSpace.Completion.uniformContinuous_extension₂ _

/-- Joint continuity of `Metric.bicompletionDist` on `Bicompletion d × Bicompletion d`. -/
theorem continuous_bicompletionDist (d : X → X → ℝ) [IsT0QuasiMetric d] :
    Continuous (uncurry (bicompletionDist d)) :=
  (uniformContinuous₂_bicompletionDist d).continuous

private lemma continuous_bicompletionDist_comp {Z : Type*} [TopologicalSpace Z] {d : X → X → ℝ}
    [IsT0QuasiMetric d] {f g : Z → Bicompletion d} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ bicompletionDist d (f z) (g z)) :=
  (continuous_bicompletionDist d).comp (hf.prodMk hg)

/-- The maximum symmetrization of `Metric.bicompletionDist d` coincides everywhere with the
metric-completion distance `dist` on `Metric.Bicompletion d`. -/
@[grind =]
theorem symmetrizeDist_bicompletionDist_eq_dist {d : X → X → ℝ} [IsT0QuasiMetric d]
    (u v : Bicompletion d) : symmetrizeDist (bicompletionDist d) u v = dist u v := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq ((continuous_bicompletionDist_comp continuous_fst continuous_snd).max
      (continuous_bicompletionDist_comp continuous_snd continuous_fst)) continuous_dist)
    fun a b ↦ ?_
  rw [symmetrizeDist_apply, bicompletionDist_coe_symm, bicompletionDist_coe_symm,
    UniformSpace.Completion.dist_eq, dist_symmetrized_def, symmetrizeDist_apply]

/-- `Metric.bicompletionDist d` is a $T_0$-quasi-metric on `Metric.Bicompletion d`. -/
instance instIsT0QuasiMetricBicompletionDist {d : X → X → ℝ} [IsT0QuasiMetric d] :
    IsT0QuasiMetric (bicompletionDist d) where
  isQuasiPseudometric := by
    refine ⟨⟨fun u v ↦ ?_, fun u ↦ ?_⟩, fun u v w ↦ ?_⟩
    · refine UniformSpace.Completion.induction_on₂ u v
        (isClosed_le continuous_const
          (continuous_bicompletionDist_comp continuous_fst continuous_snd)) fun a b ↦ ?_
      rw [bicompletionDist_coe_symm]; exact IsT0QuasiMetric.nonneg d (ofSymm d a) (ofSymm d b)
    · refine UniformSpace.Completion.induction_on u
        (isClosed_eq (continuous_bicompletionDist_comp continuous_id continuous_id)
          continuous_const) fun a ↦ ?_
      rw [bicompletionDist_coe_symm]; exact IsT0QuasiMetric.self d (ofSymm d a)
    · refine UniformSpace.Completion.induction_on₃ u v w
        (isClosed_le (continuous_bicompletionDist_comp continuous_fst
            (continuous_snd.comp continuous_snd))
          ((continuous_bicompletionDist_comp continuous_fst
              (continuous_fst.comp continuous_snd)).add
            (continuous_bicompletionDist_comp (continuous_fst.comp continuous_snd)
              (continuous_snd.comp continuous_snd)))) fun a b c ↦ ?_
      rw [bicompletionDist_coe_symm, bicompletionDist_coe_symm, bicompletionDist_coe_symm]
      exact IsT0QuasiMetric.triangle d (ofSymm d a) (ofSymm d b) (ofSymm d c)
  eq_of_eq_zero {u v} huv hvu :=
    eq_of_dist_eq_zero <| by
      rw [← symmetrizeDist_bicompletionDist_eq_dist, symmetrizeDist_apply, huv, hvu, max_self]

/-- `Metric.bicompletionDist d` is bicomplete. -/
theorem isBicomplete_bicompletionDist (d : X → X → ℝ) [IsT0QuasiMetric d] :
    IsBicomplete (bicompletionDist d) :=
  (isBicomplete_iff_completeSpace (bicompletionDist d)
    fun u v ↦ (symmetrizeDist_bicompletionDist_eq_dist u v).symm).mpr inferInstance

/-- The canonical embedding `Metric.bicompletionCoe d` has $d^s$-dense range in
`Metric.Bicompletion d`. -/
theorem denseRange_bicompletionCoe (d : X → X → ℝ) [IsT0QuasiMetric d] :
    DenseRange (bicompletionCoe d) := by
  have hrng : range (bicompletionCoe d) =
      range ((↑) : Symmetrized d → UniformSpace.Completion (Symmetrized d)) := by
    change range (((↑) : Symmetrized d → Bicompletion d) ∘ toSymm d) = _
    rw [range_comp, (toSymm d).surjective.range_eq, image_univ]
  rw [DenseRange, hrng]
  exact UniformSpace.Completion.denseRange_coe

/-- The canonical embedding `Metric.bicompletionCoe d` is a quasi-metric isometric embedding. -/
theorem isQuasiMetricEmbedding_bicompletionCoe (d : X → X → ℝ) [IsT0QuasiMetric d] :
    IsQuasiMetricEmbedding d (bicompletionDist d) (bicompletionCoe d) :=
  fun x y ↦ bicompletionDist_coe x y

/-- **Unique quasi-nonexpansive extension from a $d^s$-dense subset**: if $A \subseteq X$ has dense
image in `Symmetrized dX`, $(Y, d_Y)$ is a bicomplete $T_0$-quasi-metric space, and $f : A \to Y$
is quasi-nonexpansive on $(A, d_X|_A)$, then there exists a unique quasi-nonexpansive map
$F : X \to Y$ extending $f$. -/
theorem existsUnique_quasiNonexpansive_extension {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    [IsT0QuasiMetric dX] [IsT0QuasiMetric dY] {A : Set X} {f : A → Y} (hY : IsBicomplete dY)
    (hA : Dense (toSymm dX '' A))
    (hf : IsQuasiNonexpansive (restrictQuasiMetric dX A) dY f) :
    ∃! F : X → Y, IsQuasiNonexpansive dX dY F ∧ ∀ a : A, F a.val = f a := by
  have _ : CompleteSpace (Symmetrized dY) := hY
  let S : Set (Symmetrized dX) := toSymm dX '' A
  have hmem : ∀ s : S, ofSymm dX s.val ∈ A := fun s ↦ by
    obtain ⟨x, hx, hxs⟩ := s.property; simpa [← hxs] using hx
  let g : S → Symmetrized dY := fun s ↦ toSymm dY (f ⟨ofSymm dX s.val, hmem s⟩)
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_symmetrized_def]
    exact hf.symmetrizeDist ⟨ofSymm dX s₁.val, hmem s₁⟩ ⟨ofSymm dX s₂.val, hmem s₂⟩
  have hui : IsUniformInducing ((↑) : S → Symmetrized dX) := isUniformInducing_val S
  have hdense : DenseRange ((↑) : S → Symmetrized dX) := Dense.denseRange_subtypeVal hA
  let G : Symmetrized dX → Symmetrized dY := (hui.isDenseInducing hdense).extend g
  have hG_cont : Continuous G :=
    (uniformContinuous_uniformly_extend hui hdense hg_lip.uniformContinuous).continuous
  have hG_eq : ∀ s : S, G s.val = g s :=
    uniformly_extend_of_ind hui hdense hg_lip.uniformContinuous
  refine ⟨fun x ↦ ofSymm dY (G (toSymm dX x)), ⟨fun x x' ↦ ?_, fun a ↦ ?_⟩, ?_⟩
  · have hclosed : IsClosed {p : Symmetrized dX × Symmetrized dX |
        dY (ofSymm dY (G p.1)) (ofSymm dY (G p.2)) ≤ dX (ofSymm dX p.1) (ofSymm dX p.2)} :=
      isClosed_le ((lipschitzWith_uncurry_symmetrized dY).continuous.comp
          ((hG_cont.comp continuous_fst).prodMk (hG_cont.comp continuous_snd)))
        (lipschitzWith_uncurry_symmetrized dX).continuous
    have hsub : S ×ˢ S ⊆ {p : Symmetrized dX × Symmetrized dX |
        dY (ofSymm dY (G p.1)) (ofSymm dY (G p.2)) ≤ dX (ofSymm dX p.1) (ofSymm dX p.2)} := by
      rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂⟩
      change dY (ofSymm dY (G (⟨p₁, hp₁⟩ : S).val)) (ofSymm dY (G (⟨p₂, hp₂⟩ : S).val)) ≤ _
      rw [hG_eq ⟨p₁, hp₁⟩, hG_eq ⟨p₂, hp₂⟩]
      simpa only [g, ofSymm_toSymm, restrictQuasiMetric_apply] using
        hf ⟨ofSymm dX p₁, hmem ⟨p₁, hp₁⟩⟩ ⟨ofSymm dX p₂, hmem ⟨p₂, hp₂⟩⟩
    have huniv : (toSymm dX x, toSymm dX x') ∈ {p : Symmetrized dX × Symmetrized dX |
        dY (ofSymm dY (G p.1)) (ofSymm dY (G p.2)) ≤ dX (ofSymm dX p.1) (ofSymm dX p.2)} :=
      ((hA.prod hA).closure_eq ▸ closure_minimal hsub hclosed) (mem_univ _)
    simpa only [Set.mem_ofPred_eq, ofSymm_toSymm] using huniv
  · have haS : toSymm dX a.val ∈ S := ⟨a.val, a.property, rfl⟩
    have hval := hG_eq ⟨toSymm dX a.val, haS⟩
    simp only [hval, g, ofSymm_toSymm]
  · rintro F' ⟨hF'ne, hF'eq⟩
    have hG' : G = toSymm dY ∘ F' ∘ ofSymm dX :=
      uniformly_extend_unique hui hdense
        (fun s ↦ by simp only [comp_apply, g, hF'eq ⟨ofSymm dX s.val, hmem s⟩])
        hF'ne.lipschitzWith_symmetrized.continuous
    ext x
    simpa only [comp_apply, ofSymm_toSymm] using
      (congrArg (ofSymm dY) (congrFun hG' (toSymm dX x))).symm

end Bicompletion

/-! ### Asymmetric Norms on Real Vector Spaces -/

section AsymmetricNorm

/-- An *asymmetric norm* on a real vector space $E$ is a nonnegative positively homogeneous
subadditive functional $p : E \to \mathbb{R}$ satisfying $T_0$ separation ($p(v) = 0$ and
$p(-v) = 0$ imply $v = 0$). -/
structure AsymmetricNorm (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- Underlying real-valued functional on $E$. -/
  toFun : E → ℝ
  /-- Nonnegativity $0 \le p(v)$ for all $v \in E$. -/
  nonneg' : ∀ v, 0 ≤ toFun v
  /-- Asymmetric $T_0$ point separation: $p(v) = 0$ and $p(-v) = 0$ imply $v = 0$. -/
  eq_zero_of_eq_zero' : ∀ v, toFun v = 0 → toFun (-v) = 0 → v = 0
  /-- Nonnegative scalar homogeneity $p(r \cdot v) = r \, p(v)$ for $r \ge 0$. -/
  smul_nonneg' : ∀ (r : ℝ), 0 ≤ r → ∀ v, toFun (r • v) = r * toFun v
  /-- Subadditivity $p(u + v) \le p(u) + p(v)$ for all $u, v \in E$. -/
  add_le' : ∀ u v, toFun (u + v) ≤ toFun u + toFun v

namespace AsymmetricNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `FunLike` instance coercing an `Metric.AsymmetricNorm E` to `E → ℝ`. -/
instance instFunLike : FunLike (AsymmetricNorm E) E ℝ where
  coe p := p.toFun
  coe_injective
    | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl => rfl

@[ext] theorem ext ⦃p q : AsymmetricNorm E⦄ (h : ∀ v, p v = q v) : p = q := DFunLike.ext p q h

@[simp] lemma coe_mk (f : E → ℝ) (h₁ h₂ h₃ h₄) : ⇑(mk f h₁ h₂ h₃ h₄) = f := rfl

/-- Nonnegativity $0 \le p(v)$ of an asymmetric norm. -/
theorem nonneg (p : AsymmetricNorm E) (v : E) : 0 ≤ p v := p.nonneg' v

/-- Asymmetric zero separation: $p(v) = 0$ and $p(-v) = 0$ imply $v = 0$. -/
theorem eq_zero_of_eq_zero (p : AsymmetricNorm E) {v : E} (hv : p v = 0) (hnv : p (-v) = 0) :
    v = 0 := p.eq_zero_of_eq_zero' v hv hnv

/-- Positive homogeneity $p(r \cdot v) = r \, p(v)$ for $r \ge 0$. -/
theorem map_smul_of_nonneg (p : AsymmetricNorm E) {r : ℝ} (hr : 0 ≤ r) (v : E) :
    p (r • v) = r * p v := p.smul_nonneg' r hr v

/-- Subadditivity $p(u + v) \le p(u) + p(v)$ of an asymmetric norm. -/
theorem map_add_le (p : AsymmetricNorm E) (u v : E) : p (u + v) ≤ p u + p v := p.add_le' u v

/-- Every asymmetric norm vanishes at $0$: $p(0) = 0$. -/
@[simp, grind =]
theorem map_zero (p : AsymmetricNorm E) : p 0 = 0 := by
  simpa using p.map_smul_of_nonneg le_rfl (0 : E)

/-- The symmetrized norm $\|v\|_p^s = \max(p(v), p(-v))$ associated to an asymmetric norm $p$. -/
@[expose]
def symmNorm (p : AsymmetricNorm E) (v : E) : ℝ := max (p v) (p (-v))

lemma symmNorm_def (p : AsymmetricNorm E) : p.symmNorm = fun v ↦ max (p v) (p (-v)) := rfl

@[simp, grind =] lemma symmNorm_apply (p : AsymmetricNorm E) (v : E) :
    p.symmNorm v = max (p v) (p (-v)) := rfl

/-- Nonnegativity of `AsymmetricNorm.symmNorm`. -/
theorem symmNorm_nonneg (p : AsymmetricNorm E) (v : E) : 0 ≤ p.symmNorm v :=
  (p.nonneg v).trans (le_max_left _ _)

lemma symmNorm_zero (p : AsymmetricNorm E) : p.symmNorm 0 = 0 := by simp [symmNorm_apply]

lemma symmNorm_neg (p : AsymmetricNorm E) (v : E) : p.symmNorm (-v) = p.symmNorm v := by
  simp [symmNorm_apply, max_comm]

/-- Zero separation for `AsymmetricNorm.symmNorm`: $\|v\|_p^s = 0 \iff v = 0$. -/
theorem symmNorm_eq_zero_iff (p : AsymmetricNorm E) {v : E} : p.symmNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ p.eq_zero_of_eq_zero ?_ ?_, fun hv ↦ hv ▸ p.symmNorm_zero⟩
  · exact le_antisymm ((le_max_left (p v) (p (-v))).trans_eq h) (p.nonneg v)
  · exact le_antisymm ((le_max_right (p v) (p (-v))).trans_eq h) (p.nonneg (-v))

/-- Triangle inequality for `AsymmetricNorm.symmNorm`. -/
theorem symmNorm_add_le (p : AsymmetricNorm E) (u v : E) :
    p.symmNorm (u + v) ≤ p.symmNorm u + p.symmNorm v :=
  max_le ((p.map_add_le u v).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) <| by
    rw [neg_add]
    exact (p.map_add_le (-u) (-v)).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Full real scalar homogeneity $\|r \cdot v\|_p^s = |r| \, \|v\|_p^s$ for `symmNorm`. -/
theorem symmNorm_smul (p : AsymmetricNorm E) (r : ℝ) (v : E) :
    p.symmNorm (r • v) = |r| * p.symmNorm v := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr, symmNorm_apply, ← smul_neg, p.map_smul_of_nonneg hr,
      p.map_smul_of_nonneg hr, ← mul_max_of_nonneg _ _ hr, symmNorm_apply]
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr.le
    have h₁ : r • v = (-r) • (-v) := by simp
    have h₂ : -(r • v) = (-r) • v := by simp [neg_smul]
    rw [abs_of_neg hr, symmNorm_apply, h₂, h₁, p.map_smul_of_nonneg hnr,
      p.map_smul_of_nonneg hnr, ← mul_max_of_nonneg _ _ hnr, max_comm, symmNorm_apply]

/-- Reducible `NormedAddCommGroup` structure on $E$ with norm `p.symmNorm`. -/
@[expose, instance_reducible]
def toNormedAddCommGroup (p : AsymmetricNorm E) : NormedAddCommGroup E where
  norm := p.symmNorm
  dist u v := p.symmNorm (-u + v)
  dist_eq _ _ := rfl
  dist_self _ := by simp
  dist_comm u v := by rw [show -u + v = -(-v + u) by abel, p.symmNorm_neg]
  dist_triangle u v w := by
    rw [show -u + w = (-u + v) + (-v + w) by abel]
    exact p.symmNorm_add_le (-u + v) (-v + w)
  eq_of_dist_eq_zero huv := neg_add_eq_zero.mp (p.symmNorm_eq_zero_iff.mp huv)

/-- Reducible `NormedSpace ℝ E` structure associated to `p.toNormedAddCommGroup`. -/
@[expose, instance_reducible]
def toNormedSpace (p : AsymmetricNorm E) :
    @NormedSpace ℝ E _ p.toNormedAddCommGroup.toSeminormedAddCommGroup :=
  let _ : NormedAddCommGroup E := p.toNormedAddCommGroup
  { norm_smul_le := fun r v ↦ by
      change p.symmNorm (r • v) ≤ ‖r‖ * p.symmNorm v
      rw [Real.norm_eq_abs, p.symmNorm_smul] }

/-- Translation-invariant $T_0$-quasi-metric $d_p(v, w) = p(w - v)$ induced by an asymmetric norm
$p$. -/
@[expose]
def quasiMetric (p : AsymmetricNorm E) (v w : E) : ℝ := p (w - v)

lemma quasiMetric_def (p : AsymmetricNorm E) : p.quasiMetric = fun v w ↦ p (w - v) := rfl

@[simp, grind =] lemma quasiMetric_apply (p : AsymmetricNorm E) (v w : E) :
    p.quasiMetric v w = p (w - v) := rfl

/-- For every asymmetric norm $p$, `p.quasiMetric` is a $T_0$-quasi-metric on $E$. -/
instance instIsT0QuasiMetricQuasiMetric (p : AsymmetricNorm E) : IsT0QuasiMetric p.quasiMetric where
  isQuasiPseudometric :=
    ⟨⟨fun v w ↦ p.nonneg (w - v), fun _ ↦ by simp⟩, fun u v w ↦ by
      simpa only [quasiMetric_apply, show w - u = (v - u) + (w - v) by abel] using
        p.map_add_le (v - u) (w - v)⟩
  eq_of_eq_zero {_ _} hvw hwv :=
    (sub_eq_zero.mp (p.eq_zero_of_eq_zero hvw (by simpa [neg_sub] using hwv))).symm

/-- The maximum symmetrization of `p.quasiMetric` equals `p.symmNorm (w - v)`. -/
@[simp, grind =]
theorem symmetrizeDist_quasiMetric_eq_symmNorm (p : AsymmetricNorm E) (v w : E) :
    symmetrizeDist p.quasiMetric v w = p.symmNorm (w - v) := by
  simp [symmetrizeDist_apply, symmNorm_apply, neg_sub]

/-- Reverse triangle inequality $|p(u) - p(v)| \le \|u - v\|_p^s$ for an asymmetric norm $p$. -/
theorem abs_sub_le_symmNorm (p : AsymmetricNorm E) (u v : E) :
    |p u - p v| ≤ p.symmNorm (u - v) := by
  rw [abs_sub_le_iff, symmNorm_apply, neg_sub]
  exact ⟨by have h : p u ≤ p (u - v) + p v := by simpa [sub_add_cancel] using p.map_add_le (u - v) v
            linarith [le_max_left (p (u - v)) (p (v - u))],
    by have h : p v ≤ p (v - u) + p u := by simpa [sub_add_cancel] using p.map_add_le (v - u) u
       linarith [le_max_right (p (u - v)) (p (v - u))]⟩

end AsymmetricNorm

/-- Canonical asymmetric norm $p_+(t) = \max(t, 0)$ on $\mathbb{R}$. -/
@[expose]
def upperAsymmetricNorm : AsymmetricNorm ℝ where
  toFun t := max t 0
  nonneg' _ := le_max_right _ _
  eq_zero_of_eq_zero' t ht hnt := by linarith [(max_le_iff.mp ht.le).1, (max_le_iff.mp hnt.le).1]
  smul_nonneg' r hr t := by simpa [smul_eq_mul] using (mul_max_of_nonneg t 0 hr).symm
  add_le' s t := max_le (by linarith [le_max_left s 0, le_max_left t 0])
    (add_nonneg (le_max_right s 0) (le_max_right t 0))

@[simp, grind =] lemma upperAsymmetricNorm_apply (t : ℝ) : upperAsymmetricNorm t = max t 0 := rfl

end AsymmetricNorm

/-! ### Canonical Upper and Lower $T_0$-Quasi-Metrics and Benchmarks -/

section CanonicalQuasiMetrics

/-- Canonical *upper quasi-metric* $u(s, t) = \max(t - s, 0)$ on $\mathbb{R}$. -/
@[expose]
def upperQuasiMetric (s t : ℝ) : ℝ := max (t - s) 0

lemma upperQuasiMetric_def : upperQuasiMetric = fun s t : ℝ ↦ max (t - s) 0 := rfl

@[simp, grind =] lemma upperQuasiMetric_apply (s t : ℝ) : upperQuasiMetric s t = max (t - s) 0 :=
  rfl

/-- `Metric.upperQuasiMetric` coincides with `Metric.upperAsymmetricNorm.quasiMetric`. -/
theorem upperQuasiMetric_eq_upperAsymmetricNorm_quasiMetric :
    upperQuasiMetric = upperAsymmetricNorm.quasiMetric := rfl

/-- `Metric.upperQuasiMetric` is a $T_0$-quasi-metric on $\mathbb{R}$. -/
instance instIsT0QuasiMetricUpperQuasiMetric : IsT0QuasiMetric upperQuasiMetric :=
  upperAsymmetricNorm.instIsT0QuasiMetricQuasiMetric

/-- The maximum symmetrization of `Metric.upperQuasiMetric` is the standard metric on
$\mathbb{R}$. -/
@[grind =]
theorem symmetrizeDist_upperQuasiMetric_eq_dist (s t : ℝ) :
    symmetrizeDist upperQuasiMetric s t = dist s t := by
  rw [symmetrizeDist_apply, upperQuasiMetric_apply, upperQuasiMetric_apply, Real.dist_eq]
  rcases le_total s t with hst | hts
  · rw [max_eq_left (sub_nonneg.mpr hst), max_eq_right (sub_nonpos.mpr hst),
      max_eq_left (sub_nonneg.mpr hst), abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  · rw [max_eq_right (sub_nonpos.mpr hts), max_eq_left (sub_nonneg.mpr hts),
      max_eq_right (sub_nonneg.mpr hts), abs_of_nonneg (sub_nonneg.mpr hts)]

/-- Isometric equivalence `ℝ ≃ᵢ Symmetrized upperQuasiMetric`. -/
@[expose]
def upperQuasiMetricSymmIsometryEquiv : ℝ ≃ᵢ Symmetrized upperQuasiMetric :=
  isometryEquivSymmetrized upperQuasiMetric fun s t ↦
    (symmetrizeDist_upperQuasiMetric_eq_dist s t).symm

/-- `Metric.upperQuasiMetric` on $\mathbb{R}$ is bicomplete. -/
theorem isBicomplete_upperQuasiMetric : IsBicomplete upperQuasiMetric :=
  (isBicomplete_iff_completeSpace upperQuasiMetric fun s t ↦
    (symmetrizeDist_upperQuasiMetric_eq_dist s t).symm).mpr inferInstance

/-- The specialization order of `Metric.upperQuasiMetric` on `ZeroDist upperQuasiMetric` agrees
with the standard linear order on $\mathbb{R}$. -/
theorem toZeroDist_upperQuasiMetric_le_iff {s t : ℝ} :
    toZeroDist upperQuasiMetric s ≤ toZeroDist upperQuasiMetric t ↔ s ≤ t := by
  rw [toZeroDist_le_iff, upperQuasiMetric_apply]
  exact ⟨fun h ↦ sub_nonpos.mp ((le_max_left (s - t) 0).trans_eq h),
    fun h ↦ max_eq_right (sub_nonpos.mpr h)⟩

/-- Order isomorphism `ℝ ≃o ZeroDist upperQuasiMetric`. -/
@[expose]
def upperQuasiMetricZeroDistOrderIso : ℝ ≃o ZeroDist upperQuasiMetric where
  toEquiv := toZeroDist upperQuasiMetric
  map_rel_iff' := toZeroDist_upperQuasiMetric_le_iff

/-- Canonical *lower quasi-metric* $\ell(s, t) = \max(s - t, 0)$ on $\mathbb{R}$. -/
@[expose]
def lowerQuasiMetric (s t : ℝ) : ℝ := max (s - t) 0

lemma lowerQuasiMetric_def : lowerQuasiMetric = fun s t : ℝ ↦ max (s - t) 0 := rfl

@[simp, grind =] lemma lowerQuasiMetric_apply (s t : ℝ) : lowerQuasiMetric s t = max (s - t) 0 :=
  rfl

/-- `Metric.lowerQuasiMetric` is the dual `QuasiUniformity.dualPremetric upperQuasiMetric`. -/
theorem lowerQuasiMetric_eq_dualPremetric_upperQuasiMetric :
    lowerQuasiMetric = QuasiUniformity.dualPremetric upperQuasiMetric := rfl

/-- `Metric.lowerQuasiMetric` is a $T_0$-quasi-metric on $\mathbb{R}$. -/
instance instIsT0QuasiMetricLowerQuasiMetric : IsT0QuasiMetric lowerQuasiMetric :=
  instIsT0QuasiMetricDualPremetric (d := upperQuasiMetric)

/-- The maximum symmetrization of `Metric.lowerQuasiMetric` is the standard metric on
$\mathbb{R}$. -/
@[grind =]
theorem symmetrizeDist_lowerQuasiMetric_eq_dist (s t : ℝ) :
    symmetrizeDist lowerQuasiMetric s t = dist s t := by
  rw [lowerQuasiMetric_eq_dualPremetric_upperQuasiMetric, symmetrizeDist_dualPremetric,
    symmetrizeDist_upperQuasiMetric_eq_dist]

/-- Isometric equivalence `ℝ ≃ᵢ Symmetrized lowerQuasiMetric`. -/
@[expose]
def lowerQuasiMetricSymmIsometryEquiv : ℝ ≃ᵢ Symmetrized lowerQuasiMetric :=
  isometryEquivSymmetrized lowerQuasiMetric fun s t ↦
    (symmetrizeDist_lowerQuasiMetric_eq_dist s t).symm

/-- `Metric.lowerQuasiMetric` on $\mathbb{R}$ is bicomplete. -/
theorem isBicomplete_lowerQuasiMetric : IsBicomplete lowerQuasiMetric :=
  (isBicomplete_iff_completeSpace lowerQuasiMetric fun s t ↦
    (symmetrizeDist_lowerQuasiMetric_eq_dist s t).symm).mpr inferInstance

/-- Canonical *upper quasi-metric* $u_{\mathbb{Z}}(m, n) = \max((n : \mathbb{R}) - (m : \mathbb{R}),
0)$ on $\mathbb{Z}$. -/
@[expose]
def upperQuasiMetricInt (m n : ℤ) : ℝ := max ((n : ℝ) - (m : ℝ)) 0

lemma upperQuasiMetricInt_def :
    upperQuasiMetricInt = fun m n : ℤ ↦ max ((n : ℝ) - (m : ℝ)) 0 := rfl

@[simp, grind =] lemma upperQuasiMetricInt_apply (m n : ℤ) :
    upperQuasiMetricInt m n = max ((n : ℝ) - (m : ℝ)) 0 := rfl

/-- `Metric.upperQuasiMetricInt` is a $T_0$-quasi-metric on $\mathbb{Z}$. -/
instance instIsT0QuasiMetricUpperQuasiMetricInt : IsT0QuasiMetric upperQuasiMetricInt :=
  IsT0QuasiMetric.pullback upperQuasiMetric Int.cast_injective

/-- The maximum symmetrization of `Metric.upperQuasiMetricInt` is the standard metric on
$\mathbb{Z}$. -/
@[grind =]
theorem symmetrizeDist_upperQuasiMetricInt_eq_dist (m n : ℤ) :
    symmetrizeDist upperQuasiMetricInt m n = dist m n :=
  (symmetrizeDist_upperQuasiMetric_eq_dist (m : ℝ) (n : ℝ)).trans (Int.dist_eq m n).symm

/-- Isometric equivalence `ℤ ≃ᵢ Symmetrized upperQuasiMetricInt`. -/
@[expose]
def upperQuasiMetricIntSymmIsometryEquiv : ℤ ≃ᵢ Symmetrized upperQuasiMetricInt :=
  isometryEquivSymmetrized upperQuasiMetricInt fun m n ↦
    (symmetrizeDist_upperQuasiMetricInt_eq_dist m n).symm

/-- `Metric.upperQuasiMetricInt` on $\mathbb{Z}$ is bicomplete. -/
theorem isBicomplete_upperQuasiMetricInt : IsBicomplete upperQuasiMetricInt :=
  (isBicomplete_iff_completeSpace upperQuasiMetricInt fun m n ↦
    (symmetrizeDist_upperQuasiMetricInt_eq_dist m n).symm).mpr inferInstance

/-- Canonical product *upper quasi-metric* on $\mathbb{R} \times \mathbb{R}$:
$u_{\times}((p_1, p_2), (q_1, q_2)) = \max(\max(q_1 - p_1, 0), \max(q_2 - p_2, 0))$. -/
@[expose]
def upperQuasiMetricProd (p q : ℝ × ℝ) : ℝ := max (max (q.1 - p.1) 0) (max (q.2 - p.2) 0)

lemma upperQuasiMetricProd_def :
    upperQuasiMetricProd = fun p q : ℝ × ℝ ↦ max (max (q.1 - p.1) 0) (max (q.2 - p.2) 0) := rfl

@[simp, grind =] lemma upperQuasiMetricProd_apply (p q : ℝ × ℝ) :
    upperQuasiMetricProd p q = max (max (q.1 - p.1) 0) (max (q.2 - p.2) 0) := rfl

/-- The maximum symmetrization of `Metric.upperQuasiMetricProd` is the product sup-metric on
$\mathbb{R} \times \mathbb{R}$. -/
@[grind =]
theorem symmetrizeDist_upperQuasiMetricProd_eq_dist (p q : ℝ × ℝ) :
    symmetrizeDist upperQuasiMetricProd p q = dist p q := by
  rw [symmetrizeDist_apply, upperQuasiMetricProd_apply, upperQuasiMetricProd_apply,
    max_max_max_comm, ← upperQuasiMetric_apply, ← upperQuasiMetric_apply,
    ← upperQuasiMetric_apply, ← upperQuasiMetric_apply, ← symmetrizeDist_apply,
    ← symmetrizeDist_apply, symmetrizeDist_upperQuasiMetric_eq_dist,
    symmetrizeDist_upperQuasiMetric_eq_dist, Prod.dist_eq]

/-- `Metric.upperQuasiMetricProd` is a $T_0$-quasi-metric on $\mathbb{R} \times \mathbb{R}$. -/
instance instIsT0QuasiMetricUpperQuasiMetricProd : IsT0QuasiMetric upperQuasiMetricProd where
  isQuasiPseudometric :=
    ⟨⟨fun _ _ ↦ le_trans (le_max_right _ _) (le_max_left _ _), fun _ ↦ by simp⟩,
      fun p q r ↦ max_le
        ((IsT0QuasiMetric.triangle upperQuasiMetric p.1 q.1 r.1).trans
          (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((IsT0QuasiMetric.triangle upperQuasiMetric p.2 q.2 r.2).trans
          (add_le_add (le_max_right _ _) (le_max_right _ _)))⟩
  eq_of_eq_zero {p q} hpq hqp :=
    eq_of_dist_eq_zero <| by
      rw [← symmetrizeDist_upperQuasiMetricProd_eq_dist, symmetrizeDist_apply, hpq, hqp, max_self]

/-- Isometric equivalence `(ℝ × ℝ) ≃ᵢ Symmetrized upperQuasiMetricProd`. -/
@[expose]
def upperQuasiMetricProdSymmIsometryEquiv : (ℝ × ℝ) ≃ᵢ Symmetrized upperQuasiMetricProd :=
  isometryEquivSymmetrized upperQuasiMetricProd fun p q ↦
    (symmetrizeDist_upperQuasiMetricProd_eq_dist p q).symm

/-- `Metric.upperQuasiMetricProd` on $\mathbb{R} \times \mathbb{R}$ is bicomplete. -/
theorem isBicomplete_upperQuasiMetricProd : IsBicomplete upperQuasiMetricProd :=
  (isBicomplete_iff_completeSpace upperQuasiMetricProd fun p q ↦
    (symmetrizeDist_upperQuasiMetricProd_eq_dist p q).symm).mpr inferInstance

/-- Canonical coordinatewise *upper quasi-metric* on $\mathrm{Fin}\,n \to \mathbb{R}$:
$u_n(x, y) = \max_{i \in \mathrm{Fin}\,n} \max(y_i - x_i, 0)$ (equal to $0$ when $n = 0$). -/
@[expose]
def upperQuasiMetricPi (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.fold max 0 fun i ↦ max (y i - x i) 0

lemma upperQuasiMetricPi_def (n : ℕ) :
    upperQuasiMetricPi n = fun x y : Fin n → ℝ ↦
      Finset.univ.fold max 0 fun i ↦ max (y i - x i) 0 := rfl

@[simp, grind =] lemma upperQuasiMetricPi_apply (n : ℕ) (x y : Fin n → ℝ) :
    upperQuasiMetricPi n x y = Finset.univ.fold max 0 fun i ↦ max (y i - x i) 0 := rfl

private lemma nonneg_upperQuasiMetricPi (n : ℕ) (x y : Fin n → ℝ) : 0 ≤ upperQuasiMetricPi n x y :=
  (Finset.le_fold_max 0).mpr (Or.inl le_rfl)

private lemma coord_le_upperQuasiMetricPi {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    max (y i - x i) 0 ≤ upperQuasiMetricPi n x y :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

/-- The maximum symmetrization of `Metric.upperQuasiMetricPi n` coincides with the standard
sup-metric `dist` on `Fin n → ℝ` for every $n \in \mathbb{N}$. -/
@[grind =]
theorem symmetrizeDist_upperQuasiMetricPi_eq_dist (n : ℕ) (x y : Fin n → ℝ) :
    symmetrizeDist (upperQuasiMetricPi n) x y = dist x y := by
  refine le_antisymm ?_ ?_
  · have hbound : ∀ u v : Fin n → ℝ, upperQuasiMetricPi n u v ≤ dist u v := fun u v ↦
      (Finset.fold_max_le _).mpr ⟨dist_nonneg, fun i _ ↦
        ((le_max_left _ _).trans_eq (symmetrizeDist_upperQuasiMetric_eq_dist (u i) (v i))).trans
          (dist_le_pi_dist u v i)⟩
    exact max_le (hbound x y) ((hbound y x).trans_eq (dist_comm y x))
  · refine (dist_pi_le_iff
      ((nonneg_upperQuasiMetricPi n x y).trans (le_max_left _ _))).mpr fun i ↦ ?_
    rw [← symmetrizeDist_upperQuasiMetric_eq_dist, symmetrizeDist_apply]
    exact max_le ((coord_le_upperQuasiMetricPi x y i).trans (le_max_left _ _))
      ((coord_le_upperQuasiMetricPi y x i).trans (le_max_right _ _))

/-- `Metric.upperQuasiMetricPi n` is a $T_0$-quasi-metric on `Fin n → ℝ` for every
$n \in \mathbb{N}$. -/
instance instIsT0QuasiMetricUpperQuasiMetricPi (n : ℕ) :
    IsT0QuasiMetric (upperQuasiMetricPi n) where
  isQuasiPseudometric :=
    ⟨⟨nonneg_upperQuasiMetricPi n, fun x ↦ le_antisymm
        ((Finset.fold_max_le 0).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩) (nonneg_upperQuasiMetricPi n x x)⟩,
      fun x y z ↦ (Finset.fold_max_le _).mpr
        ⟨add_nonneg (nonneg_upperQuasiMetricPi n x y) (nonneg_upperQuasiMetricPi n y z),
          fun i _ ↦ (IsT0QuasiMetric.triangle upperQuasiMetric (x i) (y i) (z i)).trans
            (add_le_add (coord_le_upperQuasiMetricPi x y i)
              (coord_le_upperQuasiMetricPi y z i))⟩⟩
  eq_of_eq_zero {x y} hxy hyx :=
    eq_of_dist_eq_zero <| by
      rw [← symmetrizeDist_upperQuasiMetricPi_eq_dist, symmetrizeDist_apply, hxy, hyx, max_self]

/-- Isometric equivalence `(Fin n → ℝ) ≃ᵢ Symmetrized (upperQuasiMetricPi n)`. -/
@[expose]
def upperQuasiMetricPiSymmIsometryEquiv (n : ℕ) :
    (Fin n → ℝ) ≃ᵢ Symmetrized (upperQuasiMetricPi n) :=
  isometryEquivSymmetrized (upperQuasiMetricPi n) fun x y ↦
    (symmetrizeDist_upperQuasiMetricPi_eq_dist n x y).symm

/-- `Metric.upperQuasiMetricPi n` on `Fin n → ℝ` is bicomplete for every $n \in \mathbb{N}$. -/
theorem isBicomplete_upperQuasiMetricPi (n : ℕ) : IsBicomplete (upperQuasiMetricPi n) :=
  (isBicomplete_iff_completeSpace (upperQuasiMetricPi n) fun x y ↦
    (symmetrizeDist_upperQuasiMetricPi_eq_dist n x y).symm).mpr inferInstance

/-! ### Positive and Negative Separation and Bicompleteness Benchmarks -/

/-- `Metric.upperQuasiMetric` is *not* a weak metric ($T_1$ quasi-metric), because
$u(1, 0) = \max(0 - 1, 0) = 0$ whereas $1 \ne 0$. -/
theorem not_isWeakMetric_upperQuasiMetric : ¬ IsWeakMetric upperQuasiMetric := fun h ↦ by
  have h0 : upperQuasiMetric 1 0 = 0 := by norm_num [upperQuasiMetric_apply]
  exact one_ne_zero (h.eq_of_eq_zero h0)

/-- `Metric.lowerQuasiMetric` is *not* a weak metric, because $\ell(0, 1) = 0$ whereas $0 \ne 1$.
-/
theorem not_isWeakMetric_lowerQuasiMetric : ¬ IsWeakMetric lowerQuasiMetric := fun h ↦
  not_isWeakMetric_upperQuasiMetric
    (isWeakMetric_dualPremetric_iff.mp (lowerQuasiMetric_eq_dualPremetric_upperQuasiMetric ▸ h))

/-- `Metric.upperQuasiMetricInt` is *not* a weak metric, because $u_{\mathbb{Z}}(1, 0) = 0$ whereas
$1 \ne 0$. -/
theorem not_isWeakMetric_upperQuasiMetricInt : ¬ IsWeakMetric upperQuasiMetricInt := fun h ↦ by
  have h0 : upperQuasiMetricInt 1 0 = 0 := by norm_num [upperQuasiMetricInt_apply]
  exact one_ne_zero (h.eq_of_eq_zero h0)

/-- `Metric.upperQuasiMetricProd` is *not* a weak metric. -/
theorem not_isWeakMetric_upperQuasiMetricProd : ¬ IsWeakMetric upperQuasiMetricProd := fun h ↦ by
  have h0 : upperQuasiMetricProd (1, 0) (0, 0) = 0 := by norm_num [upperQuasiMetricProd_apply]
  exact one_ne_zero (congrArg Prod.fst (h.eq_of_eq_zero h0))

/-- For $n > 0$, `Metric.upperQuasiMetricPi n` is *not* a weak metric. -/
theorem not_isWeakMetric_upperQuasiMetricPi {n : ℕ} (hn : 0 < n) :
    ¬ IsWeakMetric (upperQuasiMetricPi n) := fun h ↦ by
  have h0 : upperQuasiMetricPi n (fun _ ↦ 1) (fun _ ↦ 0) = 0 :=
    le_antisymm ((Finset.fold_max_le 0).mpr ⟨le_rfl, fun _ _ ↦ by norm_num⟩)
      (nonneg_upperQuasiMetricPi n _ _)
  exact one_ne_zero (congrFun (h.eq_of_eq_zero h0) ⟨0, hn⟩)

/-- Sharpness at $n = 0$: on the subsingleton `Fin 0 → ℝ`, `Metric.upperQuasiMetricPi 0` *is* a
weak metric. -/
theorem isWeakMetric_upperQuasiMetricPi_zero : IsWeakMetric (upperQuasiMetricPi 0) :=
  ⟨IsT0QuasiMetric.isQuasiPseudometric (d := upperQuasiMetricPi 0),
    fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- `Metric.upperQuasiMetric` is strictly asymmetric (`¬ QuasiUniformity.IsSymmetricPremetric`). -/
theorem not_isSymmetricPremetric_upperQuasiMetric :
    ¬ QuasiUniformity.IsSymmetricPremetric upperQuasiMetric := fun h ↦ by
  have hsymm := h.symm 0 1
  norm_num [upperQuasiMetric_apply] at hsymm

/-- Restricting `Metric.upperQuasiMetric` to the open ray $(0, \infty) \subseteq \mathbb{R}$ yields
a $T_0$-quasi-metric that is *not* bicomplete. -/
theorem not_isBicomplete_restrictQuasiMetric_Ioi :
    ¬ IsBicomplete (restrictQuasiMetric upperQuasiMetric (Ioi (0 : ℝ))) := by
  intro hbi
  have hcomp_img : CompleteSpace (toSymm upperQuasiMetric '' Ioi (0 : ℝ)) :=
    (restrictSymmIsometryEquiv (d := upperQuasiMetric) (Ioi (0 : ℝ))).completeSpace_iff.mp hbi
  let eSub : Ioi (0 : ℝ) ≃ᵢ (toSymm upperQuasiMetric '' Ioi (0 : ℝ)) :=
    { toEquiv := Equiv.Set.image (toSymm upperQuasiMetric) (Ioi (0 : ℝ))
        (toSymm upperQuasiMetric).injective
      isometry_toFun := Isometry.of_dist_eq fun a b ↦
        symmetrizeDist_upperQuasiMetric_eq_dist a.val b.val }
  have hclosed : IsClosed (Ioi (0 : ℝ)) :=
    (completeSpace_coe_iff_isComplete.mp (eSub.completeSpace_iff.mpr hcomp_img)).isClosed
  have h0mem : (0 : ℝ) ∈ Ioi (0 : ℝ) := by
    rw [← hclosed.closure_eq, closure_Ioi]
    exact show (0 : ℝ) ≤ 0 from le_rfl
  exact lt_irrefl (0 : ℝ) h0mem

end CanonicalQuasiMetrics

end PaperLib.Metric
