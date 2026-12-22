/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.MetricSpace.CStarMetric

/-!
# $C^*$-Algebra Valued Metric Spaces and Operator-Valued Circles

This module provides compatibility aliases and delegation API for $C^*$-algebra valued metric
spaces (`CStarMetric.CStarValuedMetricSpace`, aliased to the canonical
`CStarAlgebra.CStarMetricSpace`), the induced real-valued metric
`CStarMetric.CStarValuedMetricSpace.inducedMetricSpace`, operator-valued circles
`CStarMetric.CStarValuedMetricSpace.circle`, fixed circles `CStarMetric.IsFixedCircle`, and
discrete positive-element $C^*$-metrics `CStarMetric.discreteMetric`. All results are proved under
standard Lean axioms.

## Main definitions

- `CStarMetric.CStarValuedMetricSpace`: canonical alias for `CStarAlgebra.CStarMetricSpace`.
- `CStarMetric.CStarValuedMetricSpace.inducedMetricSpace`: induced real-valued metric
  $D(x, y) = \|d(x, y)\|$ on $X$.
- `CStarMetric.CStarValuedMetricSpace.circle`: operator-valued circles $C_{x_0, r}^{C^*}$ in
  $(X, \mathcal{A}, d)$.
- `CStarMetric.IsFixedCircle`: fixed-circle predicate $C_{x_0, r}^{C^*} \subseteq \mathrm{Fix}(T)$
  for self-mappings $T : X \to X$.
- `CStarMetric.discreteMetric`: discrete $C^*$-algebra valued metric taking the value
  $c \in \mathcal{A}_+ \setminus \{0\}$ on distinct points.

## Main results

- `CStarMetric.CStarValuedMetricSpace.dist_self`,
  `CStarMetric.CStarValuedMetricSpace.dist_eq_zero`,
  `CStarMetric.CStarValuedMetricSpace.isSelfAdjoint_dist`,
  `CStarMetric.CStarValuedMetricSpace.norm_dist_sub_dist_le`: elementary order, self-adjointness,
  and reverse-triangle operator-norm identities.
- `CStarMetric.CStarValuedMetricSpace.induced_dist_eq`,
  `CStarMetric.CStarValuedMetricSpace.mem_circle_iff`,
  `CStarMetric.CStarValuedMetricSpace.circle_zero`,
  `CStarMetric.CStarValuedMetricSpace.isClosed_circle`: induced distance formula and closedness
  of operator-valued circles in the induced metric topology.
- `CStarMetric.isFixedCircle_iff`, `CStarMetric.isFixedCircle_id`,
  `CStarMetric.isFixedCircle_zero`: fixed-circle characterizations and zero-radius reduction.
- `CStarMetric.discreteMetric_dist`: distance formula for the discrete $C^*$-metric.

## References

- Z. Ma, L. Jiang, and H. Sun, *$C^*$-algebra-valued metric spaces and related fixed point
  theorems*, Fixed Point Theory Appl. **2014**, 206, `doi:10.1186/1687-1812-2014-206`.
- Z. Kadelburg and S. Radenović, *Fixed point results in $C^*$-algebra-valued metric spaces are
  direct consequences of their standard metric counterparts*, Fixed Point Theory Appl. **2016**,
  53, `doi:10.1186/s13663-016-0544-1`.
- P. Banerjee and P. Paul (2018), discrete $C^*$-algebra valued metric spaces and fixed circles.
* Nilay Değirmen, *Some Fixed-Circle Results in C-Algebra Valued Metric Spaces*,
  arXiv:2104.03070 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace CStarMetric

/-- Canonical alias for `CStarAlgebra.CStarMetricSpace`, representing a $C^*$-algebra valued
metric space $(X, \mathcal{A}, d)$ over a unital $C^*$-algebra $\mathcal{A}$ equipped with its
positive-cone partial order. -/
abbrev CStarValuedMetricSpace (X : Type u) (A : Type v)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Type (max u v) :=
  CStarAlgebra.CStarMetricSpace X A

namespace CStarValuedMetricSpace

section Basic

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (d : CStarValuedMetricSpace X A)

/-- Construct a `CStarValuedMetricSpace` from separate `dist_self` and `eq_of_dist_eq_zero`
axioms. -/
@[expose]
def mk (dist : X → X → A) (dist_nonneg : ∀ x y : X, 0 ≤ dist x y)
    (dist_self : ∀ x : X, dist x x = 0)
    (eq_of_dist_eq_zero : ∀ {x y : X}, dist x y = 0 → x = y)
    (dist_symm : ∀ x y : X, dist x y = dist y x)
    (dist_triangle : ∀ x y z : X, dist x y ≤ dist x z + dist z y) :
    CStarValuedMetricSpace X A where
  dist := dist
  dist_nonneg := dist_nonneg
  dist_eq_zero := ⟨eq_of_dist_eq_zero, fun h ↦ h ▸ dist_self _⟩
  dist_symm := dist_symm
  dist_triangle := fun x y z ↦ dist_triangle x z y

/-- Extensionality for `CStarValuedMetricSpace`. -/
theorem ext {d₁ d₂ : CStarValuedMetricSpace X A} (h : d₁.dist = d₂.dist) : d₁ = d₂ :=
  CStarAlgebra.CStarMetricSpace.ext h

/-- Extensionality equivalence for `CStarValuedMetricSpace`. -/
theorem ext_iff {d₁ d₂ : CStarValuedMetricSpace X A} : d₁ = d₂ ↔ d₁.dist = d₂.dist :=
  CStarAlgebra.CStarMetricSpace.ext_iff

/-- The $C^*$-algebra valued distance function $d : X \times X \to \mathcal{A}$. -/
abbrev dist : X → X → A :=
  CStarAlgebra.CStarMetricSpace.dist d

/-- Nonnegativity: $0 \preceq d(x, y)$ in $\mathcal{A}_+$ for all $x, y \in X$. -/
theorem dist_nonneg (x y : X) : 0 ≤ d.dist x y :=
  CStarAlgebra.CStarMetricSpace.dist_nonneg d x y

/-- Self-distance vanishes: $d(x, x) = 0$ for all $x \in X$. -/
theorem dist_self (x : X) : d.dist x x = 0 :=
  CStarAlgebra.CStarMetricSpace.dist_self d x

/-- Definiteness: $d(x, y) = 0$ implies $x = y$. -/
theorem eq_of_dist_eq_zero {x y : X} (h : d.dist x y = 0) : x = y :=
  (CStarAlgebra.CStarMetricSpace.dist_eq_zero_iff d).mp h

/-- Symmetry: $d(x, y) = d(y, x)$ for all $x, y \in X$. -/
theorem dist_symm (x y : X) : d.dist x y = d.dist y x :=
  CStarAlgebra.CStarMetricSpace.dist_symm d x y

/-- Triangle inequality in the positive cone order: $d(x, y) \preceq d(x, z) + d(z, y)$. -/
theorem dist_triangle (x y z : X) : d.dist x y ≤ d.dist x z + d.dist z y :=
  CStarAlgebra.CStarMetricSpace.dist_triangle d x z y

/-- Distance vanishes if and only if the two points coincide: $d(x, y) = 0 \iff x = y$. -/
@[grind =]
theorem dist_eq_zero {x y : X} : d.dist x y = 0 ↔ x = y :=
  CStarAlgebra.CStarMetricSpace.dist_eq_zero_iff d

/-- Every $C^*$-algebra valued distance $d(x, y)$ is self-adjoint in $\mathcal{A}$. -/
theorem isSelfAdjoint_dist (x y : X) : IsSelfAdjoint (d.dist x y) :=
  CStarAlgebra.CStarMetricSpace.isSelfAdjoint_dist d x y

/-- Reverse-triangle operator-norm bound: $\|d(x, y_1) - d(x, y_2)\| \le \|d(y_1, y_2)\|$. -/
theorem norm_dist_sub_dist_le (x y₁ y₂ : X) :
    ‖d.dist x y₁ - d.dist x y₂‖ ≤ ‖d.dist y₁ y₂‖ :=
  CStarAlgebra.CStarMetricSpace.norm_dist_sub_dist_le d x y₁ y₂

/-- The Kadelburg–Radenović induced real-valued metric $D(x, y) = \|d(x, y)\|$ on $X$. -/
noncomputable abbrev inducedMetricSpace : MetricSpace X :=
  CStarAlgebra.CStarMetricSpace.toMetricSpace d

/-- Formula for the induced real distance: $D(x, y) = \|d(x, y)\|$. -/
theorem induced_dist_eq (x y : X) :
    @Dist.dist X d.inducedMetricSpace.toDist x y = ‖d.dist x y‖ :=
  CStarAlgebra.CStarMetricSpace.toMetricSpace_dist d x y

/-- The $C^*$-algebra valued circle $C_{x_0, r}^{C^*} = \{x \in X \mid d(x, x_0) = r\}$ centered
at $x_0 \in X$ of radius $r \in \mathcal{A}$. -/
abbrev circle (x₀ : X) (r : A) : Set X :=
  CStarAlgebra.CStarMetricSpace.circle d x₀ r

/-- Definition unfolding of `CStarValuedMetricSpace.circle`. -/
theorem circle_def (x₀ : X) (r : A) :
    d.circle x₀ r = {x : X | d.dist x x₀ = r} :=
  CStarAlgebra.CStarMetricSpace.circle_def d x₀ r

/-- Membership characterization for an operator-valued circle. -/
@[grind =]
theorem mem_circle_iff {x₀ x : X} {r : A} :
    x ∈ d.circle x₀ r ↔ d.dist x x₀ = r :=
  CStarAlgebra.CStarMetricSpace.mem_circle_iff d

/-- The circle of zero radius around $x_0$ reduces to the singleton $\{x_0\}$. -/
theorem circle_zero (x₀ : X) : d.circle x₀ 0 = {x₀} :=
  CStarAlgebra.CStarMetricSpace.circle_zero d x₀

/-- Every operator-valued circle $C_{x_0, r}^{C^*}$ is closed in the topology induced by
$D(x, y) = \|d(x, y)\|$. -/
theorem isClosed_circle (x₀ : X) (r : A) :
    @IsClosed X d.inducedMetricSpace.toUniformSpace.toTopologicalSpace (d.circle x₀ r) :=
  CStarAlgebra.CStarMetricSpace.isClosed_circle d x₀ r

end Basic

end CStarValuedMetricSpace

section FixedCircle

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A circle $C_{x_0, r}^{C^*}$ is a *fixed circle* of a self-mapping $T : X \to X$ if
$Tx = x$ for every $x \in C_{x_0, r}^{C^*}$. -/
abbrev IsFixedCircle (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A) : Prop :=
  CStarAlgebra.CStarMetricSpace.IsFixedCircle d T x₀ r

/-- Definition unfolding of `IsFixedCircle`. -/
theorem isFixedCircle_def (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A) :
    IsFixedCircle d T x₀ r = (∀ x ∈ d.circle x₀ r, T x = x) :=
  CStarAlgebra.CStarMetricSpace.isFixedCircle_def d T x₀ r

/-- Characterization of `IsFixedCircle` in terms of pointwise equality on the circle. -/
@[grind =]
theorem isFixedCircle_iff {d : CStarValuedMetricSpace X A} {T : X → X} {x₀ : X} {r : A} :
    IsFixedCircle d T x₀ r ↔ ∀ x ∈ d.circle x₀ r, T x = x :=
  CStarAlgebra.CStarMetricSpace.isFixedCircle_iff d

/-- The identity mapping fixes every circle in $(X, \mathcal{A}, d)$. -/
theorem isFixedCircle_id (d : CStarValuedMetricSpace X A) (x₀ : X) (r : A) :
    IsFixedCircle d id x₀ r :=
  CStarAlgebra.CStarMetricSpace.isFixedCircle_id d x₀ r

/-- Fixing the zero-radius circle $C_{x_0, 0}^{C^*}$ is equivalent to $Tx_0 = x_0$. -/
theorem isFixedCircle_zero (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) :
    IsFixedCircle d T x₀ 0 ↔ T x₀ = x₀ :=
  CStarAlgebra.CStarMetricSpace.isFixedCircle_zero d T x₀

end FixedCircle

section Discrete

variable (X : Type u) {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The discrete $C^*$-algebra valued metric on a type $X$ associated to any nonzero positive
element $c \in \mathcal{A}_+ \setminus \{0\}$, given by $d_c(x, y) = 0$ if $x = y$ and
$d_c(x, y) = c$ if $x \neq y$. -/
abbrev discreteMetric [DecidableEq X] (c : A) (hc₀ : 0 ≤ c) (hc : c ≠ 0) :
    CStarValuedMetricSpace X A :=
  CStarAlgebra.CStarMetricSpace.discreteMetric X c hc₀ hc

/-- Evaluation formula for `discreteMetric`. -/
@[simp]
theorem discreteMetric_dist [DecidableEq X] (c : A) (hc₀ : 0 ≤ c) (hc : c ≠ 0) (x y : X) :
    (discreteMetric X c hc₀ hc).dist x y = if x = y then 0 else c :=
  CStarAlgebra.CStarMetricSpace.discreteMetric_dist X c hc₀ hc x y

end Discrete

end CStarMetric
