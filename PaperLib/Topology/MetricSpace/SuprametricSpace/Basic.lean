module

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Suprametric Spaces, Generalized Distance Hierarchy, and Separating Witnesses

Building on `PaperLib.Topology.BMetricSpace.Basic` and
`PaperLib.Topology.MetricSpace.RegularSemimetric`, this module develops the Berzig–Berinde–Păcurar
suprametric and $b$-suprametric hierarchy of generalized distance spaces $(X, d)$, its embeddings
and boundary equivalences, the weighted AM-GM reduction of interpolative metrics to $b$-metrics,
and canonical complete exponential separating witnesses on $\mathbb{R}$:

1. **Generalized distance hierarchy**: `PaperLib.BMetric.IsSemiMetric` (compatibility alias for
   `Metric.IsSemimetric` from `PaperLib.Topology.MetricSpace.RegularSemimetric`),
   `PaperLib.BMetric.IsStrongBMetric`, `PaperLib.BMetric.IsBSuprametric`,
   `PaperLib.BMetric.IsSuprametric`, `PaperLib.BMetric.IsStrongBSuprametric`,
   `PaperLib.BMetric.IsInterpolativeMetric`, and `PaperLib.BMetric.IsNonnegInterpolativeMetric`.
2. **Embeddings, monotonicity, and boundary equivalences**: parameter monotonicity, boundary
   identifications at $c = 0$, $s = 1$, and $\alpha = 0$, and inclusions of metric spaces into
   every class in the hierarchy.
3. **Interpolative metrics are $b$-metrics**: weighted AM-GM reduction
   `PaperLib.BMetric.IsNonnegInterpolativeMetric.isBMetric` and
   `PaperLib.BMetric.IsInterpolativeMetric.isBMetric` with constant
   $\max(1 + c\alpha, 1 + c(1 - \alpha))$, together with the squared Euclidean witness
   `PaperLib.BMetric.isInterpolativeMetric_sqDist` for upstream `_root_.BMetric.sqDist`.
4. **Canonical suprametric and $b$-suprametric separating witnesses**:
   `PaperLib.BMetric.expSuprametric` ($d(x, y) = e^{|x - y|} - 1$, a complete $1$-suprametric
   failing `_root_.BMetric.IsBMetric s` for every $s \in \mathbb{R}$) and
   `PaperLib.BMetric.sqExpBSuprametric` ($d(x, y) = (e^{|x - y|} - 1)^2$, a complete
   $(4, 2)$-$b$-suprametric failing both `_root_.BMetric.IsBMetric s` for all $s$ and
   `PaperLib.BMetric.IsSuprametric c` for all $c$).

## Main definitions

- `PaperLib.BMetric.IsSemiMetric`, `PaperLib.BMetric.IsStrongBMetric`,
  `PaperLib.BMetric.IsBSuprametric`, `PaperLib.BMetric.IsSuprametric`,
  `PaperLib.BMetric.IsStrongBSuprametric`, `PaperLib.BMetric.IsInterpolativeMetric`,
  `PaperLib.BMetric.IsNonnegInterpolativeMetric`.
- `PaperLib.BMetric.expSuprametric`, `PaperLib.BMetric.sqExpBSuprametric`.

## Main results

- `PaperLib.BMetric.isBMetric_iff_isSemiMetric`, `PaperLib.BMetric.isBSuprametric_zero_iff`,
  `PaperLib.BMetric.isStrongBSuprametric_zero_iff`, `PaperLib.BMetric.isBSuprametric_one_iff`,
  `PaperLib.BMetric.isStrongBSuprametric_one_iff`, `PaperLib.BMetric.isStrongBMetric_one_iff`,
  `PaperLib.BMetric.isSuprametric_zero_iff`,
  `PaperLib.BMetric.isNonnegInterpolativeMetric_zero_iff`.
- `PaperLib.BMetric.IsNonnegInterpolativeMetric.isBMetric`,
  `PaperLib.BMetric.IsInterpolativeMetric.isBMetric`,
  `PaperLib.BMetric.IsInterpolativeMetric.exists_isBMetric`,
  `PaperLib.BMetric.isInterpolativeMetric_sqDist`.
- `PaperLib.BMetric.isSuprametric_one_expSuprametric`,
  `PaperLib.BMetric.not_isBMetric_expSuprametric`, `PaperLib.BMetric.isComplete_expSuprametric`.
- `PaperLib.BMetric.isBSuprametric_four_two_sqExpBSuprametric`,
  `PaperLib.BMetric.not_isBMetric_sqExpBSuprametric`,
  `PaperLib.BMetric.not_isSuprametric_sqExpBSuprametric`,
  `PaperLib.BMetric.isComplete_sqExpBSuprametric`.

## References

- V. Berinde and M. Păcurar, *Iterative Approximation of Fixed Points*, Lecture Notes in
  Mathematics 1912, Springer, Berlin, 2007, ISBN 978-3-540-72233-5.
- M. Berzig, *First Results in Suprametric Spaces with Applications*, Mediterranean Journal of
  Mathematics 19 (2022), DOI: 10.1007/s00009-022-02148-6.
- M. Berzig, *Nonlinear contraction in $b$-suprametric spaces*, The Journal of Analysis 32 (2024),
  DOI: 10.1007/s41478-024-00732-5.
- S. Czerwik, *Nonlinear set-valued contraction mappings in $b$-metric spaces*, Mathematica Bohemica
  123 (1998), 339–347.
- M. M. Deza and E. Deza, *Encyclopedia of Distances*, 3rd ed., Springer, Berlin, 2014,
  DOI: 10.1007/978-3-662-44342-2.
- E. Karapınar, R. P. Agarwal, and H. Aydi, *Interpolative Reich–Rus–Ćirić Type Contractions on
  Partial Metric Spaces*, Mathematics 6 (2018), no. 11, 256, DOI: 10.3390/math6110256.
- W. A. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, Cham, 2014,
  DOI: 10.1007/978-3-319-10927-5.
* Hassan Khandani, *Interpolative Metrics Are Not New: A Study of Generalized Contractions in
  b-Suprametric Spaces*, arXiv:2506.11205 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology
open _root_.BMetric

namespace PaperLib.BMetric

/-! ### Generalized Distance Hierarchy -/

section Hierarchy

variable {X : Type*}

/-- Compatibility alias for `Metric.IsSemimetric`: a function $d : X \times X \to \mathbb{R}$ is
a *semimetric* (in the generalized metric-space sense of Wilson–Fréchet) if it is nonnegative,
vanishes if and only if its arguments coincide, and is symmetric. -/
abbrev IsSemiMetric (d : X → X → ℝ) : Prop :=
  Metric.IsSemimetric d

/-- Definitional unfolding of `PaperLib.BMetric.IsSemiMetric`. -/
lemma isSemiMetric_def (d : X → X → ℝ) :
    IsSemiMetric d =
      ((∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ ∀ x y, d x y = d y x) :=
  Metric.isSemimetric_def d

/-- Unfolding characterization of `PaperLib.BMetric.IsSemiMetric`. -/
lemma isSemiMetric_iff {d : X → X → ℝ} :
    IsSemiMetric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ ∀ x y, d x y = d y x :=
  Metric.isSemimetric_iff

/-- Every semimetric takes nonnegative values. -/
lemma IsSemiMetric.nonneg {d : X → X → ℝ} (hd : IsSemiMetric d) (x y : X) : 0 ≤ d x y :=
  Metric.IsSemimetric.nonneg hd x y

/-- A semimetric vanishes if and only if its arguments coincide. -/
lemma IsSemiMetric.eq_zero_iff {d : X → X → ℝ} (hd : IsSemiMetric d) {x y : X} :
    d x y = 0 ↔ x = y :=
  Metric.IsSemimetric.eq_zero_iff hd

/-- Self-distance vanishes in any semimetric space. -/
lemma IsSemiMetric.self {d : X → X → ℝ} (hd : IsSemiMetric d) (x : X) : d x x = 0 :=
  Metric.IsSemimetric.self hd x

/-- Distinct points in a semimetric space have strictly positive distance. -/
lemma IsSemiMetric.pos_of_ne {d : X → X → ℝ} (hd : IsSemiMetric d) {x y : X} (hxy : x ≠ y) :
    0 < d x y :=
  Metric.IsSemimetric.pos_of_ne hd hxy

/-- Symmetry of a semimetric. -/
lemma IsSemiMetric.symm {d : X → X → ℝ} (hd : IsSemiMetric d) (x y : X) : d x y = d y x :=
  Metric.IsSemimetric.comm hd x y

/-- Every metric space $(X, \mathrm{dist})$ is a semimetric space. -/
theorem isSemiMetric_dist [MetricSpace X] : IsSemiMetric (dist : X → X → ℝ) :=
  Metric.isSemimetric_dist X

/-- On any nontrivial carrier, the identically zero function is not a semimetric. -/
theorem not_isSemiMetric_const_zero [Nontrivial X] :
    ¬ IsSemiMetric (fun _ _ : X ↦ (0 : ℝ)) := by
  intro hd
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  exact hxy (hd.eq_zero_iff.mp rfl)

/-- A function $d : X \times X \to \mathbb{R}$ is a *strong $b$-metric* (Kirk–Shahzad) with
constant $s$ if $s \ge 1$, $d$ is a semimetric, and $d(x, y) \le d(x, z) + s\, d(z, y)$ for all
$x, y, z \in X$. -/
@[expose]
def IsStrongBMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ s ∧ IsSemiMetric d ∧ ∀ x y z, d x y ≤ d x z + s * d z y

/-- Definitional unfolding of `PaperLib.BMetric.IsStrongBMetric`. -/
lemma isStrongBMetric_def (s : ℝ) (d : X → X → ℝ) :
    IsStrongBMetric s d = (1 ≤ s ∧ IsSemiMetric d ∧ ∀ x y z, d x y ≤ d x z + s * d z y) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsStrongBMetric`. -/
@[grind =]
lemma isStrongBMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsStrongBMetric s d ↔ 1 ≤ s ∧ IsSemiMetric d ∧ ∀ x y z, d x y ≤ d x z + s * d z y := Iff.rfl

/-- The constant $s$ of a strong $b$-metric satisfies $1 \le s$. -/
lemma IsStrongBMetric.one_le {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) : 1 ≤ s := hd.1

/-- The constant $s$ of a strong $b$-metric is strictly positive. -/
lemma IsStrongBMetric.pos {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) : 0 < s :=
  zero_lt_one.trans_le hd.one_le

/-- The constant $s$ of a strong $b$-metric is nonnegative. -/
lemma IsStrongBMetric.s_nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) : 0 ≤ s :=
  hd.pos.le

/-- Underlying semimetric structure of a strong $b$-metric. -/
lemma IsStrongBMetric.isSemiMetric {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) :
    IsSemiMetric d := hd.2.1

/-- Every strong $b$-metric takes nonnegative values. -/
lemma IsStrongBMetric.nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) (x y : X) :
    0 ≤ d x y := hd.isSemiMetric.nonneg x y

/-- A strong $b$-metric vanishes if and only if its arguments coincide. -/
lemma IsStrongBMetric.eq_zero_iff {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) {x y : X} :
    d x y = 0 ↔ x = y := hd.isSemiMetric.eq_zero_iff

/-- Self-distance vanishes in any strong $b$-metric space. -/
lemma IsStrongBMetric.self {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) (x : X) :
    d x x = 0 := hd.isSemiMetric.self x

/-- Distinct points in a strong $b$-metric space have strictly positive distance. -/
lemma IsStrongBMetric.pos_of_ne {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y := hd.isSemiMetric.pos_of_ne hxy

/-- Symmetry of a strong $b$-metric. -/
lemma IsStrongBMetric.symm {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) (x y : X) :
    d x y = d y x := hd.isSemiMetric.symm x y

/-- Right-weighted strong $b$-triangle inequality $d(x, y) \le d(x, z) + s\, d(z, y)$. -/
lemma IsStrongBMetric.triangle {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) (x y z : X) :
    d x y ≤ d x z + s * d z y := hd.2.2 x y z

/-- Left-weighted strong $b$-triangle inequality $d(x, y) \le s\, d(x, z) + d(z, y)$, obtained
from `PaperLib.BMetric.IsStrongBMetric.triangle` by symmetry. -/
lemma IsStrongBMetric.triangle_left {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d)
    (x y z : X) : d x y ≤ s * d x z + d z y := by
  calc
    d x y = d y x := hd.symm x y
    _ ≤ d y z + s * d z x := hd.triangle y x z
    _ = s * d x z + d z y := by rw [hd.symm y z, hd.symm z x, add_comm]

/-- A function $d : X \times X \to \mathbb{R}$ is a *$b$-suprametric* with parameters $(s, c)$ if
$s \ge 1$, $c \ge 0$, $d$ is a semimetric, and
$d(x, y) \le s\,(d(x, z) + d(z, y)) + c\, d(x, z)\, d(z, y)$ for all $x, y, z \in X$. -/
@[expose]
def IsBSuprametric (s c : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ s ∧ 0 ≤ c ∧ IsSemiMetric d ∧ ∀ x y z, d x y ≤ s * (d x z + d z y) + c * d x z * d z y

/-- Definitional unfolding of `PaperLib.BMetric.IsBSuprametric`. -/
lemma isBSuprametric_def (s c : ℝ) (d : X → X → ℝ) :
    IsBSuprametric s c d =
      (1 ≤ s ∧ 0 ≤ c ∧ IsSemiMetric d ∧
        ∀ x y z, d x y ≤ s * (d x z + d z y) + c * d x z * d z y) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsBSuprametric`. -/
@[grind =]
lemma isBSuprametric_iff {s c : ℝ} {d : X → X → ℝ} :
    IsBSuprametric s c d ↔
      1 ≤ s ∧ 0 ≤ c ∧ IsSemiMetric d ∧
        ∀ x y z, d x y ≤ s * (d x z + d z y) + c * d x z * d z y := Iff.rfl

/-- The linear constant $s$ of a $b$-suprametric satisfies $1 \le s$. -/
lemma IsBSuprametric.one_le {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) : 1 ≤ s :=
  hd.1

/-- The linear constant $s$ of a $b$-suprametric is strictly positive. -/
lemma IsBSuprametric.s_pos {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) : 0 < s :=
  zero_lt_one.trans_le hd.one_le

/-- The linear constant $s$ of a $b$-suprametric is nonnegative. -/
lemma IsBSuprametric.s_nonneg {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) : 0 ≤ s :=
  hd.s_pos.le

/-- The bilinear suprametric parameter $c$ of a $b$-suprametric is nonnegative. -/
lemma IsBSuprametric.c_nonneg {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) : 0 ≤ c :=
  hd.2.1

/-- Underlying semimetric structure of a $b$-suprametric. -/
lemma IsBSuprametric.isSemiMetric {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) :
    IsSemiMetric d := hd.2.2.1

/-- Every $b$-suprametric takes nonnegative values. -/
lemma IsBSuprametric.nonneg {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) (x y : X) :
    0 ≤ d x y := hd.isSemiMetric.nonneg x y

/-- A $b$-suprametric vanishes if and only if its arguments coincide. -/
lemma IsBSuprametric.eq_zero_iff {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d)
    {x y : X} : d x y = 0 ↔ x = y := hd.isSemiMetric.eq_zero_iff

/-- Self-distance vanishes in any $b$-suprametric space. -/
lemma IsBSuprametric.self {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) (x : X) :
    d x x = 0 := hd.isSemiMetric.self x

/-- Distinct points in a $b$-suprametric space have strictly positive distance. -/
lemma IsBSuprametric.pos_of_ne {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y := hd.isSemiMetric.pos_of_ne hxy

/-- Symmetry of a $b$-suprametric. -/
lemma IsBSuprametric.symm {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) (x y : X) :
    d x y = d y x := hd.isSemiMetric.symm x y

/-- Relaxed $b$-suprametric triangle inequality. -/
lemma IsBSuprametric.triangle {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d) (x y z : X) :
    d x y ≤ s * (d x z + d z y) + c * d x z * d z y := hd.2.2.2 x y z

/-- A function $d : X \times X \to \mathbb{R}$ is a *suprametric* (Berzig) with constant
$c$ if $c \ge 0$, $d$ is a semimetric, and
$d(x, y) \le d(x, z) + d(z, y) + c\, d(x, z)\, d(z, y)$ for all $x, y, z \in X$. -/
@[expose]
def IsSuprametric (c : ℝ) (d : X → X → ℝ) : Prop :=
  0 ≤ c ∧ IsSemiMetric d ∧ ∀ x y z, d x y ≤ d x z + d z y + c * d x z * d z y

/-- Definitional unfolding of `PaperLib.BMetric.IsSuprametric`. -/
lemma isSuprametric_def (c : ℝ) (d : X → X → ℝ) :
    IsSuprametric c d =
      (0 ≤ c ∧ IsSemiMetric d ∧ ∀ x y z, d x y ≤ d x z + d z y + c * d x z * d z y) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsSuprametric`. -/
@[grind =]
lemma isSuprametric_iff {c : ℝ} {d : X → X → ℝ} :
    IsSuprametric c d ↔
      0 ≤ c ∧ IsSemiMetric d ∧ ∀ x y z, d x y ≤ d x z + d z y + c * d x z * d z y := Iff.rfl

/-- The constant $c$ of a suprametric is nonnegative. -/
lemma IsSuprametric.c_nonneg {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) : 0 ≤ c := hd.1

/-- Underlying semimetric structure of a suprametric. -/
lemma IsSuprametric.isSemiMetric {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) :
    IsSemiMetric d := hd.2.1

/-- Every suprametric takes nonnegative values. -/
lemma IsSuprametric.nonneg {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) (x y : X) :
    0 ≤ d x y := hd.isSemiMetric.nonneg x y

/-- A suprametric vanishes if and only if its arguments coincide. -/
lemma IsSuprametric.eq_zero_iff {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) {x y : X} :
    d x y = 0 ↔ x = y := hd.isSemiMetric.eq_zero_iff

/-- Self-distance vanishes in any suprametric space. -/
lemma IsSuprametric.self {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) (x : X) :
    d x x = 0 := hd.isSemiMetric.self x

/-- Distinct points in a suprametric space have strictly positive distance. -/
lemma IsSuprametric.pos_of_ne {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y := hd.isSemiMetric.pos_of_ne hxy

/-- Symmetry of a suprametric. -/
lemma IsSuprametric.symm {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) (x y : X) :
    d x y = d y x := hd.isSemiMetric.symm x y

/-- Suprametric triangle inequality $d(x, y) \le d(x, z) + d(z, y) + c\, d(x, z)\, d(z, y)$. -/
lemma IsSuprametric.triangle {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) (x y z : X) :
    d x y ≤ d x z + d z y + c * d x z * d z y := hd.2.2 x y z

/-- A function $d : X \times X \to \mathbb{R}$ is a *strong $b$-suprametric* with parameters
$(s, c)$ if $s \ge 1$, $c \ge 0$, $d$ is a semimetric, and
$d(x, y) \le s\, d(x, z) + d(z, y) + c\, d(x, z)\, d(z, y)$ for all $x, y, z \in X$. -/
@[expose]
def IsStrongBSuprametric (s c : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ s ∧ 0 ≤ c ∧ IsSemiMetric d ∧ ∀ x y z, d x y ≤ s * d x z + d z y + c * d x z * d z y

/-- Definitional unfolding of `PaperLib.BMetric.IsStrongBSuprametric`. -/
lemma isStrongBSuprametric_def (s c : ℝ) (d : X → X → ℝ) :
    IsStrongBSuprametric s c d =
      (1 ≤ s ∧ 0 ≤ c ∧ IsSemiMetric d ∧
        ∀ x y z, d x y ≤ s * d x z + d z y + c * d x z * d z y) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsStrongBSuprametric`. -/
@[grind =]
lemma isStrongBSuprametric_iff {s c : ℝ} {d : X → X → ℝ} :
    IsStrongBSuprametric s c d ↔
      1 ≤ s ∧ 0 ≤ c ∧ IsSemiMetric d ∧
        ∀ x y z, d x y ≤ s * d x z + d z y + c * d x z * d z y := Iff.rfl

/-- The linear constant $s$ of a strong $b$-suprametric satisfies $1 \le s$. -/
lemma IsStrongBSuprametric.one_le {s c : ℝ} {d : X → X → ℝ} (hd : IsStrongBSuprametric s c d) :
    1 ≤ s := hd.1

/-- The linear constant $s$ of a strong $b$-suprametric is strictly positive. -/
lemma IsStrongBSuprametric.s_pos {s c : ℝ} {d : X → X → ℝ} (hd : IsStrongBSuprametric s c d) :
    0 < s := zero_lt_one.trans_le hd.one_le

/-- The linear constant $s$ of a strong $b$-suprametric is nonnegative. -/
lemma IsStrongBSuprametric.s_nonneg {s c : ℝ} {d : X → X → ℝ} (hd : IsStrongBSuprametric s c d) :
    0 ≤ s := hd.s_pos.le

/-- The bilinear constant $c$ of a strong $b$-suprametric is nonnegative. -/
lemma IsStrongBSuprametric.c_nonneg {s c : ℝ} {d : X → X → ℝ} (hd : IsStrongBSuprametric s c d) :
    0 ≤ c := hd.2.1

/-- Underlying semimetric structure of a strong $b$-suprametric. -/
lemma IsStrongBSuprametric.isSemiMetric {s c : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBSuprametric s c d) : IsSemiMetric d := hd.2.2.1

/-- Every strong $b$-suprametric takes nonnegative values. -/
lemma IsStrongBSuprametric.nonneg {s c : ℝ} {d : X → X → ℝ} (hd : IsStrongBSuprametric s c d)
    (x y : X) : 0 ≤ d x y := hd.isSemiMetric.nonneg x y

/-- A strong $b$-suprametric vanishes if and only if its arguments coincide. -/
lemma IsStrongBSuprametric.eq_zero_iff {s c : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBSuprametric s c d) {x y : X} : d x y = 0 ↔ x = y :=
  hd.isSemiMetric.eq_zero_iff

/-- Self-distance vanishes in any strong $b$-suprametric space. -/
lemma IsStrongBSuprametric.self {s c : ℝ} {d : X → X → ℝ} (hd : IsStrongBSuprametric s c d)
    (x : X) : d x x = 0 := hd.isSemiMetric.self x

/-- Distinct points in a strong $b$-suprametric space have strictly positive distance. -/
lemma IsStrongBSuprametric.pos_of_ne {s c : ℝ} {d : X → X → ℝ} (hd : IsStrongBSuprametric s c d)
    {x y : X} (hxy : x ≠ y) : 0 < d x y := hd.isSemiMetric.pos_of_ne hxy

/-- Symmetry of a strong $b$-suprametric. -/
lemma IsStrongBSuprametric.symm {s c : ℝ} {d : X → X → ℝ} (hd : IsStrongBSuprametric s c d)
    (x y : X) : d x y = d y x := hd.isSemiMetric.symm x y

/-- Left-weighted strong $b$-suprametric triangle inequality
$d(x, y) \le s\, d(x, z) + d(z, y) + c\, d(x, z)\, d(z, y)$. -/
lemma IsStrongBSuprametric.triangle {s c : ℝ} {d : X → X → ℝ} (hd : IsStrongBSuprametric s c d)
    (x y z : X) : d x y ≤ s * d x z + d z y + c * d x z * d z y := hd.2.2.2 x y z

/-- Right-weighted strong $b$-suprametric triangle inequality
$d(x, y) \le d(x, z) + s\, d(z, y) + c\, d(x, z)\, d(z, y)$, obtained from
`PaperLib.BMetric.IsStrongBSuprametric.triangle` by symmetry. -/
lemma IsStrongBSuprametric.triangle_right {s c : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBSuprametric s c d) (x y z : X) :
    d x y ≤ d x z + s * d z y + c * d x z * d z y := by
  calc
    d x y = d y x := hd.symm x y
    _ ≤ s * d y z + d z x + c * d y z * d z x := hd.triangle y x z
    _ = d x z + s * d z y + c * d x z * d z y := by
      rw [hd.symm y z, hd.symm z x]
      ring

/-- A function $d : X \times X \to \mathbb{R}$ is an *interpolative metric* with parameters
$(\alpha, c)$ if $0 < \alpha < 1$, $c \ge 0$, $d$ is a semimetric, and
$d(x, y) \le d(x, z) + d(z, y) + c\, d(x, z)^\alpha d(z, y)^{1 - \alpha}$ for all $x, y, z \in X$.
-/
@[expose]
def IsInterpolativeMetric (α c : ℝ) (d : X → X → ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 ≤ c ∧ IsSemiMetric d ∧
    ∀ x y z, d x y ≤ d x z + d z y + c * (d x z ^ α * d z y ^ (1 - α))

/-- Definitional unfolding of `PaperLib.BMetric.IsInterpolativeMetric`. -/
lemma isInterpolativeMetric_def (α c : ℝ) (d : X → X → ℝ) :
    IsInterpolativeMetric α c d =
      (0 < α ∧ α < 1 ∧ 0 ≤ c ∧ IsSemiMetric d ∧
        ∀ x y z, d x y ≤ d x z + d z y + c * (d x z ^ α * d z y ^ (1 - α))) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsInterpolativeMetric`. -/
@[grind =]
lemma isInterpolativeMetric_iff {α c : ℝ} {d : X → X → ℝ} :
    IsInterpolativeMetric α c d ↔
      0 < α ∧ α < 1 ∧ 0 ≤ c ∧ IsSemiMetric d ∧
        ∀ x y z, d x y ≤ d x z + d z y + c * (d x z ^ α * d z y ^ (1 - α)) := Iff.rfl

/-- The exponent $\alpha$ of an interpolative metric is strictly positive. -/
lemma IsInterpolativeMetric.alpha_pos {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) : 0 < α := hd.1

/-- The exponent $\alpha$ of an interpolative metric satisfies $\alpha < 1$. -/
lemma IsInterpolativeMetric.alpha_lt_one {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) : α < 1 := hd.2.1

/-- The complementary exponent $1 - \alpha$ of an interpolative metric is strictly positive. -/
lemma IsInterpolativeMetric.one_sub_alpha_pos {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) : 0 < 1 - α := sub_pos.mpr hd.alpha_lt_one

/-- The constant $c$ of an interpolative metric is nonnegative. -/
lemma IsInterpolativeMetric.c_nonneg {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) : 0 ≤ c := hd.2.2.1

/-- Underlying semimetric structure of an interpolative metric. -/
lemma IsInterpolativeMetric.isSemiMetric {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) : IsSemiMetric d := hd.2.2.2.1

/-- Every interpolative metric takes nonnegative values. -/
lemma IsInterpolativeMetric.nonneg {α c : ℝ} {d : X → X → ℝ} (hd : IsInterpolativeMetric α c d)
    (x y : X) : 0 ≤ d x y := hd.isSemiMetric.nonneg x y

/-- An interpolative metric vanishes if and only if its arguments coincide. -/
lemma IsInterpolativeMetric.eq_zero_iff {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) {x y : X} : d x y = 0 ↔ x = y :=
  hd.isSemiMetric.eq_zero_iff

/-- Self-distance vanishes in any interpolative metric space. -/
lemma IsInterpolativeMetric.self {α c : ℝ} {d : X → X → ℝ} (hd : IsInterpolativeMetric α c d)
    (x : X) : d x x = 0 := hd.isSemiMetric.self x

/-- Distinct points in an interpolative metric space have strictly positive distance. -/
lemma IsInterpolativeMetric.pos_of_ne {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) {x y : X} (hxy : x ≠ y) : 0 < d x y :=
  hd.isSemiMetric.pos_of_ne hxy

/-- Symmetry of an interpolative metric. -/
lemma IsInterpolativeMetric.symm {α c : ℝ} {d : X → X → ℝ} (hd : IsInterpolativeMetric α c d)
    (x y : X) : d x y = d y x := hd.isSemiMetric.symm x y

/-- Interpolative triangle inequality
$d(x, y) \le d(x, z) + d(z, y) + c\, d(x, z)^\alpha d(z, y)^{1 - \alpha}$. -/
lemma IsInterpolativeMetric.triangle {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) (x y z : X) :
    d x y ≤ d x z + d z y + c * (d x z ^ α * d z y ^ (1 - α)) := hd.2.2.2.2 x y z

/-- A function $d : X \times X \to \mathbb{R}$ is a *nonnegative interpolative metric* with
parameters $(\alpha, c)$ if $0 \le \alpha < 1$, $c \ge 0$, $d$ is a semimetric, and
$d(x, y) \le d(x, z) + d(z, y) + c\, d(x, z)^\alpha d(z, y)^{1 - \alpha}$ for all $x, y, z \in X$.
-/
@[expose]
def IsNonnegInterpolativeMetric (α c : ℝ) (d : X → X → ℝ) : Prop :=
  0 ≤ α ∧ α < 1 ∧ 0 ≤ c ∧ IsSemiMetric d ∧
    ∀ x y z, d x y ≤ d x z + d z y + c * (d x z ^ α * d z y ^ (1 - α))

/-- Definitional unfolding of `PaperLib.BMetric.IsNonnegInterpolativeMetric`. -/
lemma isNonnegInterpolativeMetric_def (α c : ℝ) (d : X → X → ℝ) :
    IsNonnegInterpolativeMetric α c d =
      (0 ≤ α ∧ α < 1 ∧ 0 ≤ c ∧ IsSemiMetric d ∧
        ∀ x y z, d x y ≤ d x z + d z y + c * (d x z ^ α * d z y ^ (1 - α))) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsNonnegInterpolativeMetric`. -/
@[grind =]
lemma isNonnegInterpolativeMetric_iff {α c : ℝ} {d : X → X → ℝ} :
    IsNonnegInterpolativeMetric α c d ↔
      0 ≤ α ∧ α < 1 ∧ 0 ≤ c ∧ IsSemiMetric d ∧
        ∀ x y z, d x y ≤ d x z + d z y + c * (d x z ^ α * d z y ^ (1 - α)) := Iff.rfl

/-- The exponent $\alpha$ of a nonnegative interpolative metric satisfies $0 \le \alpha$. -/
lemma IsNonnegInterpolativeMetric.alpha_nonneg {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) : 0 ≤ α := hd.1

/-- The exponent $\alpha$ of a nonnegative interpolative metric satisfies $\alpha < 1$. -/
lemma IsNonnegInterpolativeMetric.alpha_lt_one {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) : α < 1 := hd.2.1

/-- The complementary exponent $1 - \alpha$ of a nonnegative interpolative metric is strictly
positive. -/
lemma IsNonnegInterpolativeMetric.one_sub_alpha_pos {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) : 0 < 1 - α := sub_pos.mpr hd.alpha_lt_one

/-- The constant $c$ of a nonnegative interpolative metric is nonnegative. -/
lemma IsNonnegInterpolativeMetric.c_nonneg {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) : 0 ≤ c := hd.2.2.1

/-- Underlying semimetric structure of a nonnegative interpolative metric. -/
lemma IsNonnegInterpolativeMetric.isSemiMetric {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) : IsSemiMetric d := hd.2.2.2.1

/-- Every nonnegative interpolative metric takes nonnegative values. -/
lemma IsNonnegInterpolativeMetric.nonneg {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) (x y : X) : 0 ≤ d x y := hd.isSemiMetric.nonneg x y

/-- A nonnegative interpolative metric vanishes if and only if its arguments coincide. -/
lemma IsNonnegInterpolativeMetric.eq_zero_iff {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) {x y : X} : d x y = 0 ↔ x = y :=
  hd.isSemiMetric.eq_zero_iff

/-- Self-distance vanishes in any nonnegative interpolative metric space. -/
lemma IsNonnegInterpolativeMetric.self {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) (x : X) : d x x = 0 := hd.isSemiMetric.self x

/-- Distinct points in a nonnegative interpolative metric space have strictly positive distance. -/
lemma IsNonnegInterpolativeMetric.pos_of_ne {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) {x y : X} (hxy : x ≠ y) : 0 < d x y :=
  hd.isSemiMetric.pos_of_ne hxy

/-- Symmetry of a nonnegative interpolative metric. -/
lemma IsNonnegInterpolativeMetric.symm {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) (x y : X) : d x y = d y x := hd.isSemiMetric.symm x y

/-- Nonnegative interpolative triangle inequality
$d(x, y) \le d(x, z) + d(z, y) + c\, d(x, z)^\alpha d(z, y)^{1 - \alpha}$. -/
lemma IsNonnegInterpolativeMetric.triangle {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) (x y z : X) :
    d x y ≤ d x z + d z y + c * (d x z ^ α * d z y ^ (1 - α)) := hd.2.2.2.2 x y z

end Hierarchy

/-! ### Embeddings, Monotonicity, and Boundary Equivalences -/

section Embeddings

variable {X : Type*}

/-- Every $b$-metric is a semimetric. -/
theorem IsBMetric.isSemiMetric {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) :
    IsSemiMetric d :=
  isSemiMetric_iff.mpr ⟨hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm⟩

/-- Characterization of `_root_.BMetric.IsBMetric` via `PaperLib.BMetric.IsSemiMetric`. -/
theorem isBMetric_iff_isSemiMetric {s : ℝ} {d : X → X → ℝ} :
    IsBMetric s d ↔ 1 ≤ s ∧ IsSemiMetric d ∧ ∀ x y z, d x y ≤ s * (d x z + d z y) := by
  rw [isBMetric_iff, isSemiMetric_iff]
  tauto

/-- Monotonicity of `PaperLib.BMetric.IsStrongBMetric` in the constant $s$. -/
theorem IsStrongBMetric.mono_const {s s' : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBMetric s d) (hss' : s ≤ s') : IsStrongBMetric s' d := by
  refine ⟨hd.one_le.trans hss', hd.isSemiMetric, fun x y z ↦ ?_⟩
  calc
    d x y ≤ d x z + s * d z y := hd.triangle x y z
    _ ≤ d x z + s' * d z y :=
      add_le_add_right (mul_le_mul_of_nonneg_right hss' (hd.nonneg z y)) (d x z)

/-- Monotonicity of `PaperLib.BMetric.IsBSuprametric` in both parameters $(s, c)$. -/
theorem IsBSuprametric.mono {s s' c c' : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) (hss' : s ≤ s') (hcc' : c ≤ c') :
    IsBSuprametric s' c' d := by
  refine ⟨hd.one_le.trans hss', hd.c_nonneg.trans hcc', hd.isSemiMetric, fun x y z ↦ ?_⟩
  have h1 : s * (d x z + d z y) ≤ s' * (d x z + d z y) :=
    mul_le_mul_of_nonneg_right hss' (add_nonneg (hd.nonneg x z) (hd.nonneg z y))
  have h2 : c * d x z * d z y ≤ c' * d x z * d z y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc' (hd.nonneg x z)) (hd.nonneg z y)
  exact (hd.triangle x y z).trans (add_le_add h1 h2)

/-- Monotonicity of `PaperLib.BMetric.IsSuprametric` in the parameter $c$. -/
theorem IsSuprametric.mono {c c' : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric c d) (hcc' : c ≤ c') : IsSuprametric c' d := by
  refine ⟨hd.c_nonneg.trans hcc', hd.isSemiMetric, fun x y z ↦ ?_⟩
  have hmul : c * d x z * d z y ≤ c' * d x z * d z y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc' (hd.nonneg x z)) (hd.nonneg z y)
  linarith [hd.triangle x y z]

/-- Monotonicity of `PaperLib.BMetric.IsStrongBSuprametric` in both parameters $(s, c)$. -/
theorem IsStrongBSuprametric.mono {s s' c c' : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBSuprametric s c d) (hss' : s ≤ s') (hcc' : c ≤ c') :
    IsStrongBSuprametric s' c' d := by
  refine ⟨hd.one_le.trans hss', hd.c_nonneg.trans hcc', hd.isSemiMetric, fun x y z ↦ ?_⟩
  have h1 : s * d x z ≤ s' * d x z := mul_le_mul_of_nonneg_right hss' (hd.nonneg x z)
  have h2 : c * d x z * d z y ≤ c' * d x z * d z y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc' (hd.nonneg x z)) (hd.nonneg z y)
  linarith [hd.triangle x y z]

/-- Monotonicity of `PaperLib.BMetric.IsInterpolativeMetric` in the parameter $c$. -/
theorem IsInterpolativeMetric.mono_const {α c c' : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) (hcc' : c ≤ c') : IsInterpolativeMetric α c' d := by
  refine ⟨hd.alpha_pos, hd.alpha_lt_one, hd.c_nonneg.trans hcc', hd.isSemiMetric, fun x y z ↦ ?_⟩
  have hprod : 0 ≤ d x z ^ α * d z y ^ (1 - α) :=
    mul_nonneg (Real.rpow_nonneg (hd.nonneg x z) α) (Real.rpow_nonneg (hd.nonneg z y) (1 - α))
  have hmul : c * (d x z ^ α * d z y ^ (1 - α)) ≤ c' * (d x z ^ α * d z y ^ (1 - α)) :=
    mul_le_mul_of_nonneg_right hcc' hprod
  linarith [hd.triangle x y z]

/-- Monotonicity of `PaperLib.BMetric.IsNonnegInterpolativeMetric` in the parameter $c$. -/
theorem IsNonnegInterpolativeMetric.mono_const {α c c' : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) (hcc' : c ≤ c') :
    IsNonnegInterpolativeMetric α c' d := by
  refine ⟨hd.alpha_nonneg, hd.alpha_lt_one, hd.c_nonneg.trans hcc', hd.isSemiMetric,
    fun x y z ↦ ?_⟩
  have hprod : 0 ≤ d x z ^ α * d z y ^ (1 - α) :=
    mul_nonneg (Real.rpow_nonneg (hd.nonneg x z) α) (Real.rpow_nonneg (hd.nonneg z y) (1 - α))
  have hmul : c * (d x z ^ α * d z y ^ (1 - α)) ≤ c' * (d x z ^ α * d z y ^ (1 - α)) :=
    mul_le_mul_of_nonneg_right hcc' hprod
  linarith [hd.triangle x y z]

/-- Every strong $b$-metric with constant $s$ is a $b$-metric with constant $s$. -/
theorem IsStrongBMetric.isBMetric {s : ℝ} {d : X → X → ℝ} (hd : IsStrongBMetric s d) :
    IsBMetric s d := by
  refine isBMetric_iff_isSemiMetric.mpr ⟨hd.one_le, hd.isSemiMetric, fun x y z ↦ ?_⟩
  have hxz : d x z ≤ s * d x z := le_mul_of_one_le_left (hd.nonneg x z) hd.one_le
  linarith [hd.triangle x y z]

/-- Every strong $b$-metric with constant $s$ is a strong $b$-suprametric with parameters
$(s, 0)$. -/
theorem IsStrongBMetric.isStrongBSuprametric_zero {s : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBMetric s d) : IsStrongBSuprametric s 0 d := by
  refine ⟨hd.one_le, le_rfl, hd.isSemiMetric, fun x y z ↦ ?_⟩
  simpa using hd.triangle_left x y z

/-- Every $b$-metric with constant $s$ is a $b$-suprametric with parameters $(s, 0)$. -/
theorem IsBMetric.isBSuprametric_zero {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) :
    IsBSuprametric s 0 d := by
  refine ⟨hd.one_le, le_rfl, IsBMetric.isSemiMetric hd, fun x y z ↦ ?_⟩
  simpa using hd.triangle x y z

/-- Boundary equivalence at $c = 0$: $d$ is an $(s, 0)$-$b$-suprametric if and only if $d$ is an
$s$-$b$-metric. -/
theorem isBSuprametric_zero_iff {s : ℝ} {d : X → X → ℝ} :
    IsBSuprametric s 0 d ↔ IsBMetric s d := by
  constructor
  · intro hd
    refine isBMetric_iff_isSemiMetric.mpr ⟨hd.one_le, hd.isSemiMetric, fun x y z ↦ ?_⟩
    simpa using hd.triangle x y z
  · exact IsBMetric.isBSuprametric_zero

/-- Boundary equivalence at $c = 0$: $d$ is an $(s, 0)$-strong $b$-suprametric if and only if $d$
is an $s$-strong $b$-metric. -/
theorem isStrongBSuprametric_zero_iff {s : ℝ} {d : X → X → ℝ} :
    IsStrongBSuprametric s 0 d ↔ IsStrongBMetric s d := by
  constructor
  · intro hd
    refine ⟨hd.one_le, hd.isSemiMetric, fun x y z ↦ ?_⟩
    simpa using hd.triangle_right x y z
  · exact IsStrongBMetric.isStrongBSuprametric_zero

/-- Boundary equivalence at $s = 1$: $d$ is a $(1, c)$-$b$-suprametric if and only if $d$ is a
$c$-suprametric. -/
theorem isBSuprametric_one_iff {c : ℝ} {d : X → X → ℝ} :
    IsBSuprametric 1 c d ↔ IsSuprametric c d := by
  simp [IsBSuprametric, IsSuprametric]

/-- Boundary equivalence at $s = 1$: $d$ is a $(1, c)$-strong $b$-suprametric if and only if $d$
is a $c$-suprametric. -/
theorem isStrongBSuprametric_one_iff {c : ℝ} {d : X → X → ℝ} :
    IsStrongBSuprametric 1 c d ↔ IsSuprametric c d := by
  simp [IsStrongBSuprametric, IsSuprametric]

/-- Every $c$-suprametric is a $(1, c)$-strong $b$-suprametric. -/
theorem IsSuprametric.isStrongBSuprametric_one {c : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric c d) : IsStrongBSuprametric 1 c d :=
  isStrongBSuprametric_one_iff.mpr hd

/-- Every $c$-suprametric is a $(1, c)$-$b$-suprametric. -/
theorem IsSuprametric.isBSuprametric_one {c : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric c d) : IsBSuprametric 1 c d :=
  isBSuprametric_one_iff.mpr hd

/-- Every $(s, c)$-strong $b$-suprametric is an $(s, c)$-$b$-suprametric. -/
theorem IsStrongBSuprametric.isBSuprametric {s c : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBSuprametric s c d) : IsBSuprametric s c d := by
  refine ⟨hd.one_le, hd.c_nonneg, hd.isSemiMetric, fun x y z ↦ ?_⟩
  have hzy : d z y ≤ s * d z y := le_mul_of_one_le_left (hd.nonneg z y) hd.one_le
  linarith [hd.triangle x y z]

/-- Boundary equivalence at $s = 1$: $d$ is a $1$-strong $b$-metric if and only if $d$ is a
$1$-$b$-metric (ordinary metric). -/
theorem isStrongBMetric_one_iff {d : X → X → ℝ} :
    IsStrongBMetric 1 d ↔ IsBMetric 1 d := by
  rw [← isStrongBSuprametric_zero_iff, isStrongBSuprametric_one_iff,
    ← isBSuprametric_one_iff, isBSuprametric_zero_iff]

/-- Boundary equivalence at $c = 0$: $d$ is a $0$-suprametric if and only if $d$ is a
$1$-$b$-metric (ordinary metric). -/
theorem isSuprametric_zero_iff {d : X → X → ℝ} :
    IsSuprametric 0 d ↔ IsBMetric 1 d := by
  rw [← isBSuprametric_one_iff, isBSuprametric_zero_iff]

/-- Every metric space $(X, \mathrm{dist})$ is a $0$-suprametric space. -/
theorem isSuprametric_dist [MetricSpace X] : IsSuprametric 0 (dist : X → X → ℝ) :=
  isSuprametric_zero_iff.mpr isBMetric_dist

/-- Every metric space $(X, \mathrm{dist})$ is a $1$-strong $b$-metric space. -/
theorem isStrongBMetric_dist [MetricSpace X] : IsStrongBMetric 1 (dist : X → X → ℝ) :=
  isStrongBMetric_one_iff.mpr isBMetric_dist

/-- Every metric space $(X, \mathrm{dist})$ is a $(1, 0)$-strong $b$-suprametric space. -/
theorem isStrongBSuprametric_dist [MetricSpace X] :
    IsStrongBSuprametric 1 0 (dist : X → X → ℝ) :=
  isStrongBMetric_dist.isStrongBSuprametric_zero

/-- Every metric space $(X, \mathrm{dist})$ is a $(1, 0)$-$b$-suprametric space. -/
theorem isBSuprametric_dist [MetricSpace X] : IsBSuprametric 1 0 (dist : X → X → ℝ) :=
  IsBMetric.isBSuprametric_zero isBMetric_dist

/-- Every $(\alpha, c)$-interpolative metric ($0 < \alpha < 1$) is a nonnegative interpolative
metric ($0 \le \alpha < 1$). -/
theorem IsInterpolativeMetric.isNonnegInterpolativeMetric {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) : IsNonnegInterpolativeMetric α c d :=
  ⟨hd.alpha_pos.le, hd.alpha_lt_one, hd.c_nonneg, hd.isSemiMetric, hd.triangle⟩

/-- Boundary equivalence at $\alpha = 0$: for $c \in \mathbb{R}$, $d$ is a $(0, c)$-nonnegative
interpolative metric if and only if $d$ is a $(1 + c)$-strong $b$-metric (which forces
$c \ge 0$). -/
theorem isNonnegInterpolativeMetric_zero_iff {c : ℝ} {d : X → X → ℝ} :
    IsNonnegInterpolativeMetric 0 c d ↔ IsStrongBMetric (1 + c) d := by
  constructor
  · intro hd
    refine ⟨by linarith [hd.c_nonneg], hd.isSemiMetric, fun x y z ↦ ?_⟩
    have htri := hd.triangle x y z
    rw [Real.rpow_zero, sub_zero, Real.rpow_one] at htri
    linarith
  · intro hd
    have hc : 0 ≤ c := by linarith [hd.one_le]
    refine ⟨le_rfl, zero_lt_one, hc, hd.isSemiMetric, fun x y z ↦ ?_⟩
    rw [Real.rpow_zero, sub_zero, Real.rpow_one]
    linarith [hd.triangle x y z]

end Embeddings

/-! ### Interpolative Metrics Are $b$-Metrics -/

section InterpolativeToBMetric

variable {X : Type*}

/-- Every nonnegative interpolative metric with parameters $(\alpha, c)$ ($0 \le \alpha < 1$,
$c \ge 0$) is a $b$-metric with constant $\max(1 + c\alpha, 1 + c(1 - \alpha))$. -/
theorem IsNonnegInterpolativeMetric.isBMetric {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) :
    IsBMetric (max (1 + c * α) (1 + c * (1 - α))) d := by
  set s := max (1 + c * α) (1 + c * (1 - α))
  have hs1 : 1 ≤ s :=
    (le_add_of_nonneg_right (mul_nonneg hd.c_nonneg hd.alpha_nonneg)).trans (le_max_left _ _)
  refine isBMetric_iff_isSemiMetric.mpr ⟨hs1, hd.isSemiMetric, fun x y z ↦ ?_⟩
  have hamgm : d x z ^ α * d z y ^ (1 - α) ≤ α * d x z + (1 - α) * d z y :=
    Real.geom_mean_le_arith_mean2_weighted hd.alpha_nonneg hd.one_sub_alpha_pos.le
      (hd.nonneg x z) (hd.nonneg z y) (add_sub_cancel α 1)
  have hmul : c * (d x z ^ α * d z y ^ (1 - α)) ≤ c * (α * d x z + (1 - α) * d z y) :=
    mul_le_mul_of_nonneg_left hamgm hd.c_nonneg
  have hleft : (1 + c * α) * d x z ≤ s * d x z :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hd.nonneg x z)
  have hright : (1 + c * (1 - α)) * d z y ≤ s * d z y :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (hd.nonneg z y)
  linarith [hd.triangle x y z]

/-- Every interpolative metric with parameters $(\alpha, c)$ ($0 < \alpha < 1$, $c \ge 0$) is a
$b$-metric with constant $\max(1 + c\alpha, 1 + c(1 - \alpha))$. -/
theorem IsInterpolativeMetric.isBMetric {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) :
    IsBMetric (max (1 + c * α) (1 + c * (1 - α))) d :=
  hd.isNonnegInterpolativeMetric.isBMetric

/-- Every interpolative metric space admits a $b$-metric structure with some constant $s \ge 1$. -/
theorem IsInterpolativeMetric.exists_isBMetric {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) :
    ∃ s ≥ 1, IsBMetric s d :=
  ⟨_, hd.isBMetric.one_le, hd.isBMetric⟩

end InterpolativeToBMetric

/-- On $\mathbb{R}$, the squared Euclidean distance $d(x, y) = (x - y)^2$ is a
$(1/2, 2)$-interpolative metric. -/
theorem isInterpolativeMetric_sqDist : IsInterpolativeMetric (1 / 2) 2 sqDist := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    IsBMetric.isSemiMetric isBMetric_two_sqDist, fun x y z ↦ ?_⟩
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [sqDist_apply, hhalf, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  have habs : (x - z) * (z - y) ≤ |x - z| * |z - y| := by
    rw [← abs_mul]
    exact le_abs_self _
  linarith [le_of_eq (by ring : (x - y) ^ 2 = (x - z) ^ 2 + (z - y) ^ 2 + 2 * ((x - z) * (z - y)))]

/-! ### Canonical Suprametric and $b$-Suprametric Separating Witnesses -/

section Witnesses

/-- The canonical exponential suprametric $d(x, y) = e^{|x - y|} - 1$ on $\mathbb{R}$, which is a
complete $1$-suprametric that fails to be an $s$-$b$-metric for every $s \in \mathbb{R}$. -/
@[expose]
noncomputable def expSuprametric (x y : ℝ) : ℝ := Real.exp |x - y| - 1

/-- Definitional unfolding of `PaperLib.BMetric.expSuprametric`. -/
lemma expSuprametric_def (x y : ℝ) : expSuprametric x y = Real.exp |x - y| - 1 := rfl

/-- Pointwise evaluation formula for `PaperLib.BMetric.expSuprametric`. -/
@[grind =]
lemma expSuprametric_apply (x y : ℝ) : expSuprametric x y = Real.exp |x - y| - 1 := rfl

/-- Self-distance vanishes for `PaperLib.BMetric.expSuprametric`. -/
@[simp]
lemma expSuprametric_self (x : ℝ) : expSuprametric x x = 0 := by
  simp [expSuprametric_apply]

/-- `PaperLib.BMetric.expSuprametric` takes nonnegative values. -/
lemma expSuprametric_nonneg (x y : ℝ) : 0 ≤ expSuprametric x y := by
  rw [expSuprametric_apply, sub_nonneg]
  exact Real.one_le_exp (abs_nonneg (x - y))

/-- Symmetry of `PaperLib.BMetric.expSuprametric`. -/
lemma expSuprametric_symm (x y : ℝ) : expSuprametric x y = expSuprametric y x := by
  simp only [expSuprametric_apply, abs_sub_comm]

/-- `PaperLib.BMetric.expSuprametric` is a suprametric on $\mathbb{R}$ with constant $c = 1$. -/
theorem isSuprametric_one_expSuprametric : IsSuprametric 1 expSuprametric := by
  refine ⟨zero_le_one,
    isSemiMetric_iff.mpr ⟨expSuprametric_nonneg, fun x y ↦ ?_, expSuprametric_symm⟩,
    fun x y z ↦ ?_⟩
  · rw [expSuprametric_apply, sub_eq_zero, Real.exp_eq_one_iff, abs_eq_zero, sub_eq_zero]
  · simp only [expSuprametric_apply]
    have htri : |x - y| ≤ |x - z| + |z - y| := abs_sub_le x z y
    have hexp : Real.exp |x - y| ≤ Real.exp |x - z| * Real.exp |z - y| := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr htri
    linarith

private lemma expSuprametric_zero_two_mul {t : ℝ} (ht : 0 ≤ t) :
    expSuprametric 0 (2 * t) = expSuprametric 0 t * (expSuprametric 0 t + 2) := by
  have h2t : 0 ≤ 2 * t := by positivity
  simp only [expSuprametric_apply, zero_sub, abs_neg, abs_of_nonneg ht, abs_of_nonneg h2t]
  rw [two_mul, Real.exp_add]
  ring

private lemma expSuprametric_self_two_mul (t : ℝ) :
    expSuprametric t (2 * t) = expSuprametric 0 t := by
  have hsub : t - 2 * t = -t := by ring
  simp only [expSuprametric_apply, hsub, zero_sub, abs_neg]

/-- Separating witness: `PaperLib.BMetric.expSuprametric` is not an $s$-$b$-metric for any constant
$s \in \mathbb{R}$, witnessing that the class of suprametric spaces is not contained in the class
of $b$-metric spaces. -/
theorem not_isBMetric_expSuprametric (s : ℝ) : ¬ IsBMetric s expSuprametric := by
  intro hd
  have hs : 1 ≤ s := hd.one_le
  set t : ℝ := 2 * s
  have ht : 0 ≤ t := by positivity
  have htri := hd.triangle 0 (2 * t) t
  rw [expSuprametric_zero_two_mul ht, expSuprametric_self_two_mul t] at htri
  have ha_ge : t ≤ expSuprametric 0 t := by
    simp only [expSuprametric_apply, zero_sub, abs_neg, abs_of_nonneg ht]
    linarith [Real.add_one_le_exp t]
  nlinarith

/-- Completeness of $(\mathbb{R}, \mathrm{expSuprametric})$. -/
theorem isComplete_expSuprametric : IsComplete expSuprametric := by
  rw [isComplete_iff]
  intro x hx
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (isCauchySeq_iff.mp hx) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt : Real.exp |x m - x n| - 1 < ε := by
      simpa only [expSuprametric_apply] using hN m hm n hn
    have hle : |x m - x n| + 1 ≤ Real.exp |x m - x n| := Real.add_one_le_exp _
    rw [Real.dist_eq]
    linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨l, ?_⟩
  rw [convergesTo_iff]
  have hdist : Tendsto (fun n ↦ |x n - l|) atTop (nhds 0) := by
    simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hl
  have hcont : Tendsto (fun r : ℝ ↦ Real.exp r - 1) (nhds 0) (nhds 0) := by
    simpa using (Real.continuous_exp.tendsto 0).sub_const 1
  simpa only [expSuprametric_apply, Function.comp_def] using hcont.comp hdist

/-- The squared exponential $b$-suprametric $d(x, y) = (e^{|x - y|} - 1)^2$ on $\mathbb{R}$, which
is a complete $(4, 2)$-$b$-suprametric that fails to be an $s$-$b$-metric for every
$s \in \mathbb{R}$ and fails to be a $c$-suprametric for every $c \in \mathbb{R}$. -/
@[expose]
noncomputable def sqExpBSuprametric (x y : ℝ) : ℝ := (Real.exp |x - y| - 1) ^ 2

/-- Definitional unfolding of `PaperLib.BMetric.sqExpBSuprametric`. -/
lemma sqExpBSuprametric_def (x y : ℝ) : sqExpBSuprametric x y = (Real.exp |x - y| - 1) ^ 2 := rfl

/-- Pointwise evaluation formula for `PaperLib.BMetric.sqExpBSuprametric`. -/
@[grind =]
lemma sqExpBSuprametric_apply (x y : ℝ) : sqExpBSuprametric x y = (Real.exp |x - y| - 1) ^ 2 := rfl

/-- Self-distance vanishes for `PaperLib.BMetric.sqExpBSuprametric`. -/
@[simp]
lemma sqExpBSuprametric_self (x : ℝ) : sqExpBSuprametric x x = 0 := by
  simp [sqExpBSuprametric_apply]

/-- `PaperLib.BMetric.sqExpBSuprametric` is a $(4, 2)$-$b$-suprametric on $\mathbb{R}$. -/
theorem isBSuprametric_four_two_sqExpBSuprametric : IsBSuprametric 4 2 sqExpBSuprametric := by
  have heq : ∀ x y, sqExpBSuprametric x y = expSuprametric x y ^ 2 := fun _ _ ↦ rfl
  refine ⟨by norm_num, by norm_num,
    isSemiMetric_iff.mpr ⟨fun x y ↦ sq_nonneg _, fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun x y z ↦ ?_⟩
  · rw [heq, sq_eq_zero_iff, isSuprametric_one_expSuprametric.eq_zero_iff]
  · simp only [heq, expSuprametric_symm x y]
  · simp only [heq]
    set A := expSuprametric x z
    set B := expSuprametric z y
    set C := expSuprametric x y
    have hC_nn : 0 ≤ C := expSuprametric_nonneg x y
    have htri : C ≤ A + B + A * B := by
      simpa only [one_mul] using isSuprametric_one_expSuprametric.triangle x y z
    have hsq1 : C ^ 2 ≤ (A + B + A * B) ^ 2 := pow_le_pow_left₀ hC_nn htri 2
    nlinarith [sq_nonneg (A + B - A * B), sq_nonneg (A - B)]

/-- Separating witness: `PaperLib.BMetric.sqExpBSuprametric` is not an $s$-$b$-metric for any
constant $s \in \mathbb{R}$. -/
theorem not_isBMetric_sqExpBSuprametric (s : ℝ) : ¬ IsBMetric s sqExpBSuprametric := by
  intro hd
  have hs : 1 ≤ s := hd.one_le
  set t : ℝ := 2 * s
  have ht : 0 ≤ t := by positivity
  have heq : ∀ x y, sqExpBSuprametric x y = expSuprametric x y ^ 2 := fun _ _ ↦ rfl
  have htri := hd.triangle 0 (2 * t) t
  simp only [heq, expSuprametric_zero_two_mul ht, expSuprametric_self_two_mul t] at htri
  set a : ℝ := expSuprametric 0 t
  have ha_ge : t ≤ a := by
    simp only [a, expSuprametric_apply, zero_sub, abs_neg, abs_of_nonneg ht]
    linarith [Real.add_one_le_exp t]
  have ha_pos : 0 < a := by linarith
  have hfactor : (a * (a + 2)) ^ 2 = a ^ 2 * (a + 2) ^ 2 := by ring
  rw [hfactor] at htri
  have hgt : 2 * s < (a + 2) ^ 2 := by nlinarith
  have hmul : a ^ 2 * (2 * s) < a ^ 2 * (a + 2) ^ 2 :=
    mul_lt_mul_of_pos_left hgt (sq_pos_of_pos ha_pos)
  linarith

/-- Separating witness: `PaperLib.BMetric.sqExpBSuprametric` is not a $c$-suprametric for any
constant $c \in \mathbb{R}$, witnessing that the class of $b$-suprametric spaces strictly contains
the union of $b$-metric spaces and suprametric spaces. -/
theorem not_isSuprametric_sqExpBSuprametric (c : ℝ) : ¬ IsSuprametric c sqExpBSuprametric := by
  intro hd
  have hc : 0 ≤ c := hd.c_nonneg
  have hc2_pos : 0 < c + 2 := by linarith
  set t : ℝ := 1 / (c + 2)
  have ht_pos : 0 < t := one_div_pos.mpr hc2_pos
  have ht : 0 ≤ t := ht_pos.le
  have heq : ∀ x y, sqExpBSuprametric x y = expSuprametric x y ^ 2 := fun _ _ ↦ rfl
  have htri := hd.triangle 0 (2 * t) t
  simp only [heq, expSuprametric_zero_two_mul ht, expSuprametric_self_two_mul t] at htri
  set a : ℝ := expSuprametric 0 t
  have ha_def : a = Real.exp t - 1 := by
    simp only [a, expSuprametric_apply, zero_sub, abs_neg, abs_of_nonneg ht]
  have ha_pos : 0 < a := by
    rw [ha_def]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos)
  have hexp_bound : (-t + 1) * Real.exp t ≤ 1 := by
    have h1 : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
    have hmul : (-t + 1) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have h1mt : -t + 1 = (c + 1) / (c + 2) := by
    have hne : c + 2 ≠ 0 := hc2_pos.ne'
    dsimp [t]
    field_simp [hne]
    ring
  have hexp : Real.exp t = a + 1 := by linarith [ha_def]
  rw [h1mt, hexp, div_mul_eq_mul_div, div_le_iff₀ hc2_pos] at hexp_bound
  have hca_le_one : (c + 1) * a ≤ 1 := by linarith
  have ha_le_one : a ≤ 1 := by nlinarith
  have hca2_le_one : c * a ^ 2 ≤ 1 := by nlinarith
  have hfactor : (a * (a + 2)) ^ 2 = a ^ 2 * (a + 2) ^ 2 := by ring
  have hrhs : a ^ 2 + a ^ 2 + c * a ^ 2 * a ^ 2 = a ^ 2 * (2 + c * a ^ 2) := by ring
  rw [hfactor, hrhs] at htri
  have hlt : 2 + c * a ^ 2 < (a + 2) ^ 2 := by nlinarith
  have hmul : a ^ 2 * (2 + c * a ^ 2) < a ^ 2 * (a + 2) ^ 2 :=
    mul_lt_mul_of_pos_left hlt (sq_pos_of_pos ha_pos)
  linarith

/-- Completeness of $(\mathbb{R}, \mathrm{sqExpBSuprametric})$. -/
theorem isComplete_sqExpBSuprametric : IsComplete sqExpBSuprametric := by
  rw [isComplete_iff]
  intro x hx
  have hx_exp : IsCauchySeq expSuprametric x := by
    rw [isCauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (isCauchySeq_iff.mp hx) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsq : expSuprametric (x m) (x n) ^ 2 < ε ^ 2 := hN m hm n hn
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg (expSuprametric_nonneg _ _), abs_of_pos hε] at habs
  obtain ⟨l, hl⟩ := (isComplete_iff.mp isComplete_expSuprametric) x hx_exp
  refine ⟨l, ?_⟩
  rw [convergesTo_iff] at hl ⊢
  simpa only [sqExpBSuprametric_apply, expSuprametric_apply, zero_pow (by positivity : 2 ≠ 0)]
    using hl.pow 2

end Witnesses

end PaperLib.BMetric
