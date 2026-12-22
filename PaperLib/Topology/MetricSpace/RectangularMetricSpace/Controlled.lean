module

public import PaperLib.Topology.BMetricSpace.Rectangular
public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Controlled Rectangular Metric Spaces and Cauchy Limit Uniqueness

This module develops rectangular $b$-metric spaces, extended rectangular $b$-metric spaces,
controlled metric spaces, and controlled rectangular metric spaces (with edge weights
$\alpha : X \times X \to [1, \infty)$), together with off-diagonal weight asymptotics, Cauchy
limit uniqueness, and an asymmetric complete witness on `Bool ⊕ ℕ` demonstrating sharpness of
edge-weight convergence hypotheses (see
`PaperLib.Topology.MetricSpace.RectangularMetricSpace.ControlledContraction` for the contractive
fixed-point theorems).

## Main definitions

- `PaperLib.RectangularMetric.IsRectangularBMetric`,
  `PaperLib.RectangularMetric.IsExtendedRectangularBMetric`,
  `PaperLib.RectangularMetric.IsControlledMetric`,
  `PaperLib.RectangularMetric.IsControlledRectangularMetric`.
- `PaperLib.RectangularMetric.TendstoOffDiag`, `PaperLib.RectangularMetric.HasLimSupGeOneLt`,
  `PaperLib.RectangularMetric.HasSupLimGeOneLt`.
- `PaperLib.RectangularMetric.asymmetricLimitDist`,
  `PaperLib.RectangularMetric.asymmetricLimitAlpha`.

## Main results

- `PaperLib.RectangularMetric.isRectangularBMetric_one_iff`,
  `PaperLib.RectangularMetric.isControlledRectangularMetric_const_iff`,
  `PaperLib.RectangularMetric.isExtendedRectangularBMetric_const_iff`.
- `PaperLib.RectangularMetric.IsControlledRectangularMetric.isComplete_of_finite`,
  `PaperLib.RectangularMetric.IsExtendedRectangularBMetric.isComplete_of_finite`.
- `PaperLib.RectangularMetric.IsControlledRectangularMetric.convergesTo_unique_of_isCauchySeq` and
  `exists_complete_controlledRectangularMetric_cauchy_two_limits_asymmetric` (in
  `PaperLib.RectangularMetric`).

## References

- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer International
  Publishing, 2014, doi:10.1007/978-3-319-10927-5, ISBN 978-3-319-10926-8.
- R. George, S. Radenović, K. P. Reshma, and S. Shukla, *Rectangular b-metric space and
  contraction principles*, J. Nonlinear Sci. Appl. (2015), doi:10.22436/jnsa.008.06.11.
- N. Mlaiki, H. Aydi, N. Souayah, and T. Abdeljawad, *Controlled Metric Type Spaces and the
  Related Contraction Principle*, Mathematics (2018), doi:10.3390/math6100194.
- Z. Mustafa, V. Parvaneh, M. M. M. Jaradat, and Z. Kadelburg, *Extended Rectangular b-Metric
  Spaces and Some Fixed Point Theorems for Contractive Mappings*, Symmetry (2019),
  doi:10.3390/sym11040594.
* Mohamed Rossafi, Abdelkarim Kari, *Fixed point theorems in controlled rectangular metric
  spaces*, arXiv:2201.05691 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Function
open scoped Topology

namespace PaperLib.RectangularMetric

/-! ### Rectangular b-, Extended, Controlled, and Controlled Rectangular Metric Spaces -/

section Definitions

variable {X : Type*}

/-- A function $d : X \times X \to \mathbb{R}$ is a *rectangular $b$-metric* with constant
$s \ge 1$ if $d$ is nonnegative, separates points, is symmetric, and satisfies
$d(x, y) \le s \bigl(d(x, w) + d(w, z) + d(z, y)\bigr)$ for all $x, y \in X$ and distinct
$w, z \in X \setminus \{x, y\}$. -/
abbrev IsRectangularBMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  RectangularBMetric.IsRectangularBMetric s d

lemma isRectangularBMetric_def (s : ℝ) (d : X → X → ℝ) :
    IsRectangularBMetric s d =
      (1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
          d x y ≤ s * (d x w + d w z + d z y)) := rfl

@[grind =] lemma isRectangularBMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsRectangularBMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
          d x y ≤ s * (d x w + d w z + d z y) := Iff.rfl

/-- A function $d : X \times X \to \mathbb{R}$ is an *extended rectangular $b$-metric* with control
function $\theta : X \times X \to [1, \infty)$ if $d$ is nonnegative, separates points, is
symmetric, and satisfies $d(x, y) \le \theta(x, y)\bigl(d(x, w) + d(w, z) + d(z, y)\bigr)$ for all
$x, y \in X$ and distinct $w, z \in X \setminus \{x, y\}$. -/
@[expose] def IsExtendedRectangularBMetric (θ : X → X → ℝ) (d : X → X → ℝ) : Prop :=
  (∀ x y, 1 ≤ θ x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
      d x y ≤ θ x y * (d x w + d w z + d z y)

lemma isExtendedRectangularBMetric_def (θ : X → X → ℝ) (d : X → X → ℝ) :
    IsExtendedRectangularBMetric θ d =
      ((∀ x y, 1 ≤ θ x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
          d x y ≤ θ x y * (d x w + d w z + d z y)) := rfl

@[grind =] lemma isExtendedRectangularBMetric_iff {θ : X → X → ℝ} {d : X → X → ℝ} :
    IsExtendedRectangularBMetric θ d ↔
      (∀ x y, 1 ≤ θ x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
          d x y ≤ θ x y * (d x w + d w z + d z y) := Iff.rfl

/-- A function $d : X \times X \to \mathbb{R}$ is a *controlled metric* with control function
$\alpha : X \times X \to [1, \infty)$ if $d$ is nonnegative, separates points, is symmetric, and
satisfies $d(x, y) \le \alpha(x, z)\,d(x, z) + \alpha(z, y)\,d(z, y)$ for all $x, y, z \in X$. -/
@[expose] def IsControlledMetric (α : X → X → ℝ) (d : X → X → ℝ) : Prop :=
  (∀ x y, 1 ≤ α x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ α x z * d x z + α z y * d z y

lemma isControlledMetric_def (α : X → X → ℝ) (d : X → X → ℝ) :
    IsControlledMetric α d =
      ((∀ x y, 1 ≤ α x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ α x z * d x z + α z y * d z y) := rfl

@[grind =] lemma isControlledMetric_iff {α : X → X → ℝ} {d : X → X → ℝ} :
    IsControlledMetric α d ↔
      (∀ x y, 1 ≤ α x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ α x z * d x z + α z y * d z y := Iff.rfl

/-- A function $d : X \times X \to \mathbb{R}$ is a *controlled rectangular metric* with control
function $\alpha : X \times X \to [1, \infty)$ if $d$ is nonnegative, separates points, is
symmetric, and satisfies $d(x, y) \le \alpha(x, w)\,d(x, w) + \alpha(w, z)\,d(w, z) +
\alpha(z, y)\,d(z, y)$ for all $x, y \in X$ and distinct $w, z \in X \setminus \{x, y\}$. -/
@[expose] def IsControlledRectangularMetric (α : X → X → ℝ) (d : X → X → ℝ) : Prop :=
  (∀ x y, 1 ≤ α x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
      d x y ≤ α x w * d x w + α w z * d w z + α z y * d z y

lemma isControlledRectangularMetric_def (α : X → X → ℝ) (d : X → X → ℝ) :
    IsControlledRectangularMetric α d =
      ((∀ x y, 1 ≤ α x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
          d x y ≤ α x w * d x w + α w z * d w z + α z y * d z y) := rfl

@[grind =] lemma isControlledRectangularMetric_iff {α : X → X → ℝ} {d : X → X → ℝ} :
    IsControlledRectangularMetric α d ↔
      (∀ x y, 1 ≤ α x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
          d x y ≤ α x w * d x w + α w z * d w z + α z y * d z y := Iff.rfl

/-- Characterization of `IsControlledRectangularMetric` restricting the quadrilateral inequality
to quadruples of pairwise distinct points ($x \ne y$ as well). -/
theorem isControlledRectangularMetric_iff_pairwise_ne {α : X → X → ℝ} {d : X → X → ℝ} :
    IsControlledRectangularMetric α d ↔
      (∀ x y, 1 ≤ α x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y w z, x ≠ y → w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
          d x y ≤ α x w * d x w + α w z * d w z + α z y * d z y := by
  rw [isControlledRectangularMetric_iff]
  refine and_congr_right fun hα ↦ and_congr_right fun hnn ↦
    and_congr_right fun heq ↦ and_congr_right fun _ ↦
      ⟨fun h x y w z _ ↦ h x y w z, fun h x y w z hwx hwy hzx hzy hwz ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rw [(heq x x).mpr rfl]
    have h1 := mul_nonneg (by linarith [hα x w] : 0 ≤ α x w) (hnn x w)
    have h2 := mul_nonneg (by linarith [hα w z] : 0 ≤ α w z) (hnn w z)
    have h3 := mul_nonneg (by linarith [hα z x] : 0 ≤ α z x) (hnn z x)
    linarith
  · exact h x y w z hxy hwx hwy hzx hzy hwz

/-- Characterization of `IsExtendedRectangularBMetric` restricting the quadrilateral inequality to
quadruples of pairwise distinct points ($x \ne y$ as well). -/
theorem isExtendedRectangularBMetric_iff_pairwise_ne {θ : X → X → ℝ} {d : X → X → ℝ} :
    IsExtendedRectangularBMetric θ d ↔
      (∀ x y, 1 ≤ θ x y) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y w z, x ≠ y → w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
          d x y ≤ θ x y * (d x w + d w z + d z y) := by
  rw [isExtendedRectangularBMetric_iff]
  refine and_congr_right fun hθ ↦ and_congr_right fun hnn ↦
    and_congr_right fun heq ↦ and_congr_right fun _ ↦
      ⟨fun h x y w z _ ↦ h x y w z, fun h x y w z hwx hwy hzx hzy hwz ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rw [(heq x x).mpr rfl]
    exact mul_nonneg (by linarith [hθ x x] : 0 ≤ θ x x) (by linarith [hnn x w, hnn w z, hnn z x])
  · exact h x y w z hxy hwx hwy hzx hzy hwz

/-- Constructor for `IsControlledRectangularMetric` requiring the four-point bound only on
pairwise distinct quadruples ($x \ne y$). -/
theorem isControlledRectangularMetric_of_ne {α : X → X → ℝ} {d : X → X → ℝ}
    (hα : ∀ x y, 1 ≤ α x y) (hnonneg : ∀ x y, 0 ≤ d x y) (heq : ∀ x y, d x y = 0 ↔ x = y)
    (hsymm : ∀ x y, d x y = d y x)
    (hrect : ∀ x y w z, x ≠ y → w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
      d x y ≤ α x w * d x w + α w z * d w z + α z y * d z y) :
    IsControlledRectangularMetric α d :=
  isControlledRectangularMetric_iff_pairwise_ne.mpr ⟨hα, hnonneg, heq, hsymm, hrect⟩

/-- Constructor for `IsExtendedRectangularBMetric` requiring the four-point bound only on pairwise
distinct quadruples ($x \ne y$). -/
theorem isExtendedRectangularBMetric_of_ne {θ : X → X → ℝ} {d : X → X → ℝ}
    (hθ : ∀ x y, 1 ≤ θ x y) (hnonneg : ∀ x y, 0 ≤ d x y) (heq : ∀ x y, d x y = 0 ↔ x = y)
    (hsymm : ∀ x y, d x y = d y x)
    (hrect : ∀ x y w z, x ≠ y → w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
      d x y ≤ θ x y * (d x w + d w z + d z y)) :
    IsExtendedRectangularBMetric θ d :=
  isExtendedRectangularBMetric_iff_pairwise_ne.mpr ⟨hθ, hnonneg, heq, hsymm, hrect⟩

section Projections

lemma IsRectangularBMetric.one_le {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) :
    1 ≤ s := RectangularBMetric.IsRectangularBMetric.one_le hd

lemma IsRectangularBMetric.nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    (x y : X) : 0 ≤ d x y := RectangularBMetric.IsRectangularBMetric.nonneg hd x y

lemma IsRectangularBMetric.eq_zero_iff {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x y : X} : d x y = 0 ↔ x = y := RectangularBMetric.IsRectangularBMetric.eq_zero_iff hd

lemma IsRectangularBMetric.self {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) (x : X) :
    d x x = 0 := RectangularBMetric.IsRectangularBMetric.self hd x

lemma IsRectangularBMetric.pos_of_ne {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x y : X} (hxy : x ≠ y) : 0 < d x y :=
  RectangularBMetric.IsRectangularBMetric.pos_of_ne hd hxy

lemma IsRectangularBMetric.symm {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    (x y : X) : d x y = d y x := RectangularBMetric.IsRectangularBMetric.symm hd x y

lemma IsRectangularBMetric.rect {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x y w z : X} (hwx : w ≠ x) (hwy : w ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (hwz : w ≠ z) :
    d x y ≤ s * (d x w + d w z + d z y) :=
  RectangularBMetric.IsRectangularBMetric.quadrilateral hd hwx hwy hzx hzy hwz

lemma IsExtendedRectangularBMetric.one_le {θ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) (x y : X) : 1 ≤ θ x y := hd.1 x y

lemma IsExtendedRectangularBMetric.pos_weight {θ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) (x y : X) : 0 < θ x y := by linarith [hd.one_le x y]

lemma IsExtendedRectangularBMetric.nonneg_weight {θ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) (x y : X) : 0 ≤ θ x y := (hd.pos_weight x y).le

lemma IsExtendedRectangularBMetric.nonneg {θ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) (x y : X) : 0 ≤ d x y := hd.2.1 x y

lemma IsExtendedRectangularBMetric.eq_zero_iff {θ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) {x y : X} : d x y = 0 ↔ x = y := hd.2.2.1 x y

lemma IsExtendedRectangularBMetric.self {θ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) (x : X) : d x x = 0 := hd.eq_zero_iff.mpr rfl

lemma IsExtendedRectangularBMetric.pos_of_ne {θ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) {x y : X} (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))

lemma IsExtendedRectangularBMetric.symm {θ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) (x y : X) : d x y = d y x := hd.2.2.2.1 x y

lemma IsExtendedRectangularBMetric.rect {θ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) {x y w z : X}
    (hwx : w ≠ x) (hwy : w ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (hwz : w ≠ z) :
    d x y ≤ θ x y * (d x w + d w z + d z y) := hd.2.2.2.2 x y w z hwx hwy hzx hzy hwz

lemma IsControlledMetric.one_le {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledMetric α d) (x y : X) : 1 ≤ α x y := hd.1 x y

lemma IsControlledMetric.pos_weight {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledMetric α d) (x y : X) : 0 < α x y := by linarith [hd.one_le x y]

lemma IsControlledMetric.nonneg_weight {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledMetric α d) (x y : X) : 0 ≤ α x y := (hd.pos_weight x y).le

lemma IsControlledMetric.nonneg {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledMetric α d) (x y : X) : 0 ≤ d x y := hd.2.1 x y

lemma IsControlledMetric.eq_zero_iff {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledMetric α d) {x y : X} : d x y = 0 ↔ x = y := hd.2.2.1 x y

lemma IsControlledMetric.self {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledMetric α d) (x : X) : d x x = 0 := hd.eq_zero_iff.mpr rfl

lemma IsControlledMetric.pos_of_ne {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledMetric α d) {x y : X} (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))

lemma IsControlledMetric.symm {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledMetric α d) (x y : X) : d x y = d y x := hd.2.2.2.1 x y

lemma IsControlledMetric.triangle {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledMetric α d) (x y z : X) :
    d x y ≤ α x z * d x z + α z y * d z y := hd.2.2.2.2 x y z

lemma IsControlledRectangularMetric.one_le {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (x y : X) : 1 ≤ α x y := hd.1 x y

lemma IsControlledRectangularMetric.pos_weight {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (x y : X) : 0 < α x y := by linarith [hd.one_le x y]

lemma IsControlledRectangularMetric.nonneg_weight {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (x y : X) : 0 ≤ α x y := (hd.pos_weight x y).le

lemma IsControlledRectangularMetric.nonneg {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (x y : X) : 0 ≤ d x y := hd.2.1 x y

lemma IsControlledRectangularMetric.eq_zero_iff {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {x y : X} : d x y = 0 ↔ x = y := hd.2.2.1 x y

lemma IsControlledRectangularMetric.self {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (x : X) : d x x = 0 := hd.eq_zero_iff.mpr rfl

lemma IsControlledRectangularMetric.pos_of_ne {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {x y : X} (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))

lemma IsControlledRectangularMetric.symm {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (x y : X) : d x y = d y x := hd.2.2.2.1 x y

lemma IsControlledRectangularMetric.rect {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {x y w z : X}
    (hwx : w ≠ x) (hwy : w ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (hwz : w ≠ z) :
    d x y ≤ α x w * d x w + α w z * d w z + α z y * d z y :=
  hd.2.2.2.2 x y w z hwx hwy hzx hzy hwz

end Projections

section Hierarchy

/-- Rectangular $b$-metrics with constant $s = 1$ coincide with Branciari rectangular metrics. -/
theorem isRectangularBMetric_one_iff {d : X → X → ℝ} :
    IsRectangularBMetric 1 d ↔ IsRectangularMetric d := by
  simp only [isRectangularBMetric_iff, isRectangularMetric_iff, le_refl, true_and, one_mul]

/-- A controlled rectangular metric with constant weight $s$ on a nonempty set is equivalent to a
rectangular $b$-metric with constant $s$. -/
theorem isControlledRectangularMetric_const_iff [Nonempty X] {s : ℝ} {d : X → X → ℝ} :
    IsControlledRectangularMetric (fun _ _ ↦ s) d ↔ IsRectangularBMetric s d := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simp only [isControlledRectangularMetric_iff, isRectangularBMetric_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1 x₀ x₀, h2, h3, h4, fun x y w z hx hy zx zy wz ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨fun _ _ ↦ h1, h2, h3, h4, fun x y w z hx hy zx zy wz ↦ ?_⟩⟩
  all_goals linarith [h5 x y w z hx hy zx zy wz]

/-- An extended rectangular $b$-metric with constant weight $s$ on a nonempty set is equivalent to a
rectangular $b$-metric with constant $s$. -/
theorem isExtendedRectangularBMetric_const_iff [Nonempty X] {s : ℝ} {d : X → X → ℝ} :
    IsExtendedRectangularBMetric (fun _ _ ↦ s) d ↔ IsRectangularBMetric s d := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simp only [isExtendedRectangularBMetric_iff, isRectangularBMetric_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1 x₀ x₀, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨fun _ _ ↦ h1, h2, h3, h4, h5⟩⟩

/-- Every Branciari rectangular metric is a controlled rectangular metric with unit weight $1$. -/
theorem IsRectangularMetric.isControlledRectangularMetric {d : X → X → ℝ}
    (hd : IsRectangularMetric d) : IsControlledRectangularMetric (fun _ _ ↦ 1) d :=
  ⟨fun _ _ ↦ le_rfl, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm,
    fun _ _ _ _ hwx hwy hzx hzy hwz ↦ by simpa only [one_mul] using hd.rect hwx hwy hzx hzy hwz⟩

/-- Every Branciari rectangular metric is an extended rectangular $b$-metric with unit
weight $1$. -/
theorem IsRectangularMetric.isExtendedRectangularBMetric {d : X → X → ℝ}
    (hd : IsRectangularMetric d) : IsExtendedRectangularBMetric (fun _ _ ↦ 1) d :=
  ⟨fun _ _ ↦ le_rfl, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm,
    fun _ _ _ _ hwx hwy hzx hzy hwz ↦ by simpa only [one_mul] using hd.rect hwx hwy hzx hzy hwz⟩

/-- Increasing the control weight pointwise preserves `IsControlledRectangularMetric`. -/
theorem IsControlledRectangularMetric.mono_weight {α α' : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (hα : ∀ x y, α x y ≤ α' x y) :
    IsControlledRectangularMetric α' d := by
  refine ⟨fun x y ↦ (hd.one_le x y).trans (hα x y), hd.nonneg, fun _ _ ↦ hd.eq_zero_iff,
    hd.symm, fun x y w z hwx hwy hzx hzy hwz ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (hα x w) (hd.nonneg x w)
  have h2 := mul_le_mul_of_nonneg_right (hα w z) (hd.nonneg w z)
  have h3 := mul_le_mul_of_nonneg_right (hα z y) (hd.nonneg z y)
  linarith [hd.rect hwx hwy hzx hzy hwz]

/-- Increasing the control weight pointwise preserves `IsExtendedRectangularBMetric`. -/
theorem IsExtendedRectangularBMetric.mono_weight {θ θ' : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedRectangularBMetric θ d) (hθ : ∀ x y, θ x y ≤ θ' x y) :
    IsExtendedRectangularBMetric θ' d := by
  refine ⟨fun x y ↦ (hd.one_le x y).trans (hθ x y), hd.nonneg, fun _ _ ↦ hd.eq_zero_iff,
    hd.symm, fun x y w z hwx hwy hzx hzy hwz ↦ ?_⟩
  have hsum : 0 ≤ d x w + d w z + d z y := by
    linarith [hd.nonneg x w, hd.nonneg w z, hd.nonneg z y]
  exact (hd.rect hwx hwy hzx hzy hwz).trans (mul_le_mul_of_nonneg_right (hθ x y) hsum)

/-- Pulling back a controlled rectangular metric along an injective map yields a controlled
rectangular metric. -/
theorem IsControlledRectangularMetric.comp_injective {Y : Type*} {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {f : Y → X} (hf : Function.Injective f) :
    IsControlledRectangularMetric (fun y₁ y₂ ↦ α (f y₁) (f y₂)) (fun y₁ y₂ ↦ d (f y₁) (f y₂)) :=
  ⟨fun y₁ y₂ ↦ hd.one_le (f y₁) (f y₂), fun y₁ y₂ ↦ hd.nonneg (f y₁) (f y₂),
    fun _ _ ↦ hd.eq_zero_iff.trans hf.eq_iff, fun y₁ y₂ ↦ hd.symm (f y₁) (f y₂),
    fun _ _ _ _ hwx hwy hzx hzy hwz ↦
      hd.rect (hf.ne hwx) (hf.ne hwy) (hf.ne hzx) (hf.ne hzy) (hf.ne hwz)⟩

/-- Restricting a controlled rectangular metric to any subset $Y \subseteq X$ yields a controlled
rectangular metric on $Y$. -/
theorem IsControlledRectangularMetric.restrict {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (Y : Set X) :
    IsControlledRectangularMetric (fun x y : Y ↦ α x.val y.val) (fun x y : Y ↦ d x.val y.val) :=
  hd.comp_injective Subtype.val_injective

/-- Scaling a controlled rectangular metric by a positive constant $c > 0$ yields a controlled
rectangular metric with the same control function. -/
theorem IsControlledRectangularMetric.const_mul {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {c : ℝ} (hc : 0 < c) :
    IsControlledRectangularMetric α (fun x y ↦ c * d x y) := by
  refine ⟨hd.one_le, fun x y ↦ mul_nonneg hc.le (hd.nonneg x y), fun x y ↦ ?_,
    fun x y ↦ congrArg (c * ·) (hd.symm x y), fun x y w z hwx hwy hzx hzy hwz ↦ ?_⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', hd.eq_zero_iff]
  · calc c * d x y ≤ c * (α x w * d x w + α w z * d w z + α z y * d z y) :=
          mul_le_mul_of_nonneg_left (hd.rect hwx hwy hzx hzy hwz) hc.le
      _ = α x w * (c * d x w) + α w z * (c * d w z) + α z y * (c * d z y) := by ring

end Hierarchy

section SequenceBasics

private lemma convergesTo_iff_eps_of_nonneg {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {u : ℕ → X} {a : X} :
    ConvergesTo d u a ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) a < ε := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by
      have hlt := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (u n) a)] at hlt⟩
  · rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (u n) a)]; exact hN n hn⟩

private lemma convergesTo_of_eventually_eq_of_self {d : X → X → ℝ}
    (hself : ∀ x, d x x = 0) {u : ℕ → X} {a : X} (h : ∀ᶠ n in atTop, u n = a) :
    ConvergesTo d u a :=
  convergesTo_iff.mpr (tendsto_const_nhds.congr' (h.mono fun _ hn ↦ by
    dsimp only; rw [hn, hself a]))

private lemma exists_frequently_eq_of_finite_aux [Finite X] (u : ℕ → X) :
    ∃ a : X, ∃ᶠ n in atTop, u n = a := by
  by_contra hnone
  push Not at hnone
  rcases (eventually_all.mpr hnone).exists with ⟨n, hn⟩
  exact hn (u n) rfl

private lemma eventually_const_of_isCauchySeq_of_finite_aux [Finite X] {d : X → X → ℝ}
    (hpos : ∀ {x y : X}, x ≠ y → 0 < d x y) {u : ℕ → X} (hu : IsCauchySeq d u) :
    ∃ a : X, ∀ᶠ n in atTop, u n = a := by
  rcases exists_frequently_eq_of_finite_aux u with ⟨a, ha⟩
  have hall : ∀ x : {x : X // x ≠ a}, ∀ᶠ n in atTop, u n ≠ x.val := fun ⟨x, hxa⟩ ↦ by
    rcases hu (d a x) (hpos hxa.symm) with ⟨N, hN⟩
    rcases (frequently_atTop.mp ha) N with ⟨m, hm, hum⟩
    refine eventually_atTop.mpr ⟨N, fun n hn hun ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [hum, hun] at hlt
    exact lt_irrefl _ hlt
  exact ⟨a, (eventually_all.mpr hall).mono fun n hn ↦ by_contra fun hne ↦ hn ⟨u n, hne⟩ rfl⟩

/-- $\varepsilon$-$N$ characterization of sequential convergence in a controlled rectangular metric
space. -/
theorem IsControlledRectangularMetric.convergesTo_iff_eps {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {u : ℕ → X} {a : X} :
    ConvergesTo d u a ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) a < ε :=
  convergesTo_iff_eps_of_nonneg hd.nonneg

/-- Every constant sequence converges to its value in a controlled rectangular metric space. -/
theorem IsControlledRectangularMetric.convergesTo_const {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (c : X) : ConvergesTo d (fun _ ↦ c) c := by
  rw [convergesTo_iff]; simp [hd.self c]

/-- Any sequence eventually equal to $a$ converges to $a$ in a controlled rectangular metric
space. -/
theorem IsControlledRectangularMetric.convergesTo_of_eventually_eq {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {u : ℕ → X} {a : X} (h : ∀ᶠ n in atTop, u n = a) :
    ConvergesTo d u a :=
  convergesTo_of_eventually_eq_of_self hd.self h

/-- Every constant sequence in a controlled rectangular metric space is Cauchy. -/
theorem IsControlledRectangularMetric.isCauchySeq_const {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (c : X) : IsCauchySeq d (fun _ ↦ c) :=
  fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa [hd.self c] using hε⟩

/-- Adjacent distances $d(u_n, u_{n+1})$ tend to $0$ along any Cauchy sequence in a controlled
rectangular metric space. -/
theorem IsControlledRectangularMetric.tendsto_succ_of_isCauchySeq {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {u : ℕ → X} (hu : IsCauchySeq d u) :
    Tendsto (fun n ↦ d (u n) (u (n + 1))) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hu ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
    exact hN n hn (n + 1) (Nat.le_succ_of_le hn)⟩

/-- On a finite controlled rectangular metric space, every sequence converging to $a$ is eventually
equal to $a$. -/
theorem IsControlledRectangularMetric.eventually_eq_of_convergesTo_of_finite [Finite X]
    {α : X → X → ℝ} {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) {u : ℕ → X} {a : X}
    (hu : ConvergesTo d u a) : ∀ᶠ n in atTop, u n = a := by
  have hall : ∀ x : {x : X // x ≠ a}, ∀ᶠ n in atTop, u n ≠ x.val := fun ⟨x, hxa⟩ ↦ by
    rcases (hd.convergesTo_iff_eps.mp hu) (d x a) (hd.pos_of_ne hxa) with ⟨N, hN⟩
    exact eventually_atTop.mpr ⟨N, fun n hn hun ↦ lt_irrefl _ (hun ▸ hN n hn)⟩
  exact (eventually_all.mpr hall).mono fun n hn ↦ by_contra fun hne ↦ hn ⟨u n, hne⟩ rfl

/-- On a finite controlled rectangular metric space, every Cauchy sequence is eventually
constant. -/
theorem IsControlledRectangularMetric.eventually_const_of_isCauchySeq_of_finite [Finite X]
    {α : X → X → ℝ} {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) {u : ℕ → X}
    (hu : IsCauchySeq d u) : ∃ a : X, ∀ᶠ n in atTop, u n = a :=
  eventually_const_of_isCauchySeq_of_finite_aux (fun hne ↦ hd.pos_of_ne hne) hu

/-- Every finite controlled rectangular metric space is complete. -/
theorem IsControlledRectangularMetric.isComplete_of_finite [Finite X] {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) : IsComplete d := fun _ hu ↦
  let ⟨a, ha⟩ := hd.eventually_const_of_isCauchySeq_of_finite hu
  ⟨a, hd.convergesTo_of_eventually_eq ha⟩

/-- Every finite extended rectangular $b$-metric space is complete. -/
theorem IsExtendedRectangularBMetric.isComplete_of_finite [Finite X] {θ : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsExtendedRectangularBMetric θ d) : IsComplete d := fun _ hu ↦
  let ⟨a, ha⟩ := eventually_const_of_isCauchySeq_of_finite_aux (fun hne ↦ hd.pos_of_ne hne) hu
  ⟨a, convergesTo_of_eventually_eq_of_self hd.self ha⟩

end SequenceBasics

end Definitions

/-! ### Off-Diagonal Double Limits and Supremum/Ratio Weight Predicates -/

section Asymptotics

/-- Off-diagonal double convergence $\lim_{n, m \to \infty,\, n \ne m} g(n, m) = L$: for every
$\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $|g(n, m) - L| < \varepsilon$ for all
$n, m \ge N$ with $n \ne m$. -/
@[expose] def TendstoOffDiag (g : ℕ → ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, n ≠ m → |g n m - L| < ε

lemma tendstoOffDiag_def (g : ℕ → ℕ → ℝ) (L : ℝ) :
    TendstoOffDiag g L =
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, n ≠ m → |g n m - L| < ε) := rfl

@[grind =] lemma tendstoOffDiag_iff {g : ℕ → ℕ → ℝ} {L : ℝ} :
    TendstoOffDiag g L ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, n ≠ m → |g n m - L| < ε := Iff.rfl

/-- Uniqueness of the off-diagonal double limit `TendstoOffDiag`. -/
theorem TendstoOffDiag.unique {g : ℕ → ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : TendstoOffDiag g L₁) (h₂ : TendstoOffDiag g L₂) : L₁ = L₂ := by
  by_contra hne
  have hε : 0 < |L₁ - L₂| / 2 := by positivity
  rcases h₁ (|L₁ - L₂| / 2) hε with ⟨N₁, hN₁⟩
  rcases h₂ (|L₁ - L₂| / 2) hε with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have h1 := hN₁ N (le_max_left _ _) (N + 1) (Nat.le_succ_of_le (le_max_left _ _)) (by omega)
  have h2 := hN₂ N (le_max_right _ _) (N + 1) (Nat.le_succ_of_le (le_max_right _ _)) (by omega)
  have htri : |L₁ - L₂| ≤ |g N (N + 1) - L₁| + |g N (N + 1) - L₂| := by
    calc |L₁ - L₂| = |(L₁ - g N (N + 1)) + (g N (N + 1) - L₂)| := by ring_nf
      _ ≤ |L₁ - g N (N + 1)| + |g N (N + 1) - L₂| := abs_add_le _ _
      _ = |g N (N + 1) - L₁| + |g N (N + 1) - L₂| := by rw [abs_sub_comm L₁]
  linarith

/-- Off-diagonal convergence implies convergence along $n \mapsto g(n, n + 1)$. -/
theorem TendstoOffDiag.tendsto_succ {g : ℕ → ℕ → ℝ} {L : ℝ} (h : TendstoOffDiag g L) :
    Tendsto (fun n ↦ g n (n + 1)) atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ by
    rw [Real.dist_eq]; exact hN n hn (n + 1) (Nat.le_succ_of_le hn) (by omega)⟩

/-- Off-diagonal convergence implies convergence along $n \mapsto g(n, n + 2)$. -/
theorem TendstoOffDiag.tendsto_add_two {g : ℕ → ℕ → ℝ} {L : ℝ} (h : TendstoOffDiag g L) :
    Tendsto (fun n ↦ g n (n + 2)) atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact hN n hn (n + 2) (by omega) (by omega)⟩

/-- If `TendstoOffDiag g L` holds and $L < B$, then $g(n, m) < B$ for all sufficiently large
$n \ne m$. -/
theorem TendstoOffDiag.eventually_lt {g : ℕ → ℕ → ℝ} {L B : ℝ}
    (h : TendstoOffDiag g L) (hLB : L < B) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, n ≠ m → g n m < B := by
  rcases h (B - L) (sub_pos.mpr hLB) with ⟨N, hN⟩
  exact ⟨N, fun n hn m hm hnm ↦ by linarith [(abs_lt.mp (hN n hn m hm hnm)).2]⟩

/-- Off-diagonal convergence is preserved along strictly monotone subsequences. -/
theorem TendstoOffDiag.subseq_strictMono {g : ℕ → ℕ → ℝ} {L : ℝ} (h : TendstoOffDiag g L)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoOffDiag (fun n m ↦ g (φ n) (φ m)) L := fun ε hε ↦
  let ⟨N, hN⟩ := h ε hε
  ⟨N, fun n hn m hm hnm ↦
    hN (φ n) (hn.trans (hφ.id_le n)) (φ m) (hm.trans (hφ.id_le m)) (hφ.injective.ne hnm)⟩

/-- Product-filter convergence $(n, m) \to (\infty, \infty)$ implies off-diagonal convergence. -/
theorem TendstoOffDiag.of_tendsto_prod {g : ℕ → ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun p : ℕ × ℕ ↦ g p.1 p.2) (atTop ×ˢ atTop) (nhds L)) :
    TendstoOffDiag g L := by
  intro ε hε
  rw [Metric.tendsto_nhds] at h
  rcases (Filter.eventually_prod_iff).mp (h ε hε) with ⟨p, hp, q, hq, hpq⟩
  rcases Filter.eventually_atTop.mp hp with ⟨N₁, hN₁⟩
  rcases Filter.eventually_atTop.mp hq with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn m hm _ ↦ ?_⟩
  have hdist : dist (g n m) L < ε :=
    hpq (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ m ((le_max_right _ _).trans hm))
  rwa [Real.dist_eq] at hdist

/-- Constant functions converge off-diagonally to their constant value. -/
theorem tendstoOffDiag_const (L : ℝ) : TendstoOffDiag (fun _ _ ↦ L) L :=
  fun _ hε ↦ ⟨0, fun _ _ _ _ _ ↦ by simpa only [sub_self, abs_zero] using hε⟩

/-- Guarded formulation of $\lim_{i \to \infty} \sup_{m \ge 1} g(i, m) < C$: eventually the slice
$m \mapsto g(i, m)$ ($m \ge 1$) is bounded above and its supremum converges to some $L < C$. -/
@[expose] def HasLimSupGeOneLt (g : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  (∀ᶠ i in atTop, BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ g i m.val)) ∧
    ∃ L < C, Tendsto (fun i ↦ ⨆ m : {m : ℕ // 1 ≤ m}, g i m.val) atTop (nhds L)

lemma hasLimSupGeOneLt_def (g : ℕ → ℕ → ℝ) (C : ℝ) :
    HasLimSupGeOneLt g C =
      ((∀ᶠ i in atTop, BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ g i m.val)) ∧
        ∃ L < C, Tendsto (fun i ↦ ⨆ m : {m : ℕ // 1 ≤ m}, g i m.val) atTop (nhds L)) := rfl

@[grind =] lemma hasLimSupGeOneLt_iff {g : ℕ → ℕ → ℝ} {C : ℝ} :
    HasLimSupGeOneLt g C ↔
      (∀ᶠ i in atTop, BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ g i m.val)) ∧
        ∃ L < C, Tendsto (fun i ↦ ⨆ m : {m : ℕ // 1 ≤ m}, g i m.val) atTop (nhds L) := Iff.rfl

/-- Guarded formulation of $\sup_{m \ge 1} \lim_{i \to \infty} g(i, m) < C$: there exists $B < C$
such that for every $m \ge 1$, the limit $\lim_{i \to \infty} g(i, m)$ exists and is at most
$B$. -/
@[expose] def HasSupLimGeOneLt (g : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ B < C, ∀ m ≥ 1, ∃ L ≤ B, Tendsto (fun i ↦ g i m) atTop (nhds L)

lemma hasSupLimGeOneLt_def (g : ℕ → ℕ → ℝ) (C : ℝ) :
    HasSupLimGeOneLt g C =
      (∃ B < C, ∀ m ≥ 1, ∃ L ≤ B, Tendsto (fun i ↦ g i m) atTop (nhds L)) := rfl

@[grind =] lemma hasSupLimGeOneLt_iff {g : ℕ → ℕ → ℝ} {C : ℝ} :
    HasSupLimGeOneLt g C ↔
      ∃ B < C, ∀ m ≥ 1, ∃ L ≤ B, Tendsto (fun i ↦ g i m) atTop (nhds L) := Iff.rfl

/-- Relating `HasSupLimGeOneLt` to boundedness and `⨆` over $m \ge 1$ of the column limits
$L(m) = \lim_{i \to \infty} g(i, m)$. -/
theorem HasSupLimGeOneLt.bddAbove_and_iSup_lt {g : ℕ → ℕ → ℝ} {C : ℝ}
    (h : HasSupLimGeOneLt g C) {L : ℕ → ℝ}
    (hL : ∀ m ≥ 1, Tendsto (fun i ↦ g i m) atTop (nhds (L m))) :
    BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ L m.val) ∧
      (⨆ m : {m : ℕ // 1 ≤ m}, L m.val) < C := by
  rcases h with ⟨B, hBC, hcol⟩
  have hle : ∀ m : {m : ℕ // 1 ≤ m}, L m.val ≤ B := fun ⟨m, hm⟩ ↦ by
    rcases hcol m hm with ⟨L', hL'B, hL'⟩
    exact (tendsto_nhds_unique (hL m hm) hL').symm ▸ hL'B
  have : Nonempty {m : ℕ // 1 ≤ m} := ⟨⟨1, le_rfl⟩⟩
  exact ⟨⟨B, fun _ ⟨m, hm⟩ ↦ hm ▸ hle m⟩, (ciSup_le hle).trans_lt hBC⟩

end Asymptotics

/-! ### Uniqueness of Cauchy Limits and Asymmetric Counterexample (`Bool ⊕ ℕ`) -/

section LimitUniqueness

variable {X : Type*}

/-- In a controlled rectangular metric space $(X, \alpha, d)$, a Cauchy sequence $(u_n)$ can have at
most one limit provided $\alpha(x, u_n)$, $\alpha(u_n, y)$, and off-diagonal $\alpha(u_n, u_m)$
admit finite limits. -/
theorem IsControlledRectangularMetric.convergesTo_unique_of_isCauchySeq {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) {u : ℕ → X} {x y : X}
    (hu : IsCauchySeq d u) (hx : ConvergesTo d u x) (hy : ConvergesTo d u y)
    (hαx : ∃ L : ℝ, Tendsto (fun n ↦ α x (u n)) atTop (nhds L))
    (hαy : ∃ L : ℝ, Tendsto (fun n ↦ α (u n) y) atTop (nhds L))
    (hαd : ∃ L : ℝ, TendstoOffDiag (fun n m ↦ α (u n) (u m)) L) : x = y := by
  by_contra hxy
  have hη : 0 < d x y := hd.pos_of_ne hxy
  have hnot_x : ¬ (∃ᶠ n in atTop, u n = x) := fun hfreq ↦ by
    rcases (hd.convergesTo_iff_eps.mp hy) (d x y) hη with ⟨N, hN⟩
    rcases frequently_atTop.mp hfreq N with ⟨n, hn, hun⟩
    have hlt := hN n hn; rw [hun] at hlt; exact lt_irrefl _ hlt
  have hnot_y : ¬ (∃ᶠ n in atTop, u n = y) := fun hfreq ↦ by
    rcases (hd.convergesTo_iff_eps.mp hx) (d x y) hη with ⟨N, hN⟩
    rcases frequently_atTop.mp hfreq N with ⟨n, hn, hun⟩
    have hlt := hN n hn; rw [hun, hd.symm y x] at hlt; exact lt_irrefl _ hlt
  rw [Filter.not_frequently] at hnot_x hnot_y
  rcases eventually_atTop.mp (hnot_x.and hnot_y) with ⟨N₀, hN₀⟩
  have hfreq_succ : ∃ᶠ n in atTop, u n ≠ u (n + 1) := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    rcases eventually_atTop.mp hnot with ⟨N₁, hN₁⟩
    let M := max N₀ N₁
    have hconst : ∀ n ≥ M, u n = u M := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hkk := hN₁ k ((le_max_right N₀ N₁).trans hk)
        push Not at hkk; exact hkk.symm.trans ih
    rcases (hd.convergesTo_iff_eps.mp hx) (d (u M) x)
      (hd.pos_of_ne (hN₀ M (le_max_left N₀ N₁)).1) with ⟨N₂, hN₂⟩
    have hlt := hN₂ (max M N₂) (le_max_right M N₂)
    rw [hconst (max M N₂) (le_max_left M N₂)] at hlt
    exact lt_irrefl _ hlt
  rcases hαx with ⟨Lx, hLx⟩
  rcases hαy with ⟨Ly, hLy⟩
  rcases hαd with ⟨Ld, hLd⟩
  have hdx : Tendsto (fun n ↦ d x (u n)) atTop (nhds 0) := by
    simpa only [hd.symm x] using convergesTo_iff.mp hx
  have hdu := hd.tendsto_succ_of_isCauchySeq hu
  have hdy : Tendsto (fun n ↦ d (u (n + 1)) y) atTop (nhds 0) :=
    (convergesTo_iff.mp hy).comp (tendsto_add_atTop_nat 1)
  have hαy1 : Tendsto (fun n ↦ α (u (n + 1)) y) atTop (nhds Ly) := by
    simpa only [Function.comp_def] using hLy.comp (tendsto_add_atTop_nat 1)
  have hf : Tendsto (fun n ↦
      α x (u n) * d x (u n) + α (u n) (u (n + 1)) * d (u n) (u (n + 1)) +
        α (u (n + 1)) y * d (u (n + 1)) y) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      ((hLx.mul hdx).add (hLd.tendsto_succ.mul hdu)).add (hαy1.mul hdy)
  have hlt_ev : ∀ᶠ n in atTop,
      α x (u n) * d x (u n) + α (u n) (u (n + 1)) * d (u n) (u (n + 1)) +
        α (u (n + 1)) y * d (u (n + 1)) y < d x y := by
    rcases Metric.tendsto_atTop.mp hf (d x y) hη with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  rcases ((eventually_ge_atTop N₀).and hlt_ev).and_frequently hfreq_succ |>.exists with
    ⟨n, ⟨hn₀, hsum_lt⟩, hne_succ⟩
  have hrect := hd.rect (hN₀ n hn₀).1 (hN₀ n hn₀).2 (hN₀ (n + 1) (Nat.le_succ_of_le hn₀)).1
    (hN₀ (n + 1) (Nat.le_succ_of_le hn₀)).2 hne_succ
  linarith

end LimitUniqueness

/-! ### Asymmetric Complete Witness on `Bool ⊕ ℕ` Refuting Weight-Free Limit Uniqueness -/

section AsymmetricCounterexample

/-- Asymmetric counterexample distance on `Bool ⊕ ℕ`: $d(\mathrm{inl}(0), \mathrm{inl}(1)) = 1$,
$d(\mathrm{inr}(n), \mathrm{inl}(b)) = 2^{-n}$, and $d(\mathrm{inr}(n), \mathrm{inr}(m)) =
2^{-\min(n, m)}$ for $n \ne m$. -/
@[expose] noncomputable def asymmetricLimitDist : Bool ⊕ ℕ → Bool ⊕ ℕ → ℝ
  | Sum.inl b₁, Sum.inl b₂ => if b₁ = b₂ then 0 else 1
  | Sum.inr m, Sum.inr n => if m = n then 0 else (2 : ℝ) ^ (-(min m n : ℤ))
  | Sum.inl _, Sum.inr n => (2 : ℝ) ^ (-(n : ℤ))
  | Sum.inr n, Sum.inl _ => (2 : ℝ) ^ (-(n : ℤ))

lemma asymmetricLimitDist_def (x y : Bool ⊕ ℕ) :
    asymmetricLimitDist x y =
      match x, y with
      | Sum.inl b₁, Sum.inl b₂ => if b₁ = b₂ then 0 else 1
      | Sum.inr m, Sum.inr n => if m = n then 0 else (2 : ℝ) ^ (-(min m n : ℤ))
      | Sum.inl _, Sum.inr n => (2 : ℝ) ^ (-(n : ℤ))
      | Sum.inr n, Sum.inl _ => (2 : ℝ) ^ (-(n : ℤ)) := rfl

@[simp, grind =] lemma asymmetricLimitDist_self (x : Bool ⊕ ℕ) :
    asymmetricLimitDist x x = 0 := by cases x <;> simp [asymmetricLimitDist_def]

@[simp, grind =] lemma asymmetricLimitDist_inl_inl (b₁ b₂ : Bool) :
    asymmetricLimitDist (Sum.inl b₁) (Sum.inl b₂) = if b₁ = b₂ then 0 else 1 := rfl

@[simp, grind =] lemma asymmetricLimitDist_inr_inr (m n : ℕ) :
    asymmetricLimitDist (Sum.inr m) (Sum.inr n) =
      if m = n then 0 else (2 : ℝ) ^ (-(min m n : ℤ)) := rfl

@[simp, grind =] lemma asymmetricLimitDist_inl_inr (b : Bool) (n : ℕ) :
    asymmetricLimitDist (Sum.inl b) (Sum.inr n) = (2 : ℝ) ^ (-(n : ℤ)) := rfl

@[simp, grind =] lemma asymmetricLimitDist_inr_inl (n : ℕ) (b : Bool) :
    asymmetricLimitDist (Sum.inr n) (Sum.inl b) = (2 : ℝ) ^ (-(n : ℤ)) := rfl

/-- Asymmetric weight function on `Bool ⊕ ℕ` setting $\alpha(\mathrm{inr}(n), \mathrm{inl}(1)) =
\alpha(\mathrm{inl}(1), \mathrm{inr}(n)) = 2^{n + 1}$ and $\alpha = 1$ elsewhere. -/
@[expose] noncomputable def asymmetricLimitAlpha : Bool ⊕ ℕ → Bool ⊕ ℕ → ℝ
  | Sum.inl true, Sum.inr n => (2 : ℝ) ^ (n + 1)
  | Sum.inr n, Sum.inl true => (2 : ℝ) ^ (n + 1)
  | _, _ => 1

lemma asymmetricLimitAlpha_def (x y : Bool ⊕ ℕ) :
    asymmetricLimitAlpha x y =
      match x, y with
      | Sum.inl true, Sum.inr n => (2 : ℝ) ^ (n + 1)
      | Sum.inr n, Sum.inl true => (2 : ℝ) ^ (n + 1)
      | _, _ => 1 := rfl

@[simp, grind =] lemma asymmetricLimitAlpha_inr_false (n : ℕ) :
    asymmetricLimitAlpha (Sum.inr n) (Sum.inl false) = 1 := rfl

@[simp, grind =] lemma asymmetricLimitAlpha_false_inr (n : ℕ) :
    asymmetricLimitAlpha (Sum.inl false) (Sum.inr n) = 1 := rfl

@[simp, grind =] lemma asymmetricLimitAlpha_inr_true (n : ℕ) :
    asymmetricLimitAlpha (Sum.inr n) (Sum.inl true) = (2 : ℝ) ^ (n + 1) := rfl

@[simp, grind =] lemma asymmetricLimitAlpha_true_inr (n : ℕ) :
    asymmetricLimitAlpha (Sum.inl true) (Sum.inr n) = (2 : ℝ) ^ (n + 1) := rfl

@[simp, grind =] lemma asymmetricLimitAlpha_inr_inr (m n : ℕ) :
    asymmetricLimitAlpha (Sum.inr m) (Sum.inr n) = 1 := rfl

private lemma asymmetricLimitAlpha_one_le (x y : Bool ⊕ ℕ) : 1 ≤ asymmetricLimitAlpha x y := by
  cases x with
  | inl b => cases b <;> cases y <;> simp only [asymmetricLimitAlpha_def] <;>
      first | exact le_rfl | exact one_le_pow₀ (by norm_num)
  | inr n => cases y with
    | inl b => cases b <;> simp only [asymmetricLimitAlpha_def] <;>
        first | exact le_rfl | exact one_le_pow₀ (by norm_num)
    | inr _ => simp [asymmetricLimitAlpha_def]

private lemma asymmetricLimitDist_nonneg (x y : Bool ⊕ ℕ) : 0 ≤ asymmetricLimitDist x y := by
  cases x <;> cases y <;> simp only [asymmetricLimitDist_def]
  · split_ifs <;> norm_num
  · exact zpow_nonneg (by norm_num) _
  · exact zpow_nonneg (by norm_num) _
  · split_ifs
    · norm_num
    · exact zpow_nonneg (by norm_num) _

private lemma asymmetricLimitDist_le_one (x y : Bool ⊕ ℕ) : asymmetricLimitDist x y ≤ 1 := by
  cases x with
  | inl b₁ => cases y with
    | inl b₂ => simp only [asymmetricLimitDist_inl_inl]; split_ifs <;> norm_num
    | inr n => exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  | inr m => cases y with
    | inl b₂ => exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    | inr n =>
      simp only [asymmetricLimitDist_inr_inr]; split_ifs
      · norm_num
      · exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

private lemma one_le_weighted_of_true_left {p q : Bool ⊕ ℕ} (hp : p = Sum.inl true)
    (hpq : p ≠ q) : 1 ≤ asymmetricLimitAlpha p q * asymmetricLimitDist p q := by
  subst hp; cases q with
  | inl b =>
    cases b
    · simp [asymmetricLimitAlpha_def, asymmetricLimitDist_inl_inl]
    · exact absurd rfl hpq
  | inr n =>
    rw [asymmetricLimitAlpha_true_inr, asymmetricLimitDist_inl_inr, zpow_neg, zpow_natCast]
    calc (1 : ℝ) ≤ 2 := by norm_num
      _ = (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n)⁻¹ := by
            rw [pow_succ', mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private lemma one_le_weighted_of_true_right {p q : Bool ⊕ ℕ} (hq : q = Sum.inl true)
    (hpq : p ≠ q) : 1 ≤ asymmetricLimitAlpha p q * asymmetricLimitDist p q := by
  subst hq; cases p with
  | inl b =>
    cases b
    · simp [asymmetricLimitAlpha_def, asymmetricLimitDist_inl_inl]
    · exact absurd rfl hpq
  | inr n =>
    rw [asymmetricLimitAlpha_inr_true, asymmetricLimitDist_inr_inl, zpow_neg, zpow_natCast]
    calc (1 : ℝ) ≤ 2 := by norm_num
      _ = (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n)⁻¹ := by
            rw [pow_succ', mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private lemma asymmetricLimitDist_ultrametric {p q r : Bool ⊕ ℕ}
    (hp : p ≠ Sum.inl true) (hq : q ≠ Sum.inl true) (hr : r ≠ Sum.inl true) :
    asymmetricLimitDist p r ≤ max (asymmetricLimitDist p q) (asymmetricLimitDist q r) := by
  have case_inl : ∀ x : Bool ⊕ ℕ, x ≠ Sum.inl true → x = Sum.inl false ∨ ∃ n, x = Sum.inr n := by
    intro x hx
    cases x with
    | inl b =>
      cases b
      · exact Or.inl rfl
      · exact absurd rfl hx
    | inr n => exact Or.inr ⟨n, rfl⟩
  have h2pos : ∀ z : ℤ, (0 : ℝ) ≤ (2 : ℝ) ^ z := fun _ ↦ zpow_nonneg (by norm_num) _
  have h2le : ∀ {a b : ℤ}, a ≤ b → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
    fun h ↦ zpow_le_zpow_right₀ (by norm_num) h
  rcases case_inl p hp with rfl | ⟨np, rfl⟩ <;> rcases case_inl q hq with rfl | ⟨nq, rfl⟩ <;>
    rcases case_inl r hr with rfl | ⟨nr, rfl⟩
  · simp
  · simp
  · simp only [asymmetricLimitDist_inl_inl, asymmetricLimitDist_inl_inr, ↓reduceIte]
    exact le_max_of_le_right (h2pos _)
  · simp only [asymmetricLimitDist_inl_inr, asymmetricLimitDist_inr_inr]
    split_ifs with hpr
    · subst hpr; simp
    · exact le_max_of_le_right (h2le (by omega))
  · simp
  · simp only [asymmetricLimitDist_inr_inl, asymmetricLimitDist_inr_inr,
      asymmetricLimitDist_inl_inr]
    split_ifs with hpn
    · subst hpn; exact le_max_of_le_left (h2pos _)
    · rw [le_max_iff]
      rcases le_total np nr with hle | hle
      · left; exact h2le (by omega)
      · right; exact h2le (by omega)
  · simp only [asymmetricLimitDist_inr_inr, asymmetricLimitDist_inr_inl]
    split_ifs with hpq
    · subst hpq; exact le_max_right _ _
    · exact le_max_of_le_left (h2le (by omega))
  · simp only [asymmetricLimitDist_inr_inr]
    by_cases hpr : np = nr
    · simp only [hpr, ↓reduceIte]
      exact le_max_of_le_left (by split_ifs <;> [exact le_rfl; exact h2pos _])
    · simp only [hpr, ↓reduceIte]
      by_cases hpq : np = nq
      · simp only [hpq, ↓reduceIte]
        by_cases hqr : nq = nr
        · exact absurd (hpq.trans hqr) hpr
        · simp only [hqr, ↓reduceIte]; exact le_max_right _ _
      · by_cases hqr : nq = nr
        · simp only [hqr, ↓reduceIte]
          exact le_max_of_le_left (by simp only [hpr, ↓reduceIte]; exact le_rfl)
        · simp only [hpq, hqr, ↓reduceIte, le_max_iff]
          by_cases hmin : nq ≤ min np nr
          · left; exact h2le (by omega)
          · by_cases h1 : np ≤ nr
            · left; exact h2le (by omega)
            · right; exact h2le (by omega)

/-- `(Bool ⊕ ℕ, asymmetricLimitAlpha, asymmetricLimitDist)` is a controlled rectangular metric
space. -/
theorem isControlledRectangularMetric_asymmetricLimit :
    IsControlledRectangularMetric asymmetricLimitAlpha asymmetricLimitDist := by
  refine isControlledRectangularMetric_of_ne asymmetricLimitAlpha_one_le
    asymmetricLimitDist_nonneg (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y w z _ hwx _ _ hzy hwz ↦ ?_)
  · cases x with
    | inl b₁ => cases y with
      | inl b₂ =>
        simp only [asymmetricLimitDist_inl_inl, Sum.inl.injEq]; split_ifs with h <;> simp [h]
      | inr n =>
        simp only [asymmetricLimitDist_inl_inr, reduceCtorEq, iff_false]
        exact (zpow_pos (by norm_num) _).ne'
    | inr m => cases y with
      | inl b₂ =>
        simp only [asymmetricLimitDist_inr_inl, reduceCtorEq, iff_false]
        exact (zpow_pos (by norm_num) _).ne'
      | inr n =>
        simp only [asymmetricLimitDist_inr_inr, Sum.inr.injEq]
        by_cases h : m = n
        · simp [h]
        · simp only [h, ↓reduceIte, iff_false]; exact (zpow_pos (by norm_num) _).ne'
  · cases x <;> cases y <;> simp [eq_comm, min_comm]
  · have hpos1 : 0 ≤ asymmetricLimitAlpha x w * asymmetricLimitDist x w :=
      mul_nonneg (by linarith [asymmetricLimitAlpha_one_le x w]) (asymmetricLimitDist_nonneg x w)
    have hpos2 : 0 ≤ asymmetricLimitAlpha w z * asymmetricLimitDist w z :=
      mul_nonneg (by linarith [asymmetricLimitAlpha_one_le w z]) (asymmetricLimitDist_nonneg w z)
    have hpos3 : 0 ≤ asymmetricLimitAlpha z y * asymmetricLimitDist z y :=
      mul_nonneg (by linarith [asymmetricLimitAlpha_one_le z y]) (asymmetricLimitDist_nonneg z y)
    by_cases hx : x = Sum.inl true
    · linarith [asymmetricLimitDist_le_one x y, one_le_weighted_of_true_left hx hwx.symm]
    · by_cases hy : y = Sum.inl true
      · linarith [asymmetricLimitDist_le_one x y, one_le_weighted_of_true_right hy hzy]
      · by_cases hw : w = Sum.inl true
        · linarith [asymmetricLimitDist_le_one x y, one_le_weighted_of_true_right hw hwx.symm]
        · by_cases hz : z = Sum.inl true
          · linarith [asymmetricLimitDist_le_one x y, one_le_weighted_of_true_right hz hwz]
          · have htri1 := asymmetricLimitDist_ultrametric hx hw hz
            have htri2 := asymmetricLimitDist_ultrametric hx hz hy
            have h1 := le_mul_of_one_le_left (asymmetricLimitDist_nonneg x w)
              (asymmetricLimitAlpha_one_le x w)
            have h2 := le_mul_of_one_le_left (asymmetricLimitDist_nonneg w z)
              (asymmetricLimitAlpha_one_le w z)
            have h3 := le_mul_of_one_le_left (asymmetricLimitDist_nonneg z y)
              (asymmetricLimitAlpha_one_le z y)
            have hmax1 : max (asymmetricLimitDist x w) (asymmetricLimitDist w z) ≤
                asymmetricLimitDist x w + asymmetricLimitDist w z :=
              max_le (by linarith [asymmetricLimitDist_nonneg w z])
                (by linarith [asymmetricLimitDist_nonneg x w])
            have hmax2 : max (asymmetricLimitDist x z) (asymmetricLimitDist z y) ≤
                asymmetricLimitDist x z + asymmetricLimitDist z y :=
              max_le (by linarith [asymmetricLimitDist_nonneg z y])
                (by linarith [asymmetricLimitDist_nonneg x z])
            linarith

/-- `(Bool ⊕ ℕ, asymmetricLimitDist)` is complete. -/
theorem isComplete_asymmetricLimitDist : IsComplete asymmetricLimitDist := by
  intro v hv
  by_cases hfreq : ∃ a : Bool ⊕ ℕ, ∃ᶠ k in atTop, v k = a
  · rcases hfreq with ⟨a, ha⟩
    refine ⟨a, isControlledRectangularMetric_asymmetricLimit.convergesTo_iff_eps.mpr fun ε hε ↦ ?_⟩
    rcases hv ε hε with ⟨N, hN⟩; rcases frequently_atTop.mp ha N with ⟨j, hj, hvj⟩
    exact ⟨N, fun k hk ↦ by have hlt := hN k hk j hj; rwa [hvj] at hlt⟩
  · push Not at hfreq
    refine ⟨Sum.inl false, isControlledRectangularMetric_asymmetricLimit.convergesTo_iff_eps.mpr
      fun ε hε ↦ ?_⟩
    rcases exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1) with ⟨M, hM⟩
    have hall : ∀ᶠ k in atTop, v k ≠ Sum.inl false ∧ v k ≠ Sum.inl true ∧
        ∀ m < M, v k ≠ Sum.inr m := by
      refine (hfreq (Sum.inl false)).and ((hfreq (Sum.inl true)).and ?_)
      have hfin := (eventually_all_finite (Finset.finite_toSet (Finset.range M))).mpr fun m _ ↦
        hfreq (Sum.inr m)
      exact hfin.mono fun k hk m hm ↦ hk m (Finset.mem_coe.mpr (Finset.mem_range.mpr hm))
    rcases eventually_atTop.mp hall with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    rcases hN k hk with ⟨hf, ht, hnr⟩
    cases hvk : v k with
    | inl b =>
      cases b
      · exact absurd hvk hf
      · exact absurd hvk ht
    | inr m =>
      have hm : M ≤ m := by by_contra hlt; exact hnr m (Nat.lt_of_not_le hlt) hvk
      rw [asymmetricLimitDist_inr_inl, zpow_neg, zpow_natCast, ← inv_pow]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_lt
        (by simpa only [one_div] using hM)

/-- The sequence $n \mapsto \mathrm{inr}(n)$ is Cauchy in `(Bool ⊕ ℕ, asymmetricLimitDist)`. -/
theorem isCauchySeq_asymmetricLimit_inr : IsCauchySeq asymmetricLimitDist Sum.inr := by
  intro ε hε
  rcases exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1) with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  simp only [asymmetricLimitDist_inr_inr]
  by_cases hmn : m = n; · simp [hmn, hε]
  · simp only [hmn, ↓reduceIte, zpow_neg]
    have hpow : ((2 : ℝ) ^ (min m n : ℤ))⁻¹ ≤ ((2 : ℝ) ^ (N : ℤ))⁻¹ := by
      rw [inv_le_inv₀ (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hpow.trans_lt (by simpa only [zpow_natCast, one_div, inv_pow] using hN)

private lemma convergesTo_asymmetricLimit_inl (b : Bool) :
    ConvergesTo asymmetricLimitDist Sum.inr (Sum.inl b) := by
  refine isControlledRectangularMetric_asymmetricLimit.convergesTo_iff_eps.mpr fun ε hε ↦ ?_
  rcases exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [asymmetricLimitDist_inr_inl, zpow_neg, zpow_natCast, ← inv_pow]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt
    (by simpa only [one_div] using hN)

/-- The Cauchy sequence $n \mapsto \mathrm{inr}(n)$ converges to `Sum.inl false` in
`(Bool ⊕ ℕ, asymmetricLimitDist)`. -/
theorem convergesTo_asymmetricLimit_false :
    ConvergesTo asymmetricLimitDist Sum.inr (Sum.inl false) := convergesTo_asymmetricLimit_inl false

/-- The Cauchy sequence $n \mapsto \mathrm{inr}(n)$ also converges to `Sum.inl true` in
`(Bool ⊕ ℕ, asymmetricLimitDist)`. -/
theorem convergesTo_asymmetricLimit_true :
    ConvergesTo asymmetricLimitDist Sum.inr (Sum.inl true) := convergesTo_asymmetricLimit_inl true

/-- Sharpness witness for Cauchy limit uniqueness: there exists a complete controlled rectangular
metric space `(Bool ⊕ ℕ, α, d)` with a Cauchy sequence $(u_n)$ converging to two distinct limits
$x \ne y$ while $\alpha(u_n, x) \to 1$, $\alpha(x, u_n) \to 1$, and off-diagonal
$\alpha(u_n, u_m) \to 1$ (only $\alpha(u_n, y)$ diverges). -/
theorem exists_complete_controlledRectangularMetric_cauchy_two_limits_asymmetric :
    ∃ (α d : Bool ⊕ ℕ → Bool ⊕ ℕ → ℝ) (u : ℕ → Bool ⊕ ℕ) (x y : Bool ⊕ ℕ),
      IsControlledRectangularMetric α d ∧ IsComplete d ∧ IsCauchySeq d u ∧
      ConvergesTo d u x ∧ ConvergesTo d u y ∧ x ≠ y ∧
      Tendsto (fun n ↦ α (u n) x) atTop (nhds 1) ∧
      Tendsto (fun n ↦ α x (u n)) atTop (nhds 1) ∧
      TendstoOffDiag (fun n m ↦ α (u n) (u m)) 1 := by
  refine ⟨asymmetricLimitAlpha, asymmetricLimitDist, Sum.inr, Sum.inl false, Sum.inl true,
    isControlledRectangularMetric_asymmetricLimit, isComplete_asymmetricLimitDist,
    isCauchySeq_asymmetricLimit_inr, convergesTo_asymmetricLimit_false,
    convergesTo_asymmetricLimit_true, by decide, ?_, ?_, ?_⟩
  · simpa only [asymmetricLimitAlpha_inr_false] using tendsto_const_nhds
  · simpa only [asymmetricLimitAlpha_false_inr] using tendsto_const_nhds
  · simpa only [asymmetricLimitAlpha_inr_inr] using tendstoOffDiag_const 1

end AsymmetricCounterexample

end PaperLib.RectangularMetric
