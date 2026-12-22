module

public import PaperLib.Topology.MetricSpace.SMetricSpace.Basic
public import PaperLib.Topology.MetricLike.PartialMetric

import Mathlib.Tactic

/-!
# Partial $S$-Metric Spaces

This module develops Mlaiki's partial $S$-metric spaces $(X, S)$ over universe-polymorphic
carriers `X : Type*`, generalizing both Sedghi–Shobe–Aliouche $S$-metric spaces and Matthews
partial metric spaces:

1. **Partial $S$-metrics and elementary properties**: `PaperLib.SMetric.IsPartialSMetric`,
   `PaperLib.SMetric.isPartialSMetric_def`, `PaperLib.SMetric.isPartialSMetric_iff`, nonnegativity
   (`PaperLib.SMetric.IsPartialSMetric.nonneg`), point separation
   (`PaperLib.SMetric.IsPartialSMetric.eq_iff`,
   `PaperLib.SMetric.IsPartialSMetric.eq_of_self_eq`), modified anchor triangle inequality
   (`PaperLib.SMetric.IsPartialSMetric.triangle`), small self-distance
   (`PaperLib.SMetric.IsPartialSMetric.self_le`), two-point symmetry
   (`PaperLib.SMetric.IsPartialSMetric.symm_self`), zero-distance consequences
   (`PaperLib.SMetric.IsPartialSMetric.self_eq_zero_of_eq_zero`,
   `PaperLib.SMetric.IsPartialSMetric.eq_of_eq_zero`,
   `PaperLib.SMetric.IsPartialSMetric.pair_eq_zero_iff`), injective pullback
   (`PaperLib.SMetric.IsPartialSMetric.restrict`), and positive scaling
   (`PaperLib.SMetric.IsPartialSMetric.const_mul`).
2. **$S$-metric and partial-metric bridges**: inclusion of $S$-metrics into partial $S$-metrics
   (`PaperLib.SMetric.IsSMetric.isPartialSMetric`) and the partial-metric-max construction
   `PaperLib.SMetric.fromPartialMetricMax`
   (`PaperLib.SMetric.isPartialSMetric_fromPartialMetricMax`).
3. **Separating witnesses**: the continuous partial $S$-metric
   `PaperLib.SMetric.realMaxPartialSMetric` on $[0, \infty)$
   (`PaperLib.SMetric.isPartialSMetric_realMaxPartialSMetric`,
   `PaperLib.SMetric.not_isSMetric_realMaxPartialSMetric`) and the finite $3$-point partial
   $S$-metric `PaperLib.SMetric.finThreePartialSMetric` on `Fin 3`
   (`PaperLib.SMetric.isPartialSMetric_finThreePartialSMetric`,
   `PaperLib.SMetric.not_isSMetric_finThreePartialSMetric`).

## Main definitions

- `PaperLib.SMetric.IsPartialSMetric`: Mlaiki's partial $S$-metric predicate on a carrier `X`.
- `PaperLib.SMetric.fromPartialMetricMax`: partial-metric-max partial $S$-metric construction.
- `PaperLib.SMetric.realMaxPartialSMetric`: continuous partial $S$-metric on $[0, \infty)$.
- `PaperLib.SMetric.finThreePartialSMetric`: finite $3$-point partial $S$-metric on `Fin 3`.

## Main results

- `PaperLib.SMetric.isPartialSMetric_def`, `PaperLib.SMetric.isPartialSMetric_iff`,
  `PaperLib.SMetric.IsPartialSMetric.nonneg`, `PaperLib.SMetric.IsPartialSMetric.eq_iff`,
  `PaperLib.SMetric.IsPartialSMetric.eq_of_self_eq`, `PaperLib.SMetric.IsPartialSMetric.triangle`,
  `PaperLib.SMetric.IsPartialSMetric.self_le`, `PaperLib.SMetric.IsPartialSMetric.symm_self`,
  `PaperLib.SMetric.IsPartialSMetric.self_eq_zero_of_eq_zero`,
  `PaperLib.SMetric.IsPartialSMetric.eq_of_eq_zero`,
  `PaperLib.SMetric.IsPartialSMetric.pair_eq_zero_iff`,
  `PaperLib.SMetric.IsPartialSMetric.restrict`, `PaperLib.SMetric.IsPartialSMetric.const_mul`.
- `PaperLib.SMetric.IsSMetric.isPartialSMetric`, `PaperLib.SMetric.fromPartialMetricMax_def`,
  `PaperLib.SMetric.fromPartialMetricMax_apply`, `PaperLib.SMetric.fromPartialMetricMax_self_eq`,
  `PaperLib.SMetric.fromPartialMetricMax_diag_eq`,
  `PaperLib.SMetric.isPartialSMetric_fromPartialMetricMax`.
- `PaperLib.SMetric.realMaxPartialSMetric_def`, `PaperLib.SMetric.realMaxPartialSMetric_apply`,
  `PaperLib.SMetric.isPartialSMetric_realMaxPartialSMetric`,
  `PaperLib.SMetric.not_isSMetric_realMaxPartialSMetric`,
  `PaperLib.SMetric.finThreePartialSMetric_def`, `PaperLib.SMetric.finThreePartialSMetric_apply`,
  `PaperLib.SMetric.finThreePartialSMetric_self`,
  `PaperLib.SMetric.isPartialSMetric_finThreePartialSMetric`,
  `PaperLib.SMetric.not_isSMetric_finThreePartialSMetric`.

## References

- I. Altun, F. Sola, and H. Simsek, *Generalized contractions on partial metric spaces*,
  Topology and its Applications (2010), DOI: 10.1016/j.topol.2010.08.017.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, New York, 2003,
  DOI: 10.1007/978-0-387-21593-8.
- S. G. Matthews, *Partial Metric Topology*, Annals of the New York Academy of Sciences (1994),
  DOI: 10.1111/j.1749-6632.1994.tb44144.x.
- N. M. Mlaiki, *A contraction principle in partial $S$-metric spaces*, Universal Journal of
  Mathematics and Mathematical Sciences 5 (2014), no. 2, 109–119, Zbl 1307.54049.
- J. R. Munkres, *Topology*, Prentice Hall, 2000, ISBN 0-13-181629-2.
- S. Sedghi, N. Shobe, and A. Aliouche, *A generalization of fixed point theorems in $S$-metric
  spaces*, Matematički Vesnik 64 (2012), no. 249, 258–266.
- N. Souayah and N. Mlaiki, *A coincident point principle for two weakly compatible mappings in
  partial $S$-metric spaces*, Journal of Nonlinear Sciences and Applications (2016),
  DOI: 10.22436/jnsa.009.05.25.
* N. Mlaiki, N. Souayah, K. Abodayeh, T. Abdeljawad, *Contraction Principles in $M_s$-metric
  Spaces*, arXiv:1610.02582 (2016) (source licensed under CC0 1.0).

## Tags

partial S-metric space, S-metric space, partial metric space, generalized metric space, Mlaiki
-/

public section

namespace PaperLib.SMetric

/-! ### Definition and Elementary Properties -/

section Basic

variable {X : Type*}

/-- A function $S : X \times X \times X \to \mathbb{R}$ is a Mlaiki *partial $S$-metric* on $X$
if for all $x, y, z, t \in X$, $S(x, y, z) \ge 0$,
$x = y \iff S(x, x, x) = S(y, y, y) = S(x, x, y)$,
$S(x, y, z) \le S(x, x, t) + S(y, y, t) + S(z, z, t) - S(t, t, t)$,
$S(x, x, x) \le S(x, y, z)$, and $S(x, x, y) = S(y, y, x)$. -/
def IsPartialSMetric {X : Type*} (S : X → X → X → ℝ) : Prop :=
  (∀ x y z, 0 ≤ S x y z) ∧
    (∀ x y, x = y ↔ S x x x = S y y y ∧ S y y y = S x x y) ∧
    (∀ x y z t, S x y z ≤ S x x t + S y y t + S z z t - S t t t) ∧
    (∀ x y z, S x x x ≤ S x y z) ∧
    ∀ x y, S x x y = S y y x

/-- Definitional unfolding of `PaperLib.SMetric.IsPartialSMetric`. -/
lemma isPartialSMetric_def (S : X → X → X → ℝ) :
    IsPartialSMetric S =
      ((∀ x y z, 0 ≤ S x y z) ∧
        (∀ x y, x = y ↔ S x x x = S y y y ∧ S y y y = S x x y) ∧
        (∀ x y z t, S x y z ≤ S x x t + S y y t + S z z t - S t t t) ∧
        (∀ x y z, S x x x ≤ S x y z) ∧
        ∀ x y, S x x y = S y y x) := by
  unfold IsPartialSMetric
  rfl

/-- Unfolding characterization of `PaperLib.SMetric.IsPartialSMetric`. -/
@[grind =]
lemma isPartialSMetric_iff {S : X → X → X → ℝ} :
    IsPartialSMetric S ↔
      (∀ x y z, 0 ≤ S x y z) ∧
        (∀ x y, x = y ↔ S x x x = S y y y ∧ S y y y = S x x y) ∧
        (∀ x y z t, S x y z ≤ S x x t + S y y t + S z z t - S t t t) ∧
        (∀ x y z, S x x x ≤ S x y z) ∧
        ∀ x y, S x x y = S y y x := by
  unfold IsPartialSMetric
  exact Iff.rfl

/-- Every partial $S$-metric takes nonnegative values. -/
lemma IsPartialSMetric.nonneg {S : X → X → X → ℝ} (hS : IsPartialSMetric S) (x y z : X) :
    0 ≤ S x y z :=
  (isPartialSMetric_iff.mp hS).1 x y z

/-- Point separation characterization $x = y \iff S(x, x, x) = S(y, y, y) = S(x, x, y)$ for a
partial $S$-metric. -/
lemma IsPartialSMetric.eq_iff {S : X → X → X → ℝ} (hS : IsPartialSMetric S) (x y : X) :
    x = y ↔ S x x x = S y y y ∧ S y y y = S x x y :=
  (isPartialSMetric_iff.mp hS).2.1 x y

/-- Equality from identical diagonal self-values and two-point value. -/
lemma IsPartialSMetric.eq_of_self_eq {S : X → X → X → ℝ} (hS : IsPartialSMetric S) {x y : X}
    (hxx : S x x x = S y y y) (hyx : S y y y = S x x y) : x = y :=
  (hS.eq_iff x y).mpr ⟨hxx, hyx⟩

/-- Modified anchor triangle inequality of a partial $S$-metric:
$S(x, y, z) \le S(x, x, t) + S(y, y, t) + S(z, z, t) - S(t, t, t)$. -/
lemma IsPartialSMetric.triangle {S : X → X → X → ℝ} (hS : IsPartialSMetric S) (x y z t : X) :
    S x y z ≤ S x x t + S y y t + S z z t - S t t t :=
  (isPartialSMetric_iff.mp hS).2.2.1 x y z t

/-- Small self-distance property $S(x, x, x) \le S(x, y, z)$ of a partial $S$-metric. -/
lemma IsPartialSMetric.self_le {S : X → X → X → ℝ} (hS : IsPartialSMetric S) (x y z : X) :
    S x x x ≤ S x y z :=
  (isPartialSMetric_iff.mp hS).2.2.2.1 x y z

/-- Two-point symmetry $S(x, x, y) = S(y, y, x)$ of a partial $S$-metric. -/
lemma IsPartialSMetric.symm_self {S : X → X → X → ℝ} (hS : IsPartialSMetric S) (x y : X) :
    S x x y = S y y x :=
  (isPartialSMetric_iff.mp hS).2.2.2.2 x y

/-- If $S(x, y, z) = 0$ in a partial $S$-metric space, then $S(x, x, x) = 0$. -/
lemma IsPartialSMetric.self_eq_zero_of_eq_zero {S : X → X → X → ℝ} (hS : IsPartialSMetric S)
    {x y z : X} (hxyz : S x y z = 0) : S x x x = 0 :=
  le_antisymm ((hS.self_le x y z).trans_eq hxyz) (hS.nonneg x x x)

/-- If $S(x, x, y) = 0$ in a partial $S$-metric space, then $x = y$. -/
lemma IsPartialSMetric.eq_of_eq_zero {S : X → X → X → ℝ} (hS : IsPartialSMetric S) {x y : X}
    (hxy : S x x y = 0) : x = y := by
  have hx0 : S x x x = 0 := hS.self_eq_zero_of_eq_zero hxy
  have hy0 : S y y y = 0 := hS.self_eq_zero_of_eq_zero (by rw [hS.symm_self y x, hxy])
  exact hS.eq_of_self_eq (hx0.trans hy0.symm) (hy0.trans hxy.symm)

/-- Two-point zero characterization in a partial $S$-metric space:
$S(x, x, y) = 0$ if and only if $x = y$ and $S(x, x, x) = 0$. -/
lemma IsPartialSMetric.pair_eq_zero_iff {S : X → X → X → ℝ} (hS : IsPartialSMetric S) {x y : X} :
    S x x y = 0 ↔ x = y ∧ S x x x = 0 := by
  refine ⟨fun h ↦ ⟨hS.eq_of_eq_zero h, hS.self_eq_zero_of_eq_zero h⟩, ?_⟩
  rintro ⟨rfl, hx0⟩
  exact hx0

/-- Pulling back a partial $S$-metric along an injective map $f : Y \to X$ yields a partial
$S$-metric on $Y$. -/
theorem IsPartialSMetric.restrict {Y : Type*} {S : X → X → X → ℝ} (hS : IsPartialSMetric S)
    {f : Y → X} (hf : Function.Injective f) :
    IsPartialSMetric (fun x y z ↦ S (f x) (f y) (f z)) := by
  refine isPartialSMetric_iff.mpr ⟨fun x y z ↦ hS.nonneg _ _ _, fun x y ↦ ?_,
    fun x y z t ↦ hS.triangle _ _ _ _, fun x y z ↦ hS.self_le _ _ _,
    fun x y ↦ hS.symm_self _ _⟩
  rw [← hf.eq_iff, hS.eq_iff]

/-- Scaling a partial $S$-metric by a strictly positive real constant $c > 0$ preserves
`PaperLib.SMetric.IsPartialSMetric`. -/
theorem IsPartialSMetric.const_mul {S : X → X → X → ℝ} (hS : IsPartialSMetric S) {c : ℝ}
    (hc : 0 < c) :
    IsPartialSMetric (fun x y z ↦ c * S x y z) := by
  refine isPartialSMetric_iff.mpr ⟨fun x y z ↦ mul_nonneg hc.le (hS.nonneg x y z), fun x y ↦ ?_,
    fun x y z t ↦ ?_, fun x y z ↦ mul_le_mul_of_nonneg_left (hS.self_le x y z) hc.le,
    fun x y ↦ ?_⟩
  · rw [mul_right_inj' hc.ne', mul_right_inj' hc.ne', hS.eq_iff]
  · have htri := mul_le_mul_of_nonneg_left (hS.triangle x y z t) hc.le
    linarith
  · rw [hS.symm_self x y]

end Basic

/-! ### $S$-Metric and Partial-Metric Bridges -/

section Bridges

variable {X : Type*}

/-- Every Sedghi–Shobe–Aliouche $S$-metric is a partial $S$-metric. -/
theorem IsSMetric.isPartialSMetric {S : X → X → X → ℝ} (hS : IsSMetric S) :
    IsPartialSMetric S := by
  refine isPartialSMetric_iff.mpr ⟨hS.nonneg, fun x y ↦ ?_, fun x y z t ↦ ?_,
    fun x y z ↦ ?_, hS.symm_self⟩
  · constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨_, hyx⟩
      exact hS.pair_eq_zero_iff.mp (hyx.symm.trans (hS.self y))
  · have htri := hS.triangle x y z t
    rw [hS.self t]
    linarith
  · rw [hS.self x]
    exact hS.nonneg x y z

/-- Partial-metric-max partial $S$-metric construction:
$(x, y, z) \mapsto \max\{p(x, z), p(y, z)\}$. -/
def fromPartialMetricMax (p : X → X → ℝ) (x y z : X) : ℝ := max (p x z) (p y z)

/-- Definitional unfolding of `PaperLib.SMetric.fromPartialMetricMax`. -/
lemma fromPartialMetricMax_def (p : X → X → ℝ) (x y z : X) :
    fromPartialMetricMax p x y z = max (p x z) (p y z) := by
  unfold fromPartialMetricMax
  rfl

/-- Pointwise evaluation formula for `PaperLib.SMetric.fromPartialMetricMax`. -/
@[grind =]
lemma fromPartialMetricMax_apply (p : X → X → ℝ) (x y z : X) :
    fromPartialMetricMax p x y z = max (p x z) (p y z) := by
  unfold fromPartialMetricMax
  rfl

/-- Two-point evaluation of `PaperLib.SMetric.fromPartialMetricMax`:
$S_{\max}(x, x, y) = p(x, y)$. -/
lemma fromPartialMetricMax_self_eq (p : X → X → ℝ) (x y : X) :
    fromPartialMetricMax p x x y = p x y := by
  rw [fromPartialMetricMax_apply, max_self]

/-- Diagonal evaluation of `PaperLib.SMetric.fromPartialMetricMax`:
$S_{\max}(x, x, x) = p(x, x)$. -/
lemma fromPartialMetricMax_diag_eq (p : X → X → ℝ) (x : X) :
    fromPartialMetricMax p x x x = p x x :=
  fromPartialMetricMax_self_eq p x x

/-- Every Matthews partial metric $p$ induces a partial $S$-metric
$(x, y, z) \mapsto \max\{p(x, z), p(y, z)\}$. -/
theorem isPartialSMetric_fromPartialMetricMax {X : Type*} {p : X → X → ℝ}
    (hp : PaperLib.Metric.IsPartialMetric p) :
    IsPartialSMetric (fromPartialMetricMax p) := by
  refine isPartialSMetric_iff.mpr ⟨fun x y z ↦ le_max_of_le_left (hp.nonneg x z),
    fun x y ↦ ?_, fun x y z t ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · simp only [fromPartialMetricMax_diag_eq, fromPartialMetricMax_self_eq]
    exact hp.eq_iff x y
  · simp only [fromPartialMetricMax_apply, max_self]
    have h1 : p x z ≤ p x t + p z t - p t t := by
      simpa [hp.symm t z] using hp.triangle x t z
    have h2 : p y z ≤ p y t + p z t - p t t := by
      simpa [hp.symm t z] using hp.triangle y t z
    have hxt : 0 ≤ p x t := hp.nonneg x t
    have hyt : 0 ≤ p y t := hp.nonneg y t
    exact max_le (by linarith) (by linarith)
  · simp only [fromPartialMetricMax_diag_eq, fromPartialMetricMax_apply]
    exact le_trans (hp.self_le x z) (le_max_left _ _)
  · simp only [fromPartialMetricMax_self_eq]
    exact hp.symm x y

end Bridges

/-! ### Separating Witnesses -/

section Witnesses

/-- Continuous partial $S$-metric on $[0, \infty)$ defined by
$S(x, y, z) = \max\{\max\{x, y\}, z\}$, induced by Matthews' partial metric
$(x, y) \mapsto \max\{x, y\}$. -/
def realMaxPartialSMetric (x y z : Set.Ici (0 : ℝ)) : ℝ :=
  max (max (x : ℝ) (y : ℝ)) (z : ℝ)

/-- Definitional unfolding of `PaperLib.SMetric.realMaxPartialSMetric`. -/
lemma realMaxPartialSMetric_def (x y z : Set.Ici (0 : ℝ)) :
    realMaxPartialSMetric x y z = max (max (x : ℝ) (y : ℝ)) (z : ℝ) := by
  unfold realMaxPartialSMetric
  rfl

/-- Pointwise evaluation formula for `PaperLib.SMetric.realMaxPartialSMetric`. -/
@[grind =]
lemma realMaxPartialSMetric_apply (x y z : Set.Ici (0 : ℝ)) :
    realMaxPartialSMetric x y z = max (max (x : ℝ) (y : ℝ)) (z : ℝ) := by
  unfold realMaxPartialSMetric
  rfl

/-- `PaperLib.SMetric.realMaxPartialSMetric` is a partial $S$-metric on $[0, \infty)$. -/
theorem isPartialSMetric_realMaxPartialSMetric :
    IsPartialSMetric realMaxPartialSMetric := by
  have heq : realMaxPartialSMetric = fromPartialMetricMax PaperLib.Metric.maxNonneg := by
    funext x y z
    simp only [realMaxPartialSMetric_apply, fromPartialMetricMax_apply,
      PaperLib.Metric.maxNonneg_apply]
    exact le_antisymm
      (max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _)))
        (le_trans (le_max_right _ _) (le_max_left _ _)))
      (max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
        (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
  rw [heq]
  exact isPartialSMetric_fromPartialMetricMax PaperLib.Metric.isPartialMetric_maxNonneg

/-- `PaperLib.SMetric.realMaxPartialSMetric` is not an $S$-metric on $[0, \infty)$, since
$S(1, 1, 1) = 1 \ne 0$. -/
theorem not_isSMetric_realMaxPartialSMetric :
    ¬ IsSMetric realMaxPartialSMetric := by
  intro hS
  have h1 := hS.self ⟨1, zero_le_one⟩
  norm_num [realMaxPartialSMetric_apply] at h1

/-- Finite $3$-point partial $S$-metric on `Fin 3` defined by
$S(x, y, z) = 1 + |x - z| + |y - z|$, having constant diagonal value $S(x, x, x) = 1$ and
therefore failing the $S$-metric diagonal-vanishing axiom. -/
def finThreePartialSMetric (x y z : Fin 3) : ℝ :=
  1 + |(x.val : ℝ) - (z.val : ℝ)| + |(y.val : ℝ) - (z.val : ℝ)|

/-- Definitional unfolding of `PaperLib.SMetric.finThreePartialSMetric`. -/
lemma finThreePartialSMetric_def (x y z : Fin 3) :
    finThreePartialSMetric x y z =
      1 + |(x.val : ℝ) - (z.val : ℝ)| + |(y.val : ℝ) - (z.val : ℝ)| := by
  unfold finThreePartialSMetric
  rfl

/-- Pointwise evaluation formula for `PaperLib.SMetric.finThreePartialSMetric`. -/
@[grind =]
lemma finThreePartialSMetric_apply (x y z : Fin 3) :
    finThreePartialSMetric x y z =
      1 + |(x.val : ℝ) - (z.val : ℝ)| + |(y.val : ℝ) - (z.val : ℝ)| := by
  unfold finThreePartialSMetric
  rfl

/-- Diagonal evaluation of `PaperLib.SMetric.finThreePartialSMetric`: $S(x, x, x) = 1$ for all
$x \in \mathrm{Fin}\,3$. -/
lemma finThreePartialSMetric_self (x : Fin 3) :
    finThreePartialSMetric x x x = 1 := by
  simp [finThreePartialSMetric_apply]

/-- `PaperLib.SMetric.finThreePartialSMetric` is a partial $S$-metric on `Fin 3`. -/
theorem isPartialSMetric_finThreePartialSMetric :
    IsPartialSMetric finThreePartialSMetric := by
  refine isPartialSMetric_iff.mpr ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x y z t ↦ ?_,
    fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · simp only [finThreePartialSMetric_apply]
    linarith [abs_nonneg ((x.val : ℝ) - (z.val : ℝ)), abs_nonneg ((y.val : ℝ) - (z.val : ℝ))]
  · simp only [finThreePartialSMetric_self, finThreePartialSMetric_apply]
    constructor
    · rintro rfl
      simp
    · rintro ⟨_, h⟩
      have habs : |(x.val : ℝ) - (y.val : ℝ)| = 0 := by linarith
      have hval : (x.val : ℝ) = (y.val : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp habs)
      exact Fin.ext (Nat.cast_injective hval)
  · simp only [finThreePartialSMetric_apply, sub_self, abs_zero]
    have h1 : |(x.val : ℝ) - (z.val : ℝ)| ≤
        |(x.val : ℝ) - (t.val : ℝ)| + |(t.val : ℝ) - (z.val : ℝ)| := abs_sub_le _ _ _
    have h2 : |(y.val : ℝ) - (z.val : ℝ)| ≤
        |(y.val : ℝ) - (t.val : ℝ)| + |(t.val : ℝ) - (z.val : ℝ)| := abs_sub_le _ _ _
    rw [abs_sub_comm (t.val : ℝ) (z.val : ℝ)] at h1 h2
    have hxt : 0 ≤ |(x.val : ℝ) - (t.val : ℝ)| := abs_nonneg _
    have hyt : 0 ≤ |(y.val : ℝ) - (t.val : ℝ)| := abs_nonneg _
    linarith
  · simp only [finThreePartialSMetric_self, finThreePartialSMetric_apply]
    linarith [abs_nonneg ((x.val : ℝ) - (z.val : ℝ)), abs_nonneg ((y.val : ℝ) - (z.val : ℝ))]
  · simp only [finThreePartialSMetric_apply, abs_sub_comm]

/-- `PaperLib.SMetric.finThreePartialSMetric` is not an $S$-metric on `Fin 3`, since
$S(0, 0, 0) = 1 \ne 0$. -/
theorem not_isSMetric_finThreePartialSMetric :
    ¬ IsSMetric finThreePartialSMetric := by
  intro hS
  have h0 := hS.self 0
  rw [finThreePartialSMetric_self] at h0
  norm_num at h0

end Witnesses

end PaperLib.SMetric
