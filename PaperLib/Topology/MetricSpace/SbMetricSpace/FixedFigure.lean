module

public import PaperLib.Topology.FixedPoint.FixedCircle
public import PaperLib.Topology.MetricSpace.SbMetricSpace.Basic

import Mathlib.Tactic

/-!
# Geometric Figures, Fixed-Point Radius, and Jleli–Samet Functions on $S_b$-Metric Spaces

Building on `PaperLib.Topology.MetricSpace.SbMetricSpace.Basic` and
`PaperLib.Topology.FixedPoint.FixedCircle`, this module develops geometric figures, fixed-figure
invariance, the minimal non-fixed displacement radius, metric bridges, and Jleli–Samet auxiliary
functions on $S$-metric and $S_b$-metric spaces:

1. **Geometric figures (`PaperLib.SbMetric.circle`, `PaperLib.SbMetric.disc`,
   `PaperLib.SbMetric.ellipse`, `PaperLib.SbMetric.hyperbola`, `PaperLib.SbMetric.cassiniCurve`,
   `PaperLib.SbMetric.apolloniusCircle`)**: diagonal definitions in terms of $S(x, x, x_i)$,
   complete membership and boundary APIs under `PaperLib.SbMetric.IsSbMetric` (negative radii,
   radius zero, coinciding foci, and explicit zero-guarding on Apollonius circles).
2. **Fixed figures and displacement radius (`PaperLib.SbMetric.IsFixedFigure`,
   `PaperLib.SbMetric.fixedRadius`)**: pointwise fixedness of arbitrary subsets $F \subseteq X$,
   characterization via `Function.fixedPoints`, monotonicity, and the infimal non-fixed diagonal
   displacement radius `PaperLib.SbMetric.fixedRadius`.
3. **Bridges with pseudometric fixed-circle theory**: under `PaperLib.SbMetric.ofBMetric dist`,
   circles and discs of radius $2 r$ agree with `Metric.sphere` and `Metric.closedBall`,
   `PaperLib.SbMetric.IsFixedFigure` recovers `Function.IsFixedCircle` and `Function.IsFixedDisc`,
   and `PaperLib.SbMetric.fixedRadius` equals `2 * fixedCircleRadius`.
4. **Jleli–Samet functions (`PaperLib.SbMetric.IsJleliSametFunction`)**: auxiliary control
   functions $\varphi : (0, \infty) \to (1, \infty)$ that are monotone on $(0, \infty)$, their
   order, sub-unit power decay, and congruence API, together with positive and negative witnesses.

## Main definitions

- `PaperLib.SbMetric.circle`, `PaperLib.SbMetric.disc`, `PaperLib.SbMetric.ellipse`,
  `PaperLib.SbMetric.hyperbola`, `PaperLib.SbMetric.cassiniCurve`,
  `PaperLib.SbMetric.apolloniusCircle`: geometric figures in $S$- and $S_b$-metric spaces.
- `PaperLib.SbMetric.IsFixedFigure`, `PaperLib.SbMetric.fixedRadius`: fixed-figure invariance and
  minimal non-fixed diagonal displacement radius.
- `PaperLib.SbMetric.IsJleliSametFunction`: Jleli–Samet auxiliary control functions on
  $(0, \infty)$.

## Main results

- `PaperLib.SbMetric.isFixedFigure_iff_subset_fixedPoints`,
  `PaperLib.SbMetric.IsSbMetric.fixedRadius_nonneg`, `PaperLib.SbMetric.fixedRadius_le_of_ne`,
  `PaperLib.SbMetric.apply_eq_of_lt_fixedRadius`: fixed-figure and displacement-radius API.
- `PaperLib.SbMetric.circle_ofBMetric_dist_eq_sphere`,
  `PaperLib.SbMetric.disc_ofBMetric_dist_eq_closedBall`,
  `PaperLib.SbMetric.isFixedFigure_circle_ofBMetric_dist_iff`,
  `PaperLib.SbMetric.isFixedFigure_disc_ofBMetric_dist_iff`,
  `PaperLib.SbMetric.fixedRadius_ofBMetric_dist`: bridges with pseudometric fixed-circle theory.
- `PaperLib.SbMetric.IsJleliSametFunction.rpow_lt_self`,
  `PaperLib.SbMetric.isJleliSametFunction_add_one`, `PaperLib.SbMetric.isJleliSametFunction_exp`,
  `PaperLib.SbMetric.not_isJleliSametFunction_id`,
  `PaperLib.SbMetric.not_isJleliSametFunction_const_one`: Jleli–Samet contraction inequality and
  witnesses.

## References

- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, New York, 2003,
  doi:10.1007/978-0-387-21593-8.
- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  ISBN:0-13-181629-2.
- N. Y. Özgür and N. Taş, *Some fixed-circle theorems on metric spaces*, Bull. Malays. Math. Sci.
  Soc. 42 (2019), 1433–1449 (online 2017), doi:10.1007/s40840-017-0555-z.
- N. Mlaiki, U. Çelik, N. Taş, N. Y. Özgür, and A. Mukheimer, *Wardowski type contractions and
  the fixed-circle problem on $S$-metric spaces*, J. Math. (2018), doi:10.1155/2018/9127486.
- M. Jleli and B. Samet, *A new generalization of the Banach contraction principle*, J. Inequal.
  Appl. (2014), 2014:38, doi:10.1186/1029-242x-2014-38.
* Hülya Aytimur, Nihal Taş, *A Geometric Interpretation to Fixed-Point Theory on $S_{b}$-Metric
  Spaces*, arXiv:2108.03516 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SbMetric

/-! ### Geometric Figures and Fixed Figures -/

section Figures

variable {X : Type*}

/-- The circle $C_{x_0, r}^S = \{x \in X \mid S(x, x, x_0) = r\}$ centered at $x_0$ of radius $r$
with respect to $S : X^3 \to \mathbb{R}$. -/
@[expose]
def circle (S : X → X → X → ℝ) (x₀ : X) (r : ℝ) : Set X :=
  {x | S x x x₀ = r}

/-- Definitional unfolding of `PaperLib.SbMetric.circle`. -/
lemma circle_def (S : X → X → X → ℝ) (x₀ : X) (r : ℝ) :
    circle S x₀ r = {x | S x x x₀ = r} := rfl

/-- Membership characterization of `PaperLib.SbMetric.circle`. -/
@[simp, grind =]
lemma mem_circle_iff {S : X → X → X → ℝ} {x₀ x : X} {r : ℝ} :
    x ∈ circle S x₀ r ↔ S x x x₀ = r := Iff.rfl

/-- The closed disc $D_{x_0, r}^S = \{x \in X \mid S(x, x, x_0) \le r\}$ centered at $x_0$ of radius
$r$ with respect to $S : X^3 \to \mathbb{R}$. -/
@[expose]
def disc (S : X → X → X → ℝ) (x₀ : X) (r : ℝ) : Set X :=
  {x | S x x x₀ ≤ r}

/-- Definitional unfolding of `PaperLib.SbMetric.disc`. -/
lemma disc_def (S : X → X → X → ℝ) (x₀ : X) (r : ℝ) :
    disc S x₀ r = {x | S x x x₀ ≤ r} := rfl

/-- Membership characterization of `PaperLib.SbMetric.disc`. -/
@[simp, grind =]
lemma mem_disc_iff {S : X → X → X → ℝ} {x₀ x : X} {r : ℝ} :
    x ∈ disc S x₀ r ↔ S x x x₀ ≤ r := Iff.rfl

/-- The ellipse $E_r^S(x_1, x_2) = \{x \in X \mid S(x, x, x_1) + S(x, x, x_2) = r\}$ with foci
$x_1, x_2$ and parameter $r$. -/
@[expose]
def ellipse (S : X → X → X → ℝ) (x₁ x₂ : X) (r : ℝ) : Set X :=
  {x | S x x x₁ + S x x x₂ = r}

/-- Definitional unfolding of `PaperLib.SbMetric.ellipse`. -/
lemma ellipse_def (S : X → X → X → ℝ) (x₁ x₂ : X) (r : ℝ) :
    ellipse S x₁ x₂ r = {x | S x x x₁ + S x x x₂ = r} := rfl

/-- Membership characterization of `PaperLib.SbMetric.ellipse`. -/
@[simp, grind =]
lemma mem_ellipse_iff {S : X → X → X → ℝ} {x₁ x₂ x : X} {r : ℝ} :
    x ∈ ellipse S x₁ x₂ r ↔ S x x x₁ + S x x x₂ = r := Iff.rfl

/-- The hyperbola $H_r^S(x_1, x_2) = \{x \in X \mid |S(x, x, x_1) - S(x, x, x_2)| = r\}$ with foci
$x_1, x_2$ and parameter $r$. -/
@[expose]
def hyperbola (S : X → X → X → ℝ) (x₁ x₂ : X) (r : ℝ) : Set X :=
  {x | |S x x x₁ - S x x x₂| = r}

/-- Definitional unfolding of `PaperLib.SbMetric.hyperbola`. -/
lemma hyperbola_def (S : X → X → X → ℝ) (x₁ x₂ : X) (r : ℝ) :
    hyperbola S x₁ x₂ r = {x | |S x x x₁ - S x x x₂| = r} := rfl

/-- Membership characterization of `PaperLib.SbMetric.hyperbola`. -/
@[simp, grind =]
lemma mem_hyperbola_iff {S : X → X → X → ℝ} {x₁ x₂ x : X} {r : ℝ} :
    x ∈ hyperbola S x₁ x₂ r ↔ |S x x x₁ - S x x x₂| = r := Iff.rfl

/-- The Cassini curve $C_r^S(x_1, x_2) = \{x \in X \mid S(x, x, x_1) S(x, x, x_2) = r\}$ with foci
$x_1, x_2$ and parameter $r$. -/
@[expose]
def cassiniCurve (S : X → X → X → ℝ) (x₁ x₂ : X) (r : ℝ) : Set X :=
  {x | S x x x₁ * S x x x₂ = r}

/-- Definitional unfolding of `PaperLib.SbMetric.cassiniCurve`. -/
lemma cassiniCurve_def (S : X → X → X → ℝ) (x₁ x₂ : X) (r : ℝ) :
    cassiniCurve S x₁ x₂ r = {x | S x x x₁ * S x x x₂ = r} := rfl

/-- Membership characterization of `PaperLib.SbMetric.cassiniCurve`. -/
@[simp, grind =]
lemma mem_cassiniCurve_iff {S : X → X → X → ℝ} {x₁ x₂ x : X} {r : ℝ} :
    x ∈ cassiniCurve S x₁ x₂ r ↔ S x x x₁ * S x x x₂ = r := Iff.rfl

/-- The Apollonius circle
$A_r^S(x_1, x_2) = \{x \in X \mid x \ne x_2 \land S(x, x, x_1) / S(x, x, x_2) = r\}$ with foci
$x_1, x_2$ and ratio $r$. The guard $x \ne x_2$ excludes totalized division by zero at $x = x_2$. -/
@[expose]
def apolloniusCircle (S : X → X → X → ℝ) (x₁ x₂ : X) (r : ℝ) : Set X :=
  {x | x ≠ x₂ ∧ S x x x₁ / S x x x₂ = r}

/-- Definitional unfolding of `PaperLib.SbMetric.apolloniusCircle`. -/
lemma apolloniusCircle_def (S : X → X → X → ℝ) (x₁ x₂ : X) (r : ℝ) :
    apolloniusCircle S x₁ x₂ r = {x | x ≠ x₂ ∧ S x x x₁ / S x x x₂ = r} := rfl

/-- Membership characterization of `PaperLib.SbMetric.apolloniusCircle`. -/
@[simp, grind =]
lemma mem_apolloniusCircle_iff {S : X → X → X → ℝ} {x₁ x₂ x : X} {r : ℝ} :
    x ∈ apolloniusCircle S x₁ x₂ r ↔ x ≠ x₂ ∧ S x x x₁ / S x x x₂ = r := Iff.rfl

/-- A subset $F \subseteq X$ is a *fixed figure* of $f : X \to X$ if $f(x) = x$ for every
$x \in F$. -/
@[expose]
def IsFixedFigure (f : X → X) (F : Set X) : Prop :=
  ∀ x ∈ F, f x = x

/-- Definitional unfolding of `PaperLib.SbMetric.IsFixedFigure`. -/
lemma isFixedFigure_def (f : X → X) (F : Set X) :
    IsFixedFigure f F = (∀ x ∈ F, f x = x) := rfl

/-- Membership characterization of `PaperLib.SbMetric.IsFixedFigure`. -/
@[grind =]
lemma isFixedFigure_iff {f : X → X} {F : Set X} :
    IsFixedFigure f F ↔ ∀ x ∈ F, f x = x := Iff.rfl

/-- `IsFixedFigure f F` holds if and only if $F \subseteq \mathrm{Fix}(f)$. -/
theorem isFixedFigure_iff_subset_fixedPoints {f : X → X} {F : Set X} :
    IsFixedFigure f F ↔ F ⊆ Function.fixedPoints f :=
  ⟨fun h _ hx ↦ h _ hx, fun h _ hx ↦ h hx⟩

/-- Applying a fixed-figure condition at a point of the figure. -/
lemma IsFixedFigure.apply_eq {f : X → X} {F : Set X} (h : IsFixedFigure f F) {x : X}
    (hx : x ∈ F) : f x = x :=
  h x hx

/-- Anti-monotonicity of `PaperLib.SbMetric.IsFixedFigure` in the figure set: every subset of a
fixed figure is a fixed figure. -/
lemma IsFixedFigure.mono {f : X → X} {F G : Set X} (h : IsFixedFigure f G) (hFG : F ⊆ G) :
    IsFixedFigure f F :=
  fun x hx ↦ h x (hFG hx)

/-- The empty set is a fixed figure of every self-map. -/
lemma isFixedFigure_empty (f : X → X) : IsFixedFigure f ∅ :=
  fun _ hx ↦ False.elim hx

/-- Every subset of $X$ is a fixed figure of the identity map. -/
lemma isFixedFigure_id (F : Set X) : IsFixedFigure (id : X → X) F :=
  fun _ _ ↦ rfl

end Figures

/-! ### Geometric Containment and Boundary Cases -/

section FigureProperties

variable {X : Type*}

/-- Every circle is contained in the closed disc of the same center and radius. -/
lemma circle_subset_disc {S : X → X → X → ℝ} {x₀ : X} {r : ℝ} :
    circle S x₀ r ⊆ disc S x₀ r :=
  fun _ hx ↦ hx.le

/-- Closed discs are monotone with respect to the radius. -/
lemma disc_mono {S : X → X → X → ℝ} {x₀ : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    disc S x₀ r₁ ⊆ disc S x₀ r₂ :=
  fun _ hx ↦ hx.trans hr

/-- Every closed disc of nonnegative radius in an $S_b$-metric space contains its center. -/
lemma mem_disc_self {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₀ : X) {r : ℝ}
    (hr : 0 ≤ r) : x₀ ∈ disc S x₀ r := by
  simpa [mem_disc_iff, hS.self x₀] using hr

/-- In an $S_b$-metric space, every circle of negative radius is empty. -/
lemma circle_of_neg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₀ : X) {r : ℝ}
    (hr : r < 0) : circle S x₀ r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hr.not_ge (hx ▸ hS.nonneg x x x₀)

/-- In an $S_b$-metric space, every closed disc of negative radius is empty. -/
lemma disc_of_neg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₀ : X) {r : ℝ}
    (hr : r < 0) : disc S x₀ r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hr.not_ge ((hS.nonneg x x x₀).trans hx)

/-- In an $S_b$-metric space, the closed disc of radius $0$ centered at $x_0$ is $\{x_0\}$. -/
theorem disc_zero_eq_singleton {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₀ : X) :
    disc S x₀ 0 = {x₀} := by
  ext x
  simp only [mem_disc_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have h0 : S x x x₀ = 0 := le_antisymm hx (hS.nonneg x x x₀)
    exact (hS.eq_zero_iff.mp h0).2
  · rintro rfl
    rw [hS.self]

/-- In an $S_b$-metric space, the circle of radius $0$ centered at $x_0$ is $\{x_0\}$. -/
theorem circle_zero_eq_singleton {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₀ : X) :
    circle S x₀ 0 = {x₀} :=
  Set.Subset.antisymm ((circle_subset_disc).trans (disc_zero_eq_singleton hS x₀).subset)
    (Set.singleton_subset_iff.mpr (hS.self x₀))

/-- In an $S_b$-metric space, every ellipse of negative parameter is empty. -/
lemma ellipse_of_neg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₁ x₂ : X) {r : ℝ}
    (hr : r < 0) : ellipse S x₁ x₂ r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hr.not_ge (hx ▸ add_nonneg (hS.nonneg x x x₁) (hS.nonneg x x x₂))

/-- In an $S_b$-metric space, the degenerate ellipse of parameter $0$ is contained in
$\{x_1, x_2\}$. -/
theorem ellipse_zero_subset {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₁ x₂ : X) :
    ellipse S x₁ x₂ 0 ⊆ {x₁, x₂} := by
  intro x hx
  rw [mem_ellipse_iff] at hx
  have hsum := (add_eq_zero_iff_of_nonneg (hS.nonneg x x x₁) (hS.nonneg x x x₂)).mp hx
  exact Or.inl (hS.eq_zero_iff.mp hsum.1).2

/-- In an $S_b$-metric space, the parameter-$0$ ellipse with distinct foci is empty. -/
theorem ellipse_zero_eq_empty_of_ne {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) : ellipse S x₁ x₂ 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rw [mem_ellipse_iff] at hx
  have hsum := (add_eq_zero_iff_of_nonneg (hS.nonneg x x x₁) (hS.nonneg x x x₂)).mp hx
  exact hne ((hS.eq_zero_iff.mp hsum.1).2.symm.trans (hS.eq_zero_iff.mp hsum.2).2)

/-- In an $S_b$-metric space, the parameter-$0$ ellipse with coinciding focus $x_0$ is
$\{x_0\}$. -/
theorem ellipse_zero_eq_singleton {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₀ : X) :
    ellipse S x₀ x₀ 0 = {x₀} := by
  ext x
  simp only [mem_ellipse_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hsum := (add_eq_zero_iff_of_nonneg (hS.nonneg x x x₀) (hS.nonneg x x x₀)).mp hx
    exact (hS.eq_zero_iff.mp hsum.1).2
  · rintro rfl
    simp [hS.self]

/-- In an $S_b$-metric space, if $x_1 = x_2$, then the parameter-$0$ ellipse is $\{x_1\}$. -/
theorem ellipse_zero_eq_singleton_of_eq {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {x₁ x₂ : X} (h : x₁ = x₂) : ellipse S x₁ x₂ 0 = {x₁} :=
  h ▸ ellipse_zero_eq_singleton hS x₁

/-- Every hyperbola of negative parameter is empty. -/
lemma hyperbola_of_neg (S : X → X → X → ℝ) (x₁ x₂ : X) {r : ℝ} (hr : r < 0) :
    hyperbola S x₁ x₂ r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
    hr.not_ge (hx ▸ abs_nonneg _)

/-- A point lies in the self-focal hyperbola `hyperbola S x₁ x₁ r` if and only if $r = 0$. -/
lemma mem_hyperbola_self_iff {S : X → X → X → ℝ} {x₁ x : X} {r : ℝ} :
    x ∈ hyperbola S x₁ x₁ r ↔ r = 0 := by
  simp [mem_hyperbola_iff, eq_comm]

/-- The self-focal hyperbola of parameter $0$ is the whole space. -/
lemma hyperbola_self_zero (S : X → X → X → ℝ) (x₁ : X) :
    hyperbola S x₁ x₁ 0 = Set.univ := by
  ext x
  simp

/-- The self-focal hyperbola of nonzero parameter is empty. -/
lemma hyperbola_self_eq_empty_of_ne_zero (S : X → X → X → ℝ) (x₁ : X) {r : ℝ} (hr : r ≠ 0) :
    hyperbola S x₁ x₁ r = ∅ := by
  ext x
  simp [hr.symm]

/-- The self-focal hyperbola of strictly positive parameter is empty. -/
lemma hyperbola_self_eq_empty_of_pos (S : X → X → X → ℝ) (x₁ : X) {r : ℝ} (hr : 0 < r) :
    hyperbola S x₁ x₁ r = ∅ :=
  hyperbola_self_eq_empty_of_ne_zero S x₁ hr.ne'

/-- Complete characterization of the self-focal hyperbola `hyperbola S x₁ x₁ r`: it equals
`Set.univ` when $r = 0$ and `∅` otherwise. -/
theorem hyperbola_self (S : X → X → X → ℝ) (x₁ : X) (r : ℝ) :
    hyperbola S x₁ x₁ r = @ite (Set X) (r = 0) (Classical.propDecidable _) Set.univ ∅ := by
  classical
  by_cases hr : r = 0
  · subst hr
    simp [hyperbola_self_zero]
  · simp [hyperbola_self_eq_empty_of_ne_zero S x₁ hr, hr]

/-- In an $S_b$-metric space, every Cassini curve of negative parameter is empty. -/
lemma cassiniCurve_of_neg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₁ x₂ : X) {r : ℝ}
    (hr : r < 0) : cassiniCurve S x₁ x₂ r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hr.not_ge (hx ▸ mul_nonneg (hS.nonneg x x x₁) (hS.nonneg x x x₂))

/-- In an $S_b$-metric space, the Cassini curve of parameter $0$ is the pair $\{x_1, x_2\}$. -/
theorem cassiniCurve_zero_eq_pair {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : cassiniCurve S x₁ x₂ 0 = {x₁, x₂} := by
  ext x
  simp only [mem_cassiniCurve_iff, mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (hS.eq_zero_iff.mp h).2
    · exact Or.inr (hS.eq_zero_iff.mp h).2
  · rintro (rfl | rfl)
    · exact Or.inl (hS.self x)
    · exact Or.inr (hS.self x)

/-- In an $S_b$-metric space, every Apollonius circle of negative ratio is empty. -/
lemma apolloniusCircle_of_neg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (x₁ x₂ : X)
    {r : ℝ} (hr : r < 0) : apolloniusCircle S x₁ x₂ r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hr.not_ge (hx.2 ▸ div_nonneg (hS.nonneg x x x₁) (hS.nonneg x x x₂))

/-- In an $S_b$-metric space, the ratio-$0$ Apollonius circle `apolloniusCircle S x₁ x₂ 0` is
contained in $\{x_1\}$. -/
theorem apolloniusCircle_zero_subset {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (x₁ x₂ : X) : apolloniusCircle S x₁ x₂ 0 ⊆ {x₁} := by
  intro x ⟨hxne, hdiv⟩
  have hden : S x x x₂ ≠ 0 := (hS.pos_diag_of_ne hxne).ne'
  have hnum : S x x x₁ = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hden
  exact (hS.eq_zero_iff.mp hnum).2

/-- In an $S_b$-metric space, if $x_1 = x_2$, then the ratio-$0$ Apollonius circle is empty. -/
theorem apolloniusCircle_zero_eq_empty_of_eq {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {x₁ x₂ : X} (h : x₁ = x₂) : apolloniusCircle S x₁ x₂ 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hx1 : x = x₁ := apolloniusCircle_zero_subset hS x₁ x₂ hx
  exact hx.1 (hx1.trans h)

/-- In an $S_b$-metric space, if $x_1 \ne x_2$, then the ratio-$0$ Apollonius circle is
$\{x_1\}$. -/
theorem apolloniusCircle_zero_eq_singleton_of_ne {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) : apolloniusCircle S x₁ x₂ 0 = {x₁} := by
  refine Set.Subset.antisymm (apolloniusCircle_zero_subset hS x₁ x₂) ?_
  rintro x rfl
  refine ⟨hne, ?_⟩
  simp [hS.self]

/-- In an $S_b$-metric space, $x$ lies on the Apollonius circle `apolloniusCircle S x₁ x₂ r` if
and only if $x \ne x_2$ and $S(x, x, x_1) = r S(x, x, x_2)$. -/
theorem mem_apolloniusCircle_iff_eq_mul {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {x₁ x₂ x : X} {r : ℝ} :
    x ∈ apolloniusCircle S x₁ x₂ r ↔ x ≠ x₂ ∧ S x x x₁ = r * S x x x₂ := by
  rw [mem_apolloniusCircle_iff]
  refine and_congr_right fun hx ↦ ?_
  have hden : S x x x₂ ≠ 0 := (hS.pos_diag_of_ne hx).ne'
  exact div_eq_iff hden

/-- In an $S_b$-metric space with distinct foci $x_1 \ne x_2$, the unit-ratio Apollonius circle
coincides with the parameter-$0$ hyperbola $H_0^S(x_1, x_2)$. -/
theorem apolloniusCircle_one_eq_hyperbola_zero {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) : apolloniusCircle S x₁ x₂ 1 = hyperbola S x₁ x₂ 0 := by
  ext x
  rw [mem_apolloniusCircle_iff_eq_mul hS, mem_hyperbola_iff, abs_eq_zero, one_mul]
  constructor
  · rintro ⟨_, heq⟩
    exact sub_eq_zero.mpr heq
  · intro heq
    have heq' : S x x x₁ = S x x x₂ := sub_eq_zero.mp heq
    refine ⟨?_, heq'⟩
    rintro rfl
    rw [hS.self x] at heq'
    exact hne (hS.eq_zero_iff.mp heq').2.symm

/-- Every fixed closed disc fixes its boundary circle. -/
lemma IsFixedFigure.circle_of_disc {S : X → X → X → ℝ} {f : X → X} {x₀ : X} {r : ℝ}
    (h : IsFixedFigure f (disc S x₀ r)) : IsFixedFigure f (circle S x₀ r) :=
  h.mono circle_subset_disc

/-- In an $S_b$-metric space, every fixed disc of nonnegative radius fixes its center. -/
lemma IsFixedFigure.apply_center_of_disc {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {f : X → X} {x₀ : X} {r : ℝ} (h : IsFixedFigure f (disc S x₀ r)) (hr : 0 ≤ r) :
    f x₀ = x₀ :=
  h.apply_eq (mem_disc_self hS x₀ hr)

/-- In an $S_b$-metric space, every negative-radius circle is vacuously a fixed figure. -/
lemma isFixedFigure_circle_of_neg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (f : X → X) (x₀ : X) {r : ℝ} (hr : r < 0) : IsFixedFigure f (circle S x₀ r) := by
  rw [circle_of_neg hS x₀ hr]
  exact isFixedFigure_empty f

/-- In an $S_b$-metric space, every negative-radius closed disc is vacuously a fixed figure. -/
lemma isFixedFigure_disc_of_neg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (f : X → X) (x₀ : X) {r : ℝ} (hr : r < 0) : IsFixedFigure f (disc S x₀ r) := by
  rw [disc_of_neg hS x₀ hr]
  exact isFixedFigure_empty f

/-- In an $S_b$-metric space, fixing the radius-$0$ circle at $x_0$ is equivalent to
$f(x_0) = x_0$. -/
theorem isFixedFigure_circle_zero_iff {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (f : X → X) (x₀ : X) : IsFixedFigure f (circle S x₀ 0) ↔ f x₀ = x₀ := by
  rw [circle_zero_eq_singleton hS x₀, isFixedFigure_iff]
  simp

/-- In an $S_b$-metric space, fixing the radius-$0$ disc at $x_0$ is equivalent to
$f(x_0) = x_0$. -/
theorem isFixedFigure_disc_zero_iff {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (f : X → X) (x₀ : X) : IsFixedFigure f (disc S x₀ 0) ↔ f x₀ = x₀ := by
  rw [disc_zero_eq_singleton hS x₀, isFixedFigure_iff]
  simp

end FigureProperties

/-! ### Minimal Non-Fixed Displacement Radius -/

section FixedRadius

variable {X : Type*}

/-- The minimal non-fixed diagonal displacement radius
$r_S(f) = \inf \{S(x, x, f(x)) \mid f(x) \ne x\}$ (defaulting to $0$ via `Real.sInf ∅` when $f$
fixes every point of $X$). -/
@[expose]
noncomputable def fixedRadius (S : X → X → X → ℝ) (f : X → X) : ℝ :=
  sInf ((fun x ↦ S x x (f x)) '' {x | f x ≠ x})

/-- Definitional unfolding of `PaperLib.SbMetric.fixedRadius`. -/
lemma fixedRadius_def (S : X → X → X → ℝ) (f : X → X) :
    fixedRadius S f = sInf ((fun x ↦ S x x (f x)) '' {x | f x ≠ x}) := rfl

/-- Under an $S_b$-metric, the image of non-fixed diagonal displacements is bounded below by $0$. -/
lemma IsSbMetric.bddBelow_image_diag_ne {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (f : X → X) : BddBelow ((fun x ↦ S x x (f x)) '' {x | f x ≠ x}) :=
  ⟨0, fun _ ⟨x, _, hy⟩ ↦ hy ▸ hS.nonneg x x (f x)⟩

/-- In any $S_b$-metric space, `PaperLib.SbMetric.fixedRadius S f` is nonnegative. -/
lemma IsSbMetric.fixedRadius_nonneg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (f : X → X) : 0 ≤ fixedRadius S f :=
  Real.sInf_nonneg fun _ ⟨x, _, hy⟩ ↦ hy ▸ hS.nonneg x x (f x)

/-- Any non-fixed point $x$ bounds `PaperLib.SbMetric.fixedRadius S f` above by
$S(x, x, f(x))$. -/
lemma fixedRadius_le_of_ne {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) {f : X → X}
    {x : X} (hx : f x ≠ x) : fixedRadius S f ≤ S x x (f x) :=
  csInf_le (hS.bddBelow_image_diag_ne f) ⟨x, hx, rfl⟩

/-- If $f$ fixes every point of $X$, then `PaperLib.SbMetric.fixedRadius S f = 0`. -/
lemma fixedRadius_eq_zero_of_all_fixed (S : X → X → X → ℝ) {f : X → X} (h : ∀ x, f x = x) :
    fixedRadius S f = 0 := by
  have hempty : {x : X | f x ≠ x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (h x)
  rw [fixedRadius_def, hempty, Set.image_empty, Real.sInf_empty]

/-- For every ternary function $S$, `PaperLib.SbMetric.fixedRadius S id = 0`. -/
@[simp]
lemma fixedRadius_id (S : X → X → X → ℝ) : fixedRadius S (id : X → X) = 0 :=
  fixedRadius_eq_zero_of_all_fixed S fun _ ↦ rfl

/-- Any point with $S(x, x, f(x)) < \mathrm{fixedRadius}\,S\,f$ is fixed by $f$. -/
lemma apply_eq_of_lt_fixedRadius {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) {f : X → X}
    {x : X} (hlt : S x x (f x) < fixedRadius S f) : f x = x := by
  by_contra hne
  exact (fixedRadius_le_of_ne hS hne).not_gt hlt

/-- Lower-bound characterization of `PaperLib.SbMetric.fixedRadius S f` when $f$ has at least one
non-fixed point. -/
lemma le_fixedRadius_iff_of_exists_ne {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {f : X → X} (hne : ∃ x, f x ≠ x) {c : ℝ} :
    c ≤ fixedRadius S f ↔ ∀ x, f x ≠ x → c ≤ S x x (f x) := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [fixedRadius_def, le_csInf_iff (hS.bddBelow_image_diag_ne f)
    ⟨S x₀ x₀ (f x₀), x₀, hx₀, rfl⟩]
  exact ⟨fun h x hx ↦ h (S x x (f x)) ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ ↦ hy ▸ h x hx⟩

/-- If $a \in X$ is the unique point not fixed by $f$, then
`PaperLib.SbMetric.fixedRadius S f = S a a (f a)`. -/
lemma fixedRadius_eq_of_unique_ne (S : X → X → X → ℝ) {f : X → X} {a : X} (ha : f a ≠ a)
    (huniq : ∀ x, x ≠ a → f x = x) : fixedRadius S f = S a a (f a) := by
  have hset : {x : X | f x ≠ x} = {a} := Set.ext fun x ↦
    ⟨fun hx ↦ by_contra fun hne ↦ hx (huniq x hne), fun hx ↦ hx.symm ▸ ha⟩
  rw [fixedRadius_def, hset, Set.image_singleton, csInf_singleton]

end FixedRadius

/-! ### Bridges with Pseudometric Fixed Circles and Fixed Discs -/

section MetricBridges

variable {X : Type*} [PseudoMetricSpace X]

/-- Under `PaperLib.SbMetric.ofBMetric dist`, the $S$-circle of radius $2 r$ equals
`Metric.sphere x₀ r`. -/
theorem circle_ofBMetric_dist_eq_sphere (x₀ : X) (r : ℝ) :
    circle (ofBMetric (dist : X → X → ℝ)) x₀ (2 * r) = Metric.sphere x₀ r := by
  ext x
  simp only [mem_circle_iff, ofBMetric_diag, Metric.mem_sphere]
  exact mul_right_inj' (by norm_num)

/-- Under `PaperLib.SbMetric.ofBMetric dist`, the $S$-disc of radius $2 r$ equals
`Metric.closedBall x₀ r`. -/
theorem disc_ofBMetric_dist_eq_closedBall (x₀ : X) (r : ℝ) :
    disc (ofBMetric (dist : X → X → ℝ)) x₀ (2 * r) = Metric.closedBall x₀ r := by
  ext x
  simp only [mem_disc_iff, ofBMetric_diag, Metric.mem_closedBall]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Fixing `PaperLib.SbMetric.circle (ofBMetric dist) x₀ (2 * r)` is equivalent to
`Function.IsFixedCircle f x₀ r`. -/
theorem isFixedFigure_circle_ofBMetric_dist_iff (f : X → X) (x₀ : X) (r : ℝ) :
    IsFixedFigure f (circle (ofBMetric (dist : X → X → ℝ)) x₀ (2 * r)) ↔
      Function.IsFixedCircle f x₀ r := by
  rw [circle_ofBMetric_dist_eq_sphere, isFixedFigure_iff, Function.isFixedCircle_iff]

/-- Fixing `PaperLib.SbMetric.disc (ofBMetric dist) x₀ (2 * r)` is equivalent to
`Function.IsFixedDisc f x₀ r`. -/
theorem isFixedFigure_disc_ofBMetric_dist_iff (f : X → X) (x₀ : X) (r : ℝ) :
    IsFixedFigure f (disc (ofBMetric (dist : X → X → ℝ)) x₀ (2 * r)) ↔
      Function.IsFixedDisc f x₀ r := by
  rw [disc_ofBMetric_dist_eq_closedBall, isFixedFigure_iff, Function.isFixedDisc_iff]

/-- Under `PaperLib.SbMetric.ofBMetric dist`, `PaperLib.SbMetric.fixedRadius` equals twice
`fixedCircleRadius`. -/
theorem fixedRadius_ofBMetric_dist (f : X → X) :
    fixedRadius (ofBMetric (dist : X → X → ℝ)) f = 2 * fixedCircleRadius f := by
  by_cases hne : ∃ x, f x ≠ x
  · obtain ⟨x₀, hx₀⟩ := hne
    have hbS : BddBelow ((fun x ↦ ofBMetric (dist : X → X → ℝ) x x (f x)) '' {x | f x ≠ x}) :=
      ⟨0, fun _ ⟨x, _, hy⟩ ↦ by rw [← hy]; dsimp only; rw [ofBMetric_diag]; positivity⟩
    have hneS : ((fun x ↦ ofBMetric (dist : X → X → ℝ) x x (f x)) '' {x | f x ≠ x}).Nonempty :=
      ⟨ofBMetric dist x₀ x₀ (f x₀), x₀, hx₀, rfl⟩
    have hneD : ((fun x ↦ dist x (f x)) '' {x | f x ≠ x}).Nonempty :=
      ⟨dist x₀ (f x₀), x₀, hx₀, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [fixedCircleRadius_def]
      have hdiv : fixedRadius (ofBMetric (dist : X → X → ℝ)) f / 2 ≤
          sInf ((fun x ↦ dist x (f x)) '' {x | f x ≠ x}) := by
        rw [le_csInf_iff (bddBelow_image_dist_ne f) hneD]
        rintro _ ⟨x, hx, rfl⟩
        have hle : fixedRadius (ofBMetric (dist : X → X → ℝ)) f ≤ 2 * dist x (f x) := by
          rw [fixedRadius_def]
          exact csInf_le hbS ⟨x, hx, by dsimp only; rw [ofBMetric_diag]⟩
        linarith
      linarith
    · rw [fixedRadius_def, le_csInf_iff hbS hneS]
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [ofBMetric_diag]
      linarith [fixedCircleRadius_le_dist_of_ne hx]
  · push Not at hne
    rw [fixedRadius_eq_zero_of_all_fixed _ hne, fixedCircleRadius_eq_zero_of_all_fixed hne,
      mul_zero]

end MetricBridges

/-! ### Jleli–Samet Auxiliary Functions -/

section JleliSamet

open Set

variable {φ : ℝ → ℝ}

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *Jleli–Samet auxiliary function* if it
maps $(0, \infty)$ into $(1, \infty)$ and is monotone nondecreasing on $(0, \infty)$. -/
@[expose]
def IsJleliSametFunction (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ioi 0) (Ioi 1) ∧ MonotoneOn φ (Ioi 0)

/-- Definitional unfolding of `PaperLib.SbMetric.IsJleliSametFunction`. -/
lemma isJleliSametFunction_def (φ : ℝ → ℝ) :
    IsJleliSametFunction φ = (MapsTo φ (Ioi 0) (Ioi 1) ∧ MonotoneOn φ (Ioi 0)) := rfl

/-- Unfolding characterization of `PaperLib.SbMetric.IsJleliSametFunction`. -/
@[grind =]
lemma isJleliSametFunction_iff :
    IsJleliSametFunction φ ↔ MapsTo φ (Ioi 0) (Ioi 1) ∧ MonotoneOn φ (Ioi 0) := Iff.rfl

/-- Mapping property of a Jleli–Samet function from $(0, \infty)$ into $(1, \infty)$. -/
lemma IsJleliSametFunction.mapsTo (hφ : IsJleliSametFunction φ) :
    MapsTo φ (Ioi 0) (Ioi 1) :=
  hφ.1

/-- Monotonicity of a Jleli–Samet function on $(0, \infty)$. -/
lemma IsJleliSametFunction.monotoneOn (hφ : IsJleliSametFunction φ) :
    MonotoneOn φ (Ioi 0) :=
  hφ.2

/-- Every Jleli–Samet function satisfies $1 < \varphi(t)$ for all $t > 0$. -/
lemma IsJleliSametFunction.one_lt (hφ : IsJleliSametFunction φ) {t : ℝ} (ht : 0 < t) :
    1 < φ t :=
  hφ.1 ht

/-- Every Jleli–Samet function is strictly positive on $(0, \infty)$. -/
lemma IsJleliSametFunction.pos (hφ : IsJleliSametFunction φ) {t : ℝ} (ht : 0 < t) :
    0 < φ t :=
  zero_lt_one.trans (hφ.one_lt ht)

/-- Order preservation of a Jleli–Samet function on $(0, \infty)$. -/
lemma IsJleliSametFunction.le_of_le (hφ : IsJleliSametFunction φ) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) : φ s ≤ φ t :=
  hφ.2 hs (hs.trans_le hst) hst

/-- Sub-unit power contraction: for $t > 0$ and $\alpha \in (0, 1)$, every Jleli–Samet function
satisfies $\varphi(t)^\alpha < \varphi(t)$. -/
lemma IsJleliSametFunction.rpow_lt_self (hφ : IsJleliSametFunction φ) {t α : ℝ} (ht : 0 < t)
    (hα₀ : 0 < α) (hα₁ : α < 1) : φ t ^ α < φ t := by
  have h1 : 1 < φ t ^ α := Real.one_lt_rpow (hφ.one_lt ht) hα₀
  have hlt := Real.rpow_lt_rpow_of_exponent_lt h1 (one_lt_one_div hα₀ hα₁)
  rwa [Real.rpow_one, ← Real.rpow_mul (hφ.pos ht).le, mul_one_div_cancel hα₀.ne',
    Real.rpow_one] at hlt

/-- Congruence of `PaperLib.SbMetric.IsJleliSametFunction` under pointwise agreement on
$(0, \infty)$. -/
theorem IsJleliSametFunction.congr {φ₁ φ₂ : ℝ → ℝ} (hφ : IsJleliSametFunction φ₁)
    (heq : EqOn φ₁ φ₂ (Ioi 0)) : IsJleliSametFunction φ₂ := by
  refine ⟨fun t ht ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · rw [← heq ht]
    exact hφ.1 ht
  · rw [← heq ha, ← heq hb]
    exact hφ.2 ha hb hab

/-- Two functions agreeing pointwise on $(0, \infty)$ satisfy
`PaperLib.SbMetric.IsJleliSametFunction` simultaneously. -/
theorem isJleliSametFunction_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsJleliSametFunction φ₁ ↔ IsJleliSametFunction φ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- The shifted linear map $t \mapsto t + 1$ is a Jleli–Samet function. -/
theorem isJleliSametFunction_add_one : IsJleliSametFunction fun t : ℝ ↦ t + 1 := by
  refine ⟨fun t ht ↦ ?_, fun a _ b _ hab ↦ by linarith⟩
  change 1 < t + 1
  linarith [mem_Ioi.mp ht]

/-- The real exponential function `Real.exp` is a Jleli–Samet function. -/
theorem isJleliSametFunction_exp : IsJleliSametFunction Real.exp :=
  ⟨fun _ ht ↦ Real.one_lt_exp_iff.mpr ht, Real.exp_monotone.monotoneOn (Ioi 0)⟩

/-- The identity map on $\mathbb{R}$ is not a Jleli–Samet function (e.g. at $t = 1$). -/
theorem not_isJleliSametFunction_id : ¬ IsJleliSametFunction id := fun h ↦
  (lt_irrefl (1 : ℝ)) (h.one_lt (by norm_num : (0 : ℝ) < 1))

/-- The constant map $t \mapsto 1$ is not a Jleli–Samet function. -/
theorem not_isJleliSametFunction_const_one : ¬ IsJleliSametFunction (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun h ↦ (lt_irrefl (1 : ℝ)) (h.one_lt (by norm_num : (0 : ℝ) < 1))

/-- Non-vacuity witness: there exists a Jleli–Samet auxiliary function. -/
theorem exists_isJleliSametFunction : ∃ φ : ℝ → ℝ, IsJleliSametFunction φ :=
  ⟨Real.exp, isJleliSametFunction_exp⟩

/-- Non-tautology witness: there exists a real function failing
`PaperLib.SbMetric.IsJleliSametFunction`. -/
theorem exists_not_isJleliSametFunction : ∃ φ : ℝ → ℝ, ¬ IsJleliSametFunction φ :=
  ⟨id, not_isJleliSametFunction_id⟩

end JleliSamet

/-! ### Intended-Domain Fixed-Figure Witnesses -/

section Witnesses

/-- On $\mathbb{R}$ equipped with `ofBMetric dist`, `fCircleWitnessMap` has minimal non-fixed
displacement radius $2$. -/
theorem fixedRadius_ofBMetric_dist_fCircleWitnessMap :
    fixedRadius (ofBMetric (dist : ℝ → ℝ → ℝ)) fCircleWitnessMap = 2 := by
  rw [fixedRadius_ofBMetric_dist, fixedCircleRadius_fCircleWitnessMap]
  norm_num

/-- On $\mathbb{R}$ equipped with `ofBMetric dist`, `fCircleWitnessMap` fixes the disc of radius
$2$ centered at $0$. -/
theorem isFixedFigure_disc_ofBMetric_dist_fCircleWitnessMap :
    IsFixedFigure fCircleWitnessMap (disc (ofBMetric (dist : ℝ → ℝ → ℝ)) 0 2) := by
  rw [show (2 : ℝ) = 2 * 1 by norm_num, isFixedFigure_disc_ofBMetric_dist_iff]
  exact isFixedDisc_fCircleWitnessMap

/-- On $\mathbb{R}$ equipped with `ofBMetric dist`, `fCircleWitnessMap` fixes the circle of radius
$2$ centered at $0$. -/
theorem isFixedFigure_circle_ofBMetric_dist_fCircleWitnessMap :
    IsFixedFigure fCircleWitnessMap (circle (ofBMetric (dist : ℝ → ℝ → ℝ)) 0 2) :=
  isFixedFigure_disc_ofBMetric_dist_fCircleWitnessMap.circle_of_disc

/-- On the genuine $S_b$-metric space $(\mathbb{R}, \mathrm{realSqSbMetric})$ ($b = 3$, not an
$S$-metric), `fCircleWitnessMap` fixes the disc of radius $1$ centered at $0$. -/
theorem isFixedFigure_disc_realSqSbMetric_fCircleWitnessMap :
    IsFixedFigure fCircleWitnessMap (disc realSqSbMetric 0 1) := by
  intro x hx
  rw [mem_disc_iff, realSqSbMetric_apply] at hx
  have hsq : |x| ^ 2 ≤ 4 := by
    have hpow : (|x - x| + |x - 0| + |x - 0|) ^ 2 = 4 * |x| ^ 2 := by
      simp only [sub_self, abs_zero, sub_zero, zero_add]
      ring
    rw [hpow] at hx
    linarith
  have habs : |x| ≤ 2 := by nlinarith [abs_nonneg x]
  exact fCircleWitnessMap_of_abs_le habs

/-- On $(\mathbb{R}, \mathrm{realSqSbMetric})$, `fCircleWitnessMap` fixes the circle of radius
$1$ centered at $0$. -/
theorem isFixedFigure_circle_realSqSbMetric_fCircleWitnessMap :
    IsFixedFigure fCircleWitnessMap (circle realSqSbMetric 0 1) :=
  isFixedFigure_disc_realSqSbMetric_fCircleWitnessMap.circle_of_disc

end Witnesses

end PaperLib.SbMetric
