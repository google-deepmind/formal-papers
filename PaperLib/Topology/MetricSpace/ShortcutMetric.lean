/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# One-Point Shortcut Metric Spaces

Given a pseudometric space $(X, d)$ and a subset $\Omega \subseteq X$, the *one-point shortcut
extension* $\Omega^* = \Omega \sqcup \{\partial\}$ (`Metric.ShortcutSpace Ω`) adjoins a single
boundary point $\partial$ (`Metric.ShortcutSpace.boundary`) representing the complement
$X \setminus \Omega$, equipped with the *shortcut distance* `Metric.shortcutDist`:
$$
  \delta(x, y) := \min\bigl(d(x, y),\;
    \mathrm{infDist}(x, \Omega^c) + \mathrm{infDist}(y, \Omega^c)\bigr), \qquad
  \delta(x, \partial) = \delta(\partial, x) := \mathrm{infDist}(x, \Omega^c), \qquad
  \delta(\partial, \partial) := 0.
$$
For arbitrary $\Omega \subseteq X$, `Metric.shortcutDist` defines a `PseudoMetricSpace` structure
on `Metric.ShortcutSpace Ω`, and whenever $X$ is a metric space, $\Omega$ is open, and $\Omega^c$
is nonempty, $(\Omega^*, \delta)$ is a genuine `MetricSpace` whose canonical inclusion
`ofMem : Ω → ShortcutSpace Ω` is $1$-Lipschitz, locally isometric on every ball
$B(x_0, \mathrm{infDist}(x_0, \Omega^c)/3)$, and an open topological and Borel-measurable embedding
onto $\{\partial\}^c$. Moreover, `ShortcutSpace Ω` inherits separability and Cauchy completeness
from $X$ (hence `PolishSpace` and `StandardBorelSpace` for open proper subsets of separable
complete metric spaces).

We also record Borel measurability and closedness of the metric-equality locus
$E = \{(x, y) \in \Omega \times \Omega \mid \delta(x, y) = d(x, y)\}$, construct a Borel measurable
approximate nearest-complement selector with countable image on separable spaces, and exhibit two
concrete models: the open interval $(-1, 1) \subset \mathbb{R}$ and punctured Euclidean space
$\mathbb{R}^n \setminus \{0\}$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Metric.ShortcutSpace`: one-point shortcut carrier $\Omega^* = \Omega \sqcup \{\partial\}$, with
  inclusion `Metric.ShortcutSpace.ofMem`, boundary point `Metric.ShortcutSpace.boundary`,
  eliminators `Metric.ShortcutSpace.cases` and `Metric.ShortcutSpace.elim`, and ambient extraction
  `Metric.ShortcutSpace.valOr`.
* `Metric.shortcutDist`, `Metric.ShortcutSpace.instPseudoMetricSpace`: unconditional shortcut
  pseudometric on `Metric.ShortcutSpace Ω`.
* `Metric.ShortcutSpace.metricSpace`, `Metric.ShortcutSpace.instMetricSpace`: `MetricSpace`
  structure when $X$ is a metric space, $\Omega$ is open, and $\Omega^c$ is nonempty.
* `Metric.ShortcutSpace.instMeasurableSpace`, `Metric.ShortcutSpace.instBorelSpace`: canonical
  Borel measurable space structure on `Metric.ShortcutSpace Ω`.
* `Metric.ShortcutSpace.puncturedEquiv`, `Metric.ShortcutSpace.puncturedEuclideanEquiv`:
  isometric identifications $(X \setminus \{x_0\})^* \simeq_{\mathrm{i}} X$ and
  $(\mathbb{R}^n \setminus \{0\})^* \simeq_{\mathrm{i}} \mathbb{R}^n$.

## Main results

* `Metric.ShortcutSpace.lipschitzWith_ofMem`, `Metric.ShortcutSpace.dist_ofMem_eq_of_mem_ball`,
  `Metric.ShortcutSpace.isOpenEmbedding_ofMem`: $1$-Lipschitzness, local isometry on balls of
  radius $\frac{1}{3}\mathrm{infDist}(x_0, \Omega^c)$, and open topological embedding of
  $\Omega \hookrightarrow \Omega^*$.
* `Metric.ShortcutSpace.instSeparableSpace`, `Metric.ShortcutSpace.instCompleteSpace`,
  `Metric.ShortcutSpace.denseRange_ofMem`: separability, completeness, and density of $\Omega$ in
  $\Omega^*$ for proper nonempty subsets of preconnected spaces.
* `Metric.ShortcutSpace.polishSpace`, `Metric.ShortcutSpace.standardBorelSpace`,
  `Metric.ShortcutSpace.measurableEmbedding_ofMem`, `Metric.ShortcutSpace.isClosed_eq_dist_set`,
  `Metric.ShortcutSpace.measurableSet_eq_dist_set`,
  `Metric.ShortcutSpace.measurableSet_image_eq_dist_set`: Polish and standard Borel structure and
  closedness/measurability of the metric-equality locus $E$.
* `Metric.exists_measurable_approx_nearest_compl`: Borel measurable approximate
  nearest-complement selector with countable range on separable spaces.
* `Metric.infDist_Ioo_compl`, `Metric.infDist_Ioo_neg_one_one_compl`,
  `Metric.ShortcutSpace.dist_ofMem_zero_boundary_Ioo`,
  `Metric.ShortcutSpace.dist_ofMem_neg_three_quarters_three_quarters_Ioo`,
  `Metric.ShortcutSpace.mem_eq_dist_set_Ioo_neg_quarter_quarter`: exact shortcut computations and
  strict-shortcut vs. metric-equality witnesses on $(-1, 1) \subset \mathbb{R}$.

## References

* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, 2001, `doi:10.1090/gsm/033`.
* V. I. Bogachev, *Measure Theory*, Springer, 2007, `doi:10.1007/978-3-540-34514-5`.
* David Bate, Ana Lucía García Pulido, *Bi-Lipschitz embeddings of the space of unordered
  $m$-tuples with a partial transportation metric*, arXiv:2212.01280 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology

namespace Metric

/-! ### 1. Carrier `ShortcutSpace` -/

/-- The one-point shortcut extension $\Omega^* = \Omega \sqcup \{\partial\}$ associated with a
subset $\Omega \subseteq X$, wrapped around `Option Ω` so its metric and topological instances never
collide with `Option`. -/
@[ext]
structure ShortcutSpace {X : Type*} (Ω : Set X) where
  /-- Underlying `Option Ω` representation (`some x` for $x \in \Omega$, `none` for $\partial$). -/
  toOption : Option Ω

namespace ShortcutSpace

section Carrier

variable {X : Type*} {Ω : Set X}

/-- Canonical inclusion of a point `x : Ω` into `Metric.ShortcutSpace Ω`. -/
@[expose]
def ofMem (x : Ω) : ShortcutSpace Ω :=
  ⟨some x⟩

/-- Distinguished boundary point $\partial$ in `Metric.ShortcutSpace Ω`. -/
@[expose]
def boundary : ShortcutSpace Ω :=
  ⟨none⟩

/-- Definitional formula for `Metric.ShortcutSpace.ofMem`. -/
theorem ofMem_def (x : Ω) : ofMem x = ⟨some x⟩ :=
  rfl

/-- Definitional formula for `Metric.ShortcutSpace.boundary`. -/
theorem boundary_def : (boundary : ShortcutSpace Ω) = ⟨none⟩ :=
  rfl

@[simp, grind =]
theorem toOption_ofMem (x : Ω) : (ofMem x).toOption = some x :=
  rfl

@[simp, grind =]
theorem toOption_boundary : (boundary : ShortcutSpace Ω).toOption = none :=
  rfl

instance instInhabited : Inhabited (ShortcutSpace Ω) :=
  ⟨boundary⟩

/-- `Metric.ShortcutSpace.ofMem` is injective. -/
theorem ofMem_injective : Function.Injective (ofMem : Ω → ShortcutSpace Ω) := by
  intro x y h
  have hopt := congrArg toOption h
  simpa using hopt

@[simp, grind =]
theorem ofMem_inj {x y : Ω} : (ofMem x : ShortcutSpace Ω) = ofMem y ↔ x = y :=
  ofMem_injective.eq_iff

@[simp]
theorem ofMem_ne_boundary (x : Ω) : (ofMem x : ShortcutSpace Ω) ≠ boundary := by
  intro h
  have hopt := congrArg toOption h
  simp at hopt

@[simp]
theorem boundary_ne_ofMem (x : Ω) : (boundary : ShortcutSpace Ω) ≠ ofMem x :=
  (ofMem_ne_boundary x).symm

/-- Case and induction eliminator for `Metric.ShortcutSpace Ω` splitting into `ofMem x` and
`boundary`. -/
@[expose, elab_as_elim, induction_eliminator, cases_eliminator]
protected def cases {motive : ShortcutSpace Ω → Sort*}
    (ofMem : ∀ x : Ω, motive (ofMem x)) (boundary : motive boundary) :
    ∀ p : ShortcutSpace Ω, motive p
  | ⟨some x⟩ => ofMem x
  | ⟨none⟩ => boundary

/-- Non-dependent eliminator on `Metric.ShortcutSpace Ω`. -/
@[expose, inline]
protected def elim {α : Sort*} (p : ShortcutSpace Ω) (b : α) (f : Ω → α) : α :=
  p.toOption.elim b f

@[simp, grind =]
theorem elim_boundary {α : Sort*} (b : α) (f : Ω → α) :
    (boundary : ShortcutSpace Ω).elim b f = b :=
  rfl

@[simp, grind =]
theorem elim_ofMem {α : Sort*} (b : α) (f : Ω → α) (x : Ω) :
    (ofMem x).elim b f = f x :=
  rfl

/-- Every element of `Metric.ShortcutSpace Ω` is either `boundary` or `ofMem x` for some
`x : Ω`. -/
theorem eq_boundary_or_exists_ofMem (p : ShortcutSpace Ω) :
    p = boundary ∨ ∃ x : Ω, p = ofMem x := by
  cases p with
  | ofMem x => exact Or.inr ⟨x, rfl⟩
  | boundary => exact Or.inl rfl

@[simp]
protected theorem forall_iff {P : ShortcutSpace Ω → Prop} :
    (∀ p : ShortcutSpace Ω, P p) ↔ P boundary ∧ ∀ x : Ω, P (ofMem x) := by
  constructor
  · intro h
    exact ⟨h boundary, fun x ↦ h (ofMem x)⟩
  · rintro ⟨hb, hm⟩ p
    cases p with
    | ofMem x => exact hm x
    | boundary => exact hb

@[simp]
protected theorem exists_iff {P : ShortcutSpace Ω → Prop} :
    (∃ p : ShortcutSpace Ω, P p) ↔ P boundary ∨ ∃ x : Ω, P (ofMem x) := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | ofMem x => exact Or.inr ⟨x, hp⟩
    | boundary => exact Or.inl hp
  · rintro (hb | ⟨x, hx⟩)
    · exact ⟨boundary, hb⟩
    · exact ⟨ofMem x, hx⟩

/-- Extracts the ambient value in `X` if the point lies in $\Omega$, returning `none` at
`boundary`. -/
@[expose]
def valOr (p : ShortcutSpace Ω) : Option X :=
  p.toOption.map Subtype.val

/-- Definitional formula for `Metric.ShortcutSpace.valOr`. -/
theorem valOr_def (p : ShortcutSpace Ω) : p.valOr = p.toOption.map Subtype.val :=
  rfl

@[simp, grind =]
theorem valOr_ofMem (x : Ω) : (ofMem x).valOr = some x.val :=
  rfl

@[simp, grind =]
theorem valOr_boundary : (boundary : ShortcutSpace Ω).valOr = none :=
  rfl

/-- The range of `ofMem` is the complement of `{boundary}`. -/
theorem range_ofMem : Set.range (ofMem : Ω → ShortcutSpace Ω) = {boundary}ᶜ := by
  ext p
  cases p with
  | ofMem x => simp
  | boundary => simp

@[simp]
theorem compl_range_ofMem : (Set.range (ofMem : Ω → ShortcutSpace Ω))ᶜ = {boundary} := by
  rw [range_ofMem, compl_compl]

@[simp]
theorem ofMem_preimage_boundary :
    (ofMem : Ω → ShortcutSpace Ω) ⁻¹' {boundary} = ∅ := by
  ext x
  simp

end Carrier

end ShortcutSpace

/-! ### 2. Shortcut Distance, `PseudoMetricSpace`, and `MetricSpace` Instances -/

section ShortcutDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The shortcut distance on `Metric.ShortcutSpace Ω`: between two interior points
$x, y \in \Omega$, $\min(d(x, y),\, \mathrm{infDist}(x, \Omega^c) + \mathrm{infDist}(y, \Omega^c))$,
and between an interior point $x \in \Omega$ and $\partial$, $\mathrm{infDist}(x, \Omega^c)$. -/
@[expose]
noncomputable def shortcutDist (Ω : Set X) : ShortcutSpace Ω → ShortcutSpace Ω → ℝ
  | ⟨some x⟩, ⟨some y⟩ => min (dist x.val y.val) (infDist x.val Ωᶜ + infDist y.val Ωᶜ)
  | ⟨some x⟩, ⟨none⟩ => infDist x.val Ωᶜ
  | ⟨none⟩, ⟨some y⟩ => infDist y.val Ωᶜ
  | ⟨none⟩, ⟨none⟩ => 0

/-- Definitional formula for `Metric.shortcutDist`. -/
theorem shortcutDist_def (Ω : Set X) (p q : ShortcutSpace Ω) :
    shortcutDist Ω p q =
      match p.toOption, q.toOption with
      | some x, some y => min (dist x.val y.val) (infDist x.val Ωᶜ + infDist y.val Ωᶜ)
      | some x, none => infDist x.val Ωᶜ
      | none, some y => infDist y.val Ωᶜ
      | none, none => 0 := by
  cases p <;> cases q <;> rfl

@[simp, grind =]
theorem shortcutDist_ofMem_ofMem (Ω : Set X) (x y : Ω) :
    shortcutDist Ω (ShortcutSpace.ofMem x) (ShortcutSpace.ofMem y) =
      min (dist x.val y.val) (infDist x.val Ωᶜ + infDist y.val Ωᶜ) :=
  rfl

@[simp, grind =]
theorem shortcutDist_ofMem_boundary (Ω : Set X) (x : Ω) :
    shortcutDist Ω (ShortcutSpace.ofMem x) ShortcutSpace.boundary = infDist x.val Ωᶜ :=
  rfl

@[simp, grind =]
theorem shortcutDist_boundary_ofMem (Ω : Set X) (x : Ω) :
    shortcutDist Ω ShortcutSpace.boundary (ShortcutSpace.ofMem x) = infDist x.val Ωᶜ :=
  rfl

@[simp, grind =]
theorem shortcutDist_boundary_boundary (Ω : Set X) :
    shortcutDist Ω (ShortcutSpace.boundary : ShortcutSpace Ω) ShortcutSpace.boundary = 0 :=
  rfl

@[simp]
theorem shortcutDist_self (Ω : Set X) (p : ShortcutSpace Ω) : shortcutDist Ω p p = 0 := by
  cases p with
  | ofMem x =>
    have hnonneg : 0 ≤ infDist x.val Ωᶜ + infDist x.val Ωᶜ :=
      add_nonneg infDist_nonneg infDist_nonneg
    simpa [shortcutDist_ofMem_ofMem, dist_self] using hnonneg
  | boundary => rfl

/-- Symmetry of `Metric.shortcutDist`. -/
theorem shortcutDist_comm (Ω : Set X) (p q : ShortcutSpace Ω) :
    shortcutDist Ω p q = shortcutDist Ω q p := by
  cases p <;> cases q <;> simp [dist_comm, add_comm]

/-- Nonnegativity of `Metric.shortcutDist`. -/
theorem shortcutDist_nonneg (Ω : Set X) (p q : ShortcutSpace Ω) :
    0 ≤ shortcutDist Ω p q := by
  cases p <;> cases q <;>
    simp [infDist_nonneg, dist_nonneg, add_nonneg]

/-- Triangle inequality for `Metric.shortcutDist`, valid for an arbitrary subset $\Omega$ of any
pseudometric space $X$. -/
theorem shortcutDist_triangle (Ω : Set X) (p q r : ShortcutSpace Ω) :
    shortcutDist Ω p r ≤ shortcutDist Ω p q + shortcutDist Ω q r := by
  cases p with
  | boundary =>
    cases q with
    | boundary =>
      cases r <;> simp
    | ofMem y =>
      cases r with
      | boundary =>
        calc
          shortcutDist Ω ShortcutSpace.boundary ShortcutSpace.boundary = 0 := rfl
          _ ≤ infDist y.val Ωᶜ + infDist y.val Ωᶜ := add_nonneg infDist_nonneg infDist_nonneg
      | ofMem z =>
        simp only [shortcutDist_boundary_ofMem, shortcutDist_ofMem_ofMem]
        rcases le_total (dist y.val z.val) (infDist y.val Ωᶜ + infDist z.val Ωᶜ) with h | h
        · rw [min_eq_left h, dist_comm y.val z.val]
          exact infDist_le_infDist_add_dist
        · rw [min_eq_right h]
          linarith [infDist_nonneg (x := y.val) (s := Ωᶜ)]
  | ofMem x =>
    cases q with
    | boundary =>
      cases r with
      | boundary => simp
      | ofMem z => exact min_le_right _ _
    | ofMem y =>
      cases r with
      | boundary =>
        simp only [shortcutDist_ofMem_boundary, shortcutDist_ofMem_ofMem]
        rcases le_total (dist x.val y.val) (infDist x.val Ωᶜ + infDist y.val Ωᶜ) with h | h
        · rw [min_eq_left h, add_comm]
          exact infDist_le_infDist_add_dist
        · rw [min_eq_right h]
          linarith [infDist_nonneg (x := y.val) (s := Ωᶜ)]
      | ofMem z =>
        simp only [shortcutDist_ofMem_ofMem]
        rcases le_total (dist x.val y.val) (infDist x.val Ωᶜ + infDist y.val Ωᶜ) with hxy | hxy <;>
          rcases le_total (dist y.val z.val) (infDist y.val Ωᶜ + infDist z.val Ωᶜ) with hyz | hyz
        · rw [min_eq_left hxy, min_eq_left hyz]
          exact (min_le_left _ _).trans (dist_triangle x.val y.val z.val)
        · rw [min_eq_left hxy, min_eq_right hyz]
          have htri : infDist x.val Ωᶜ ≤ infDist y.val Ωᶜ + dist x.val y.val :=
            infDist_le_infDist_add_dist
          exact (min_le_right _ _).trans (by linarith)
        · rw [min_eq_right hxy, min_eq_left hyz]
          have htri : infDist z.val Ωᶜ ≤ infDist y.val Ωᶜ + dist z.val y.val :=
            infDist_le_infDist_add_dist
          rw [dist_comm z.val y.val] at htri
          exact (min_le_right _ _).trans (by linarith)
        · rw [min_eq_right hxy, min_eq_right hyz]
          exact (min_le_right _ _).trans
            (by linarith [infDist_nonneg (x := y.val) (s := Ωᶜ)])

namespace ShortcutSpace

/-- `Metric.ShortcutSpace Ω` is unconditionally a pseudometric space under `Metric.shortcutDist`. -/
noncomputable instance instPseudoMetricSpace (Ω : Set X) :
    PseudoMetricSpace (ShortcutSpace Ω) where
  dist := shortcutDist Ω
  dist_self := shortcutDist_self Ω
  dist_comm := shortcutDist_comm Ω
  dist_triangle := shortcutDist_triangle Ω

/-- Definitional formula for `dist` on `Metric.ShortcutSpace Ω`. -/
theorem dist_def {Ω : Set X} (p q : ShortcutSpace Ω) : dist p q = shortcutDist Ω p q :=
  rfl

@[simp, grind =]
theorem dist_ofMem_ofMem {Ω : Set X} (x y : Ω) :
    dist (ofMem x) (ofMem y) = min (dist x.val y.val) (infDist x.val Ωᶜ + infDist y.val Ωᶜ) :=
  rfl

@[simp, grind =]
theorem dist_ofMem_boundary {Ω : Set X} (x : Ω) :
    dist (ofMem x) boundary = infDist x.val Ωᶜ :=
  rfl

@[simp, grind =]
theorem dist_boundary_ofMem {Ω : Set X} (x : Ω) :
    dist boundary (ofMem x) = infDist x.val Ωᶜ :=
  rfl

/-- The shortcut distance from `boundary` to itself is zero. -/
@[grind =]
theorem dist_boundary_boundary {Ω : Set X} :
    dist (boundary : ShortcutSpace Ω) boundary = 0 :=
  rfl

/-- The shortcut distance between two points of $\Omega$ is bounded above by their ambient distance
in $X$. -/
theorem dist_ofMem_le {Ω : Set X} (x y : Ω) :
    dist (ofMem x) (ofMem y) ≤ dist x.val y.val :=
  min_le_left _ _

/-- The shortcut distance between two points of $\Omega$ is bounded above by the sum of their
distances to $\Omega^c$. -/
theorem dist_ofMem_le_add_infDist {Ω : Set X} (x y : Ω) :
    dist (ofMem x) (ofMem y) ≤ infDist x.val Ωᶜ + infDist y.val Ωᶜ :=
  min_le_right _ _

end ShortcutSpace

end ShortcutDist

namespace ShortcutSpace

section MetricInstance

variable {X : Type*} [MetricSpace X]

/-- When $X$ is a metric space, $\Omega \subseteq X$ is open, and $\Omega^c$ is nonempty,
`Metric.ShortcutSpace Ω` is a genuine `MetricSpace` extending `instPseudoMetricSpace Ω`. -/
@[expose, implicit_reducible]
noncomputable def metricSpace {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    MetricSpace (ShortcutSpace Ω) where
  toPseudoMetricSpace := instPseudoMetricSpace Ω
  eq_of_dist_eq_zero := by
    intro p q hpq
    have hpos : ∀ x : Ω, 0 < infDist x.val Ωᶜ := fun x ↦
      (hΩ.isClosed_compl.notMem_iff_infDist_pos hΩc).mp (by simp)
    cases p with
    | boundary =>
      cases q with
      | boundary => rfl
      | ofMem y =>
        rw [dist_boundary_ofMem] at hpq
        exact absurd hpq (hpos y).ne'
    | ofMem x =>
      cases q with
      | boundary =>
        rw [dist_ofMem_boundary] at hpq
        exact absurd hpq (hpos x).ne'
      | ofMem y =>
        rw [dist_ofMem_ofMem] at hpq
        have hsum_pos : 0 < infDist x.val Ωᶜ + infDist y.val Ωᶜ := add_pos (hpos x) (hpos y)
        have hmin : dist x.val y.val = 0 := by
          rcases min_eq_iff.mp hpq with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h hsum_pos.ne'
        exact congrArg ofMem (Subtype.ext (eq_of_dist_eq_zero hmin))

/-- Typeclass `MetricSpace` instance on `Metric.ShortcutSpace Ω` derived from `Fact (IsOpen Ω)`
and `Fact Ωᶜ.Nonempty`. -/
noncomputable instance instMetricSpace {Ω : Set X}
    [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty] :
    MetricSpace (ShortcutSpace Ω) :=
  metricSpace hΩ.out hΩc.out

end MetricInstance

/-! ### 3. Topology, Local Isometry, Separability, Completeness, and Borel Structure -/

section TopologyAndCompleteness

variable {X : Type*} [PseudoMetricSpace X]

/-- The canonical inclusion `ofMem : Ω → ShortcutSpace Ω` is $1$-Lipschitz. -/
theorem lipschitzWith_ofMem (Ω : Set X) :
    LipschitzWith 1 (ofMem : Ω → ShortcutSpace Ω) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [Subtype.dist_eq]

/-- The canonical inclusion `ofMem : Ω → ShortcutSpace Ω` is uniformly continuous. -/
theorem uniformContinuous_ofMem (Ω : Set X) :
    UniformContinuous (ofMem : Ω → ShortcutSpace Ω) :=
  (lipschitzWith_ofMem Ω).uniformContinuous

/-- The canonical inclusion `ofMem : Ω → ShortcutSpace Ω` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofMem (Ω : Set X) :
    Continuous (ofMem : Ω → ShortcutSpace Ω) :=
  (lipschitzWith_ofMem Ω).continuous

/-- Locally on any open ball $B(x_0, \mathrm{infDist}(x_0, \Omega^c)/3) \subseteq \Omega$, the
shortcut distance coincides identically with the ambient distance on $\Omega$. -/
theorem dist_ofMem_eq_of_mem_ball {Ω : Set X} {x₀ x y : Ω}
    (hx : x ∈ Metric.ball x₀ (infDist x₀.val Ωᶜ / 3))
    (hy : y ∈ Metric.ball x₀ (infDist x₀.val Ωᶜ / 3)) :
    dist (ofMem x) (ofMem y) = dist x y := by
  rw [dist_ofMem_ofMem, Subtype.dist_eq]
  refine min_eq_left ?_
  have hdx : dist x.val x₀.val < infDist x₀.val Ωᶜ / 3 := by simpa [Subtype.dist_eq] using hx
  have hdy : dist x₀.val y.val < infDist x₀.val Ωᶜ / 3 := by
    simpa [Subtype.dist_eq, dist_comm] using hy
  have hdx_nonneg : 0 ≤ dist x.val x₀.val := dist_nonneg
  have hix : infDist x₀.val Ωᶜ ≤ infDist x.val Ωᶜ + dist x₀.val x.val :=
    infDist_le_infDist_add_dist
  have hiy : infDist x₀.val Ωᶜ ≤ infDist y.val Ωᶜ + dist x₀.val y.val :=
    infDist_le_infDist_add_dist
  rw [dist_comm x₀.val x.val] at hix
  have hdxy : dist x.val y.val ≤ dist x.val x₀.val + dist x₀.val y.val :=
    dist_triangle x.val x₀.val y.val
  linarith

/-- Whenever $\Omega$ is open and $\Omega^c$ is nonempty, `ofMem : Ω → ShortcutSpace Ω` is an open
topological embedding. -/
theorem isOpenEmbedding_ofMem {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    Topology.IsOpenEmbedding (ofMem : Ω → ShortcutSpace Ω) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_ofMem Ω) ofMem_injective ?_
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨x₀, hx₀, rfl⟩
  rcases Metric.isOpen_iff.mp hU x₀ hx₀ with ⟨r₁, hr₁, hball⟩
  have hpos : 0 < infDist x₀.val Ωᶜ :=
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hΩc).mp (by simp)
  refine ⟨min r₁ (infDist x₀.val Ωᶜ / 3), lt_min hr₁ (by positivity), ?_⟩
  intro q hq
  rw [Metric.mem_ball, dist_comm] at hq
  cases q with
  | boundary =>
    rw [dist_ofMem_boundary] at hq
    have hlt : infDist x₀.val Ωᶜ < infDist x₀.val Ωᶜ / 3 := hq.trans_le (min_le_right _ _)
    linarith
  | ofMem y =>
    have hq_third : dist (ofMem x₀) (ofMem y) < infDist x₀.val Ωᶜ / 3 :=
      hq.trans_le (min_le_right _ _)
    rw [dist_ofMem_ofMem] at hq_third
    have hnot_sum : ¬ (infDist x₀.val Ωᶜ + infDist y.val Ωᶜ < infDist x₀.val Ωᶜ / 3) := by
      linarith [infDist_nonneg (x := y.val) (s := Ωᶜ)]
    have hmin_eq :
        min (dist x₀.val y.val) (infDist x₀.val Ωᶜ + infDist y.val Ωᶜ) = dist x₀.val y.val := by
      rcases min_cases (dist x₀.val y.val) (infDist x₀.val Ωᶜ + infDist y.val Ωᶜ) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · exact heq
      · rw [heq] at hq_third
        exact absurd hq_third hnot_sum
    have hy_ball : y ∈ Metric.ball x₀ r₁ := by
      rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, ← hmin_eq, ← dist_ofMem_ofMem x₀ y]
      exact hq.trans_le (min_le_left _ _)
    exact ⟨y, hball hy_ball, rfl⟩

/-- The image of $\Omega$ in `Metric.ShortcutSpace Ω` is open whenever $\Omega$ is open and
$\Omega^c$ is nonempty. -/
theorem isOpen_range_ofMem {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    IsOpen (Set.range (ofMem : Ω → ShortcutSpace Ω)) :=
  (isOpenEmbedding_ofMem hΩ hΩc).isOpen_range

/-- The singleton `{boundary}` is closed in `Metric.ShortcutSpace Ω` whenever $\Omega$ is open and
$\Omega^c$ is nonempty. -/
theorem isClosed_singleton_boundary {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    IsClosed ({boundary} : Set (ShortcutSpace Ω)) := by
  rw [← compl_range_ofMem]
  exact (isOpen_range_ofMem hΩ hΩc).isClosed_compl

/-- `Metric.ShortcutSpace Ω` is separable whenever the ambient pseudometric space $X$ is
separable. -/
instance instSeparableSpace [SeparableSpace X] (Ω : Set X) :
    SeparableSpace (ShortcutSpace Ω) := by
  have hsc : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hsepΩ : SeparableSpace Ω := inferInstance
  rcases TopologicalSpace.exists_countable_dense Ω with ⟨D, hDc, hDd⟩
  refine ⟨⟨insert boundary (ofMem '' D), (hDc.image ofMem).insert boundary, ?_⟩⟩
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro p
  cases p with
  | boundary =>
    exact subset_closure (Set.mem_insert _ _)
  | ofMem x =>
    have hxcl : x ∈ closure D := hDd x
    have hmem : ofMem x ∈ ofMem '' closure D := ⟨x, hxcl, rfl⟩
    have hsub : ofMem '' closure D ⊆ closure (ofMem '' D) :=
      image_closure_subset_closure_image (continuous_ofMem Ω)
    exact closure_mono (Set.subset_insert _ _) (hsub hmem)

/-- `Metric.ShortcutSpace Ω` is complete whenever $X$ is complete. -/
instance instCompleteSpace [CompleteSpace X] (Ω : Set X) :
    CompleteSpace (ShortcutSpace Ω) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- Step 1: If `u n` approaches `boundary`, it converges directly to `boundary`.
  by_cases hbd : Tendsto (fun n ↦ dist (u n) boundary) atTop (𝓝 0)
  · exact ⟨boundary, tendsto_iff_dist_tendsto_zero.mpr hbd⟩
  · -- Step 2: Otherwise `u` stays eventually bounded away from `boundary`, hence inside `Ω`.
    have hex_pos : ∃ η > 0, ∀ N : ℕ, ∃ n ≥ N, η ≤ dist (u n) boundary := by
      rw [Metric.tendsto_atTop] at hbd
      push Not at hbd
      rcases hbd with ⟨η, hη, hfreq⟩
      refine ⟨η, hη, fun N ↦ ?_⟩
      rcases hfreq N with ⟨n, hn, hle⟩
      refine ⟨n, hn, ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hle
    rcases hex_pos with ⟨η, hη, hfreq⟩
    rcases Metric.cauchySeq_iff.mp hu (η / 2) (half_pos hη) with ⟨N₀, hN₀⟩
    rcases hfreq N₀ with ⟨n₀, hn₀, hdist_n₀⟩
    have hbd_lower : ∀ n ≥ N₀, η / 2 < dist (u n) boundary := by
      intro n hn
      have htri : dist (u n₀) boundary ≤ dist (u n₀) (u n) + dist (u n) boundary :=
        dist_triangle _ _ _
      have hstep : dist (u n₀) (u n) < η / 2 := hN₀ n₀ hn₀ n hn
      linarith
    have hu_mem : ∀ n ≥ N₀, ∃ x : Ω, u n = ofMem x := by
      intro n hn
      rcases ShortcutSpace.eq_boundary_or_exists_ofMem (u n) with hbe | ⟨x, hx⟩
      · have hzero := hbd_lower n hn
        rw [hbe, dist_self] at hzero
        linarith
      · exact ⟨x, hx⟩
    -- Step 3: Lift the tail to `X`, where shortcut and ambient distances agree, and take its limit.
    classical
    obtain ⟨x₀, _⟩ := hu_mem N₀ le_rfl
    let v : ℕ → X := fun n ↦
      if h : n ≥ N₀ then (Classical.choose (hu_mem n h)).val else x₀.val
    have hv_eq : ∀ n (hn : n ≥ N₀), u n = ofMem ⟨v n, by
        simp [v, hn]⟩ := by
      intro n hn
      have hspec := Classical.choose_spec (hu_mem n hn)
      exact hspec.trans (congrArg ofMem (Subtype.ext (by simp [v, hn])))
    have hv_dist : ∀ m ≥ N₀, ∀ n ≥ N₀, dist (v m) (v n) = dist (u m) (u n) := by
      intro m hm n hn
      have hum := hv_eq m hm
      have hun := hv_eq n hn
      have hdm : η / 2 < infDist (v m) Ωᶜ := by
        simpa [hum, dist_ofMem_boundary] using hbd_lower m hm
      have hdn : η / 2 < infDist (v n) Ωᶜ := by
        simpa [hun, dist_ofMem_boundary] using hbd_lower n hn
      have hmn : dist (u m) (u n) < η / 2 := hN₀ m hm n hn
      rw [hum, hun, dist_ofMem_ofMem] at hmn ⊢
      have hnot_sum : ¬ (infDist (v m) Ωᶜ + infDist (v n) Ωᶜ < η / 2) := by linarith
      rcases min_cases (dist (v m) (v n)) (infDist (v m) Ωᶜ + infDist (v n) Ωᶜ) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · exact heq.symm
      · rw [heq] at hmn
        exact absurd hmn hnot_sum
    have hv_cauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N₁, hN₁⟩
      refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
      rw [hv_dist m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)]
      exact hN₁ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    rcases cauchySeq_tendsto_of_complete hv_cauchy with ⟨z, hz⟩
    -- Step 4: Continuity of `infDist · Ωᶜ` keeps the limit `z` inside `Ω`, giving `u → ofMem z`.
    have hinf_lim : Tendsto (fun n ↦ infDist (v n) Ωᶜ) atTop (𝓝 (infDist z Ωᶜ)) :=
      (continuous_infDist_pt Ωᶜ).continuousAt.tendsto.comp hz
    have hinf_lower : η / 2 ≤ infDist z Ωᶜ :=
      ge_of_tendsto hinf_lim <| eventually_atTop.2 ⟨N₀, fun n hn ↦ by
        have hdm : η / 2 < infDist (v n) Ωᶜ := by
          simpa [hv_eq n hn, dist_ofMem_boundary] using hbd_lower n hn
        exact hdm.le⟩
    have hz_mem : z ∈ Ω := by
      by_contra hz_not
      have hzero : infDist z Ωᶜ = 0 := infDist_zero_of_mem hz_not
      linarith
    refine ⟨ofMem ⟨z, hz_mem⟩, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist_lim : Tendsto (fun n ↦ dist (v n) z) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hz
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hdist_lim
    filter_upwards [eventually_ge_atTop N₀] with n hn
    rw [hv_eq n hn]
    exact dist_ofMem_le _ ⟨z, hz_mem⟩

/-- In a preconnected pseudometric space, whenever both $\Omega$ and $\Omega^c$ are nonempty, the
inclusion `ofMem : Ω → ShortcutSpace Ω` has dense range (so `ShortcutSpace Ω` is genuinely a
one-point completion of $\Omega$). -/
theorem denseRange_ofMem [PreconnectedSpace X] {Ω : Set X}
    (hΩne : Ω.Nonempty) (hΩc : Ωᶜ.Nonempty) :
    DenseRange (ofMem : Ω → ShortcutSpace Ω) := by
  intro p
  cases p with
  | ofMem x =>
    exact subset_closure ⟨x, rfl⟩
  | boundary =>
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hfr_ne : (frontier Ω).Nonempty := by
      by_contra hfr
      rw [Set.not_nonempty_iff_eq_empty] at hfr
      have hclop : IsClopen Ω := isClopen_iff_frontier_eq_empty.mpr hfr
      have huniv : Ω = Set.univ := IsClopen.eq_univ hclop hΩne
      subst huniv
      exact hΩc.ne_empty compl_univ
    rcases hfr_ne with ⟨z, hzcl, hzint⟩
    have hzclc : z ∈ closure Ωᶜ := by simpa [closure_compl] using hzint
    rw [Metric.mem_closure_iff] at hzcl hzclc
    rcases hzcl (ε / 2) (half_pos hε) with ⟨x, hxΩ, hxz⟩
    rcases hzclc (ε / 2) (half_pos hε) with ⟨y, hyΩc, hyz⟩
    refine ⟨ofMem ⟨x, hxΩ⟩, ⟨⟨x, hxΩ⟩, rfl⟩, ?_⟩
    rw [dist_comm, dist_ofMem_boundary]
    change infDist x Ωᶜ < ε
    have hxy : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm z x] at hxz
    have hinf : infDist x Ωᶜ ≤ dist x y := infDist_le_dist_of_mem hyΩc
    linarith

end TopologyAndCompleteness

section BorelAndPolish

variable {X : Type*} [PseudoMetricSpace X]

/-- Canonical Borel measurable space on `Metric.ShortcutSpace Ω` induced by the shortcut
pseudometric topology. -/
noncomputable instance instMeasurableSpace (Ω : Set X) :
    MeasurableSpace (ShortcutSpace Ω) :=
  borel (ShortcutSpace Ω)

/-- `Metric.ShortcutSpace Ω` is a `BorelSpace` with respect to its shortcut pseudometric
topology. -/
noncomputable instance instBorelSpace (Ω : Set X) :
    BorelSpace (ShortcutSpace Ω) :=
  ⟨rfl⟩

/-- The canonical inclusion `ofMem : Ω → ShortcutSpace Ω` is Borel measurable. -/
@[fun_prop]
theorem measurable_ofMem [MeasurableSpace X] [OpensMeasurableSpace X] (Ω : Set X) :
    Measurable (ofMem : Ω → ShortcutSpace Ω) :=
  (continuous_ofMem Ω).measurable

/-- When $\Omega$ is open, $\Omega^c$ is nonempty, and $X$ is a `BorelSpace`, the inclusion
`ofMem : Ω → ShortcutSpace Ω` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_ofMem [MeasurableSpace X] [BorelSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    MeasurableEmbedding (ofMem : Ω → ShortcutSpace Ω) :=
  (isOpenEmbedding_ofMem hΩ hΩc).measurableEmbedding

/-- The range of `ofMem` is Borel measurable in `Metric.ShortcutSpace Ω` whenever $\Omega$ is open
and $\Omega^c$ is nonempty. -/
@[measurability]
theorem measurableSet_range_ofMem {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    MeasurableSet (Set.range (ofMem : Ω → ShortcutSpace Ω)) :=
  (isOpen_range_ofMem hΩ hΩc).measurableSet

/-- The singleton `{boundary}` is Borel measurable in `Metric.ShortcutSpace Ω` whenever $\Omega$ is
open and $\Omega^c$ is nonempty. -/
@[measurability]
theorem measurableSet_singleton_boundary {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    MeasurableSet ({boundary} : Set (ShortcutSpace Ω)) :=
  (isClosed_singleton_boundary hΩ hΩc).measurableSet

/-- Inequality characterization of the metric-equality locus
$E = \{(x, y) \in \Omega \times \Omega \mid \delta(x, y) = d(x, y)\}$. -/
theorem eq_dist_set_eq_le (Ω : Set X) :
    {p : Ω × Ω | dist (ofMem p.1) (ofMem p.2) = dist p.1 p.2} =
      {p : Ω × Ω | dist p.1.val p.2.val ≤ infDist p.1.val Ωᶜ + infDist p.2.val Ωᶜ} := by
  ext p
  simp [dist_ofMem_ofMem, Subtype.dist_eq]

/-- The metric-equality locus $E = \{(x, y) \in \Omega \times \Omega \mid \delta(x, y) = d(x, y)\}$
is closed in $\Omega \times \Omega$. -/
theorem isClosed_eq_dist_set (Ω : Set X) :
    IsClosed {p : Ω × Ω | dist (ofMem p.1) (ofMem p.2) = dist p.1 p.2} := by
  have h1 : Continuous fun p : Ω × Ω ↦ dist (ofMem p.1) (ofMem p.2) :=
    continuous_dist.comp ((continuous_ofMem Ω).prodMap (continuous_ofMem Ω))
  have h2 : Continuous fun p : Ω × Ω ↦ dist p.1 p.2 := continuous_dist
  exact isClosed_eq h1 h2

/-- Under ambient separability and `OpensMeasurableSpace`, the metric-equality locus $E$ is
measurable in $\Omega \times \Omega$. -/
theorem measurableSet_eq_dist_set [SeparableSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (Ω : Set X) :
    MeasurableSet {p : Ω × Ω | dist (ofMem p.1) (ofMem p.2) = dist p.1 p.2} := by
  have hscX : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hscΩ : SecondCountableTopology Ω := inferInstance
  exact (isClosed_eq_dist_set Ω).measurableSet

/-- The image of the metric-equality locus $E$ inside `ShortcutSpace Ω × ShortcutSpace Ω` is
Borel measurable whenever $X$ is separable, $\Omega$ is open, and $\Omega^c$ is nonempty. -/
theorem measurableSet_image_eq_dist_set [SeparableSpace X] {Ω : Set X}
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    MeasurableSet
      (Prod.map (ofMem : Ω → ShortcutSpace Ω) ofMem ''
        {p : Ω × Ω | dist (ofMem p.1) (ofMem p.2) = dist p.1 p.2}) := by
  have hscS : SecondCountableTopology (ShortcutSpace Ω) :=
    UniformSpace.secondCountable_of_separable (ShortcutSpace Ω)
  let f : Ω × Ω → ShortcutSpace Ω × ShortcutSpace Ω := Prod.map ofMem ofMem
  have hf_emb : Topology.IsOpenEmbedding f :=
    (isOpenEmbedding_ofMem hΩ hΩc).prodMap (isOpenEmbedding_ofMem hΩ hΩc)
  let E : Set (Ω × Ω) := {p : Ω × Ω | dist (ofMem p.1) (ofMem p.2) = dist p.1 p.2}
  have himg : f '' E = Set.range f \ (f '' Eᶜ) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, rfl⟩, ?_⟩
      rintro ⟨p', hp', hpp⟩
      exact hp' (hf_emb.injective hpp ▸ hp)
    · rintro ⟨⟨p, rfl⟩, hnot⟩
      refine ⟨p, ?_, rfl⟩
      by_contra hp
      exact hnot ⟨p, hp, rfl⟩
  rw [show Prod.map (ofMem : Ω → ShortcutSpace Ω) ofMem '' E = f '' E from rfl, himg]
  have hopen1 : IsOpen (Set.range f) := hf_emb.isOpen_range
  have hopen2 : IsOpen (f '' Eᶜ) := hf_emb.isOpenMap _ (isClosed_eq_dist_set Ω).isOpen_compl
  exact hopen1.measurableSet.diff hopen2.measurableSet

end BorelAndPolish

section PolishAndStandardBorel

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]

/-- When $X$ is a complete separable metric space, $\Omega$ is open, and $\Omega^c$ is nonempty,
`Metric.ShortcutSpace Ω` is a `PolishSpace`. -/
theorem polishSpace {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    PolishSpace (ShortcutSpace Ω) := by
  let instMetric : MetricSpace (ShortcutSpace Ω) := metricSpace hΩ hΩc
  exact inferInstance

/-- Typeclass `PolishSpace` instance on `Metric.ShortcutSpace Ω` via `Fact (IsOpen Ω)` and
`Fact Ωᶜ.Nonempty`. -/
instance instPolishSpace {Ω : Set X} [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty] :
    PolishSpace (ShortcutSpace Ω) :=
  polishSpace hΩ.out hΩc.out

/-- When $X$ is a complete separable metric space, $\Omega$ is open, and $\Omega^c$ is nonempty,
`Metric.ShortcutSpace Ω` is a `StandardBorelSpace`. -/
theorem standardBorelSpace {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    StandardBorelSpace (ShortcutSpace Ω) := by
  have hp : PolishSpace (ShortcutSpace Ω) := polishSpace hΩ hΩc
  exact standardBorel_of_polish

/-- Typeclass `StandardBorelSpace` instance on `Metric.ShortcutSpace Ω` via `Fact (IsOpen Ω)` and
`Fact Ωᶜ.Nonempty`. -/
instance instStandardBorelSpace {Ω : Set X} [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty] :
    StandardBorelSpace (ShortcutSpace Ω) :=
  standardBorelSpace hΩ.out hΩc.out

end PolishAndStandardBorel

end ShortcutSpace

/-! ### 4. Borel Measurable Approximate Nearest-Complement Selector -/

section Selector

/-- For any open proper subset $\Omega$ of a separable pseudometric space $X$ with
`OpensMeasurableSpace X` and any $\varepsilon > 0$, there exists a Borel measurable selector
$c : X \to X$ with countable range, taking values in $\Omega^c$, such that
$d(x, c(x)) \le (1 + \varepsilon)\,\mathrm{infDist}(x, \Omega^c)$ for all $x \in \Omega$. -/
theorem exists_measurable_approx_nearest_compl
    {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : X → X, Measurable c ∧ (Set.range c).Countable ∧
      (∀ x, c x ∈ Ωᶜ) ∧ ∀ x ∈ Ω, dist x (c x) ≤ (1 + ε) * infDist x Ωᶜ := by
  -- Step 1: Choose a countable dense sequence `y : ℕ → Ωᶜ` covering every `x ∈ Ω` within `1 + ε`.
  have hscX : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hsepC : SeparableSpace (Ωᶜ : Set X) := inferInstance
  have hneC : Nonempty (Ωᶜ : Set X) := hΩc.to_subtype
  rcases TopologicalSpace.exists_dense_seq (Ωᶜ : Set X) with ⟨e, he⟩
  let y : ℕ → X := fun k ↦ (e k).val
  have hy_mem : ∀ k, y k ∈ Ωᶜ := fun k ↦ (e k).property
  have hex : ∀ x ∈ Ω, ∃ k : ℕ, dist x (y k) < (1 + ε) * infDist x Ωᶜ := by
    intro x hxΩ
    have hinf_pos : 0 < infDist x Ωᶜ :=
      (hΩ.isClosed_compl.notMem_iff_infDist_pos hΩc).mp (by simpa using hxΩ)
    have hlt_mul : infDist x Ωᶜ < (1 + ε) * infDist x Ωᶜ := by nlinarith
    rcases (infDist_lt_iff hΩc).mp hlt_mul with ⟨z, hz, hxz⟩
    have hδ : 0 < (1 + ε) * infDist x Ωᶜ - dist x z := sub_pos.mpr hxz
    rcases Metric.mem_closure_iff.mp (he ⟨z, hz⟩) ((1 + ε) * infDist x Ωᶜ - dist x z) hδ with
      ⟨_, ⟨k, rfl⟩, hzk⟩
    refine ⟨k, ?_⟩
    have htri : dist x (y k) ≤ dist x z + dist z (y k) := dist_triangle x z (y k)
    have hzk' : dist z (y k) < (1 + ε) * infDist x Ωᶜ - dist x z := by
      simpa [y, Subtype.dist_eq] using hzk
    linarith
  -- Step 2: Partition `Ω` by first-hit open sets `A k` and define the first-hit selector `c`.
  classical
  let A : ℕ → Set X := fun k ↦ Ω ∩ {x : X | dist x (y k) < (1 + ε) * infDist x Ωᶜ}
  have hA_open : ∀ k, IsOpen (A k) := fun k ↦
    hΩ.inter (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_const.mul (continuous_infDist_pt Ωᶜ)))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ (hA_open k).measurableSet
  let c : X → X := fun x ↦ if hx : x ∈ Ω then y (Nat.find (hex x hx)) else y 0
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · -- Step 3: Verify Borel measurability via disjoint measurable fibers `B k = A k \ ⋃ j < k, A j`.
    intro s _
    let B : ℕ → Set X := fun k ↦ A k \ ⋃ j < k, A j
    have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
      (hA_meas k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hA_meas j)
    have hpre : c ⁻¹' s = (⋃ (k : ℕ) (_ : y k ∈ s), B k) ∪ (if y 0 ∈ s then Ωᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ Ω
      · have hx_not_compl : x ∉ (if y 0 ∈ s then Ωᶜ else ∅) := by
          split_ifs <;> simp [hx]
        simp only [Set.mem_preimage, c, hx, dite_true, Set.mem_union, or_iff_left hx_not_compl,
          Set.mem_iUnion, exists_prop]
        constructor
        · intro hmem
          refine ⟨Nat.find (hex x hx), hmem, ⟨hx, Nat.find_spec (hex x hx)⟩, ?_⟩
          simp only [Set.mem_iUnion, not_exists]
          intro j hjk ⟨_, hxj⟩
          exact Nat.find_min (hex x hx) hjk hxj
        · rintro ⟨k, hys, ⟨_, hxk⟩, hmin⟩
          have hfind : Nat.find (hex x hx) = k := by
            rw [Nat.find_eq_iff]
            refine ⟨hxk, fun j hj hxj ↦ hmin ?_⟩
            exact Set.mem_iUnion₂.mpr ⟨j, hj, hx, hxj⟩
          rwa [hfind]
      · have hx_not_union : x ∉ ⋃ (k : ℕ) (_ : y k ∈ s), B k := by
          simp only [Set.mem_iUnion, not_exists]
          intro k _ hBk
          exact hx hBk.1.1
        simp only [Set.mem_preimage, c, hx, dite_false, Set.mem_union, or_iff_right hx_not_union]
        split_ifs with h0 <;> simp [h0, hx]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hB_meas k
    · split_ifs
      · exact hΩ.measurableSet.compl
      · exact MeasurableSet.empty
  · exact (Set.countable_range y).mono (by
      rintro z ⟨x, rfl⟩
      by_cases hx : x ∈ Ω
      · exact ⟨Nat.find (hex x hx), by simp [c, hx]⟩
      · exact ⟨0, by simp [c, hx]⟩)
  · intro x
    by_cases hx : x ∈ Ω
    · simpa [c, hx] using hy_mem (Nat.find (hex x hx))
    · simpa [c, hx] using hy_mem 0
  · intro x hx
    simpa [c, hx] using (Nat.find_spec (hex x hx)).le

end Selector

/-! ### 5. Concrete Models and Sharpness Witnesses -/

section ConcreteModels

/-- Exact infimal distance from an interior point $x \in (a, b) \subseteq \mathbb{R}$ to the
complement $(a, b)^c$. -/
theorem infDist_Ioo_compl {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    infDist x (Set.Ioo a b)ᶜ = min (x - a) (b - x) := by
  have ha : a ∈ (Set.Ioo a b)ᶜ := by simp
  have hb : b ∈ (Set.Ioo a b)ᶜ := by simp
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · calc
        infDist x (Set.Ioo a b)ᶜ ≤ dist x a := infDist_le_dist_of_mem ha
        _ = x - a := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    · calc
        infDist x (Set.Ioo a b)ᶜ ≤ dist x b := infDist_le_dist_of_mem hb
        _ = b - x := by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.2)]
  · rw [le_infDist ⟨a, ha⟩]
    intro y hy
    rcases le_or_gt y a with hya | hay
    · exact (min_le_left _ _).trans (by
        rw [Real.dist_eq]
        exact (by linarith : x - a ≤ x - y).trans (le_abs_self _))
    · have hby : b ≤ y := by
        by_contra hlt
        exact hy ⟨hay, not_le.mp hlt⟩
      exact (min_le_right _ _).trans (by
        rw [Real.dist_eq]
        have hneg : -(x - y) ≤ |x - y| := neg_le_abs (x - y)
        linarith)

/-- Exact formula $\mathrm{infDist}(x, (-1, 1)^c) = 1 - |x|$ for $x \in (-1, 1)$ in
$\mathbb{R}$. -/
theorem infDist_Ioo_neg_one_one_compl {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    infDist x (Set.Ioo (-1 : ℝ) 1)ᶜ = 1 - |x| := by
  rw [infDist_Ioo_compl hx]
  rcases le_total x 0 with hx0 | hx0
  · rw [abs_of_nonpos hx0, min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg hx0, min_eq_right (by linarith)]

namespace ShortcutSpace

/-- In `ShortcutSpace (Set.Ioo (-1 : ℝ) 1)`, the center `0` lies at shortcut distance `1` from
`boundary`. -/
theorem dist_ofMem_zero_boundary_Ioo :
    dist (ofMem (⟨0, by norm_num⟩ : Set.Ioo (-1 : ℝ) 1)) boundary = 1 := by
  rw [dist_ofMem_boundary, infDist_Ioo_neg_one_one_compl (by norm_num)]
  norm_num

/-- In `ShortcutSpace (Set.Ioo (-1 : ℝ) 1)`, the pair `(-3/4, 3/4)` takes the shortcut through
`boundary`, achieving distance `1 / 2` strictly smaller than the Euclidean distance `3 / 2`. -/
theorem dist_ofMem_neg_three_quarters_three_quarters_Ioo :
    dist (ofMem (⟨(-3 : ℝ) / 4, by norm_num⟩ : Set.Ioo (-1 : ℝ) 1))
        (ofMem (⟨(3 : ℝ) / 4, by norm_num⟩ : Set.Ioo (-1 : ℝ) 1)) = 1 / 2 ∧
      (1 / 2 : ℝ) < dist ((-3 : ℝ) / 4) ((3 : ℝ) / 4) := by
  have h1 : infDist ((-3 : ℝ) / 4) (Set.Ioo (-1 : ℝ) 1)ᶜ = 1 / 4 := by
    rw [infDist_Ioo_neg_one_one_compl (by norm_num)]
    norm_num
  have h2 : infDist ((3 : ℝ) / 4) (Set.Ioo (-1 : ℝ) 1)ᶜ = 1 / 4 := by
    rw [infDist_Ioo_neg_one_one_compl (by norm_num)]
    norm_num
  have hd : dist ((-3 : ℝ) / 4) ((3 : ℝ) / 4) = 3 / 2 := by
    rw [Real.dist_eq]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [dist_ofMem_ofMem, h1, h2, hd]
    norm_num
  · rw [hd]
    norm_num

/-- In `ShortcutSpace (Set.Ioo (-1 : ℝ) 1)`, the pair `(-1/4, 1/4)` achieves its shortcut distance
via the ambient distance `1 / 2` (so it belongs to the metric-equality set $E$). -/
theorem mem_eq_dist_set_Ioo_neg_quarter_quarter :
    ((⟨(-1 : ℝ) / 4, by norm_num⟩ : Set.Ioo (-1 : ℝ) 1),
      (⟨(1 : ℝ) / 4, by norm_num⟩ : Set.Ioo (-1 : ℝ) 1)) ∈
      {p : Set.Ioo (-1 : ℝ) 1 × Set.Ioo (-1 : ℝ) 1 |
        dist (ofMem p.1) (ofMem p.2) = dist p.1 p.2} := by
  have h1 : infDist ((-1 : ℝ) / 4) (Set.Ioo (-1 : ℝ) 1)ᶜ = 3 / 4 := by
    rw [infDist_Ioo_neg_one_one_compl (by norm_num)]
    norm_num
  have h2 : infDist ((1 : ℝ) / 4) (Set.Ioo (-1 : ℝ) 1)ᶜ = 3 / 4 := by
    rw [infDist_Ioo_neg_one_one_compl (by norm_num)]
    norm_num
  rw [Set.mem_ofPred_eq, dist_ofMem_ofMem, Subtype.dist_eq, h1, h2, Real.dist_eq]
  norm_num

section Punctured

variable {X : Type*} [PseudoMetricSpace X]

/-- For a punctured pseudometric space $\Omega = X \setminus \{x_0\}$, the one-point shortcut space
`ShortcutSpace ({x₀}ᶜ)` is isometrically equivalent to $X$, mapping `ofMem x` to `x.1` and
`boundary` to `x₀`. -/
@[expose]
noncomputable def puncturedEquiv (x₀ : X) : ShortcutSpace ({x₀}ᶜ : Set X) ≃ᵢ X where
  toFun p := p.elim x₀ Subtype.val
  invFun y := by
    classical
    exact if hy : y = x₀ then boundary else ofMem ⟨y, hy⟩
  left_inv p := by
    classical
    cases p with
    | boundary => simp
    | ofMem x =>
      have hx : x.val ≠ x₀ := x.property
      simp [hx]
  right_inv y := by
    classical
    by_cases hy : y = x₀ <;> simp [hy]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    cases p with
    | boundary =>
      cases q with
      | boundary => simp
      | ofMem y => simp [dist_comm]
    | ofMem x =>
      cases q with
      | boundary => simp
      | ofMem y =>
        simp only [elim_ofMem, dist_ofMem_ofMem, compl_compl, infDist_singleton]
        exact (min_eq_left ((dist_triangle x.val x₀ y.val).trans_eq (by rw
          [dist_comm x₀ y.val]))).symm

@[simp, grind =]
theorem puncturedEquiv_ofMem (x₀ : X) (x : ({x₀}ᶜ : Set X)) :
    puncturedEquiv x₀ (ofMem x) = x.val :=
  rfl

@[simp, grind =]
theorem puncturedEquiv_boundary (x₀ : X) :
    puncturedEquiv x₀ boundary = x₀ :=
  rfl

@[simp, grind =]
theorem puncturedEquiv_symm_self (x₀ : X) :
    (puncturedEquiv x₀).symm x₀ = boundary := by
  classical
  change (if hy : x₀ = x₀ then boundary else ofMem ⟨x₀, hy⟩) = boundary
  simp

@[simp]
theorem puncturedEquiv_symm_of_ne {x₀ y : X} (hy : y ≠ x₀) :
    (puncturedEquiv x₀).symm y = ofMem ⟨y, hy⟩ := by
  classical
  change (if h : y = x₀ then boundary else ofMem ⟨y, h⟩) = ofMem ⟨y, hy⟩
  simp [hy]

end Punctured

/-- For every dimension $n \in \mathbb{N}$, the one-point shortcut completion of punctured
Euclidean space $\mathbb{R}^n \setminus \{0\}$ is isometrically equivalent to $\mathbb{R}^n$. -/
@[expose]
noncomputable def puncturedEuclideanEquiv (n : ℕ) :
    ShortcutSpace (({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
  puncturedEquiv (0 : EuclideanSpace ℝ (Fin n))

@[simp, grind =]
theorem puncturedEuclideanEquiv_ofMem (n : ℕ)
    (x : ↑({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ) :
    puncturedEuclideanEquiv n (ofMem x) = x.val :=
  rfl

@[simp, grind =]
theorem puncturedEuclideanEquiv_boundary (n : ℕ) :
    puncturedEuclideanEquiv n boundary = 0 :=
  rfl

end ShortcutSpace

end ConcreteModels

end Metric
