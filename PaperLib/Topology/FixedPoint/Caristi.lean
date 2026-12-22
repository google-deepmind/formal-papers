module

public import PaperLib.Topology.FixedPoint.Nadler

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Caristi's Fixed-Point Theorem and Pasicki's Multivalued Variational Tool

This module develops Caristi's dissipative fixed-point theorem on nonempty complete metric spaces,
Pasicki's multivalued Caristi variational fixed-point principle for correspondences
$F : X \to \mathcal{P}(Y)$ along an arbitrary map $\iota : X \to Y$, clean specializations to
self-correspondences (`Function.IsMultivaluedFixedPt`), metric subspaces, positively scaled
distances, and point-to-set infimum distances (`Metric.infDist`), direct completeness-free
equivalence bridges between single-valued and multivalued Caristi principles on arbitrary metric
spaces, and concrete `[Nontrivial]` non-vacuity and hypothesis-sharpness witnesses on $\mathbb{R}$,
$[0, 1]$, and $(0, \infty)$.

## Main declarations

- `Metric.exists_fixedPt_and_add_dist_le_of_dist_le_sub`, `Metric.exists_fixedPt_of_dist_le_sub`,
  `Metric.exists_fixedPt_of_dist_le_sub_of_nonneg`: localized, bounded-below, and nonnegative forms
  of Caristi's single-valued fixed-point theorem on complete metric spaces.
- `Metric.exists_mem_of_forall_notMem_exists_ne_mul_dist_le_sub`,
  `Metric.exists_mem_of_forall_notMem_exists_ne_dist_le_sub`,
  `Metric.exists_mem_of_forall_notMem_exists_ne_dist_le_sub_of_nonneg`: Pasicki's multivalued
  Caristi variational principle for $\iota : X \to Y$ and $F : X \to \mathcal{P}(Y)$.
- `Metric.exists_coe_mem_of_forall_notMem_exists_ne_dist_le_sub`,
  `Metric.exists_mem_of_forall_notMem_exists_ne_dist_le_infDist_sub`,
  `Metric.exists_mem_of_forall_notMem_exists_ne_mul_dist_le_infDist_sub`,
  `Metric.exists_fixedPt_multivalued_caristi`,
  `Metric.exists_fixedPt_multivalued_caristi_of_nonneg`,
  `Metric.exists_fixedPt_multivalued_of_forall_exists_mem_dist_le_sub`: specializations to
  subsets, point-to-set infimum distances, and multivalued fixed points.
- `Metric.forall_notMem_singleton_exists_ne_dist_le_sub`,
  `Metric.exists_fixedPt_of_multivalued_caristi`, `Metric.exists_mem_of_singleValued_caristi`,
  `Metric.exists_mem_of_singleValued_caristi_nonneg`,
  `Metric.multivalued_caristi_iff_singleValued_caristi`,
  `Metric.singleValued_caristi_bddBelow_iff_nonneg`: direct logical equivalence between
  Caristi's single-valued fixed-point theorem and Pasicki's multivalued variational principle.
- `Metric.caristiDiscontinuousMap`, `Metric.caristiDiscontinuousPotential`,
  `Metric.caristiIncompleteMap`, `Metric.caristiIncompletePotential`,
  `Metric.exists_nontrivial_caristi_witness`,
  `Metric.exists_nontrivial_caristi_no_fixedPt_without_bddBelow`,
  `Metric.exists_nontrivial_caristi_no_fixedPt_without_lsc`,
  `Metric.exists_nontrivial_caristi_no_fixedPt_without_completeSpace`: `[Nontrivial]` positive and
  hypothesis-sharpness witnesses on $\mathbb{R}$, $[0, 1]$, and $(0, \infty)$.

## References

* Lech Pasicki, *Contractions, inwardness, tool theorems*, arXiv:2104.12393 (2021) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open Set
open scoped Topology

namespace Metric

/-! ### Single-Valued Caristi Fixed-Point Theorem -/

section SingleValuedLocalized

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {g : X → X} {φ : X → ℝ}

/-- **Caristi's Fixed-Point Theorem** (localized form): on a complete metric space $X$, if
$\varphi : X \to \mathbb{R}$ is lower semicontinuous and bounded below and $g : X \to X$ satisfies
$d(x, g(x)) \le \varphi(x) - \varphi(g(x))$ for every $x \in X$, then for every starting point
$x_0 \in X$ there exists a fixed point $x \in X$ of $g$ satisfying
$\varphi(x) + d(x, x_0) \le \varphi(x_0)$. -/
theorem exists_fixedPt_and_add_dist_le_of_dist_le_sub (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (Set.range φ)) (hg : ∀ x, dist x (g x) ≤ φ x - φ (g x)) (x₀ : X) :
    ∃ x : X, Function.IsFixedPt g x ∧ φ x + dist x x₀ ≤ φ x₀ := by
  obtain ⟨x, hle, hmin⟩ := hφ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd one_pos x₀
  rw [one_mul] at hle
  refine ⟨x, ?_, hle⟩
  rw [Function.IsFixedPt]
  by_contra hne
  have hlt : φ x < φ (g x) + 1 * dist (g x) x := hmin (g x) hne
  have hdist : dist x (g x) ≤ φ x - φ (g x) := hg x
  rw [one_mul, dist_comm] at hlt
  linarith

end SingleValuedLocalized

section SingleValuedCaristi

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {g : X → X} {φ : X → ℝ}

/-- **Caristi's Fixed-Point Theorem**: on a nonempty complete metric space $X$, if
$\varphi : X \to \mathbb{R}$ is lower semicontinuous and bounded below and $g : X \to X$ satisfies
$d(x, g(x)) \le \varphi(x) - \varphi(g(x))$ for all $x \in X$, then $g$ admits at least one fixed
point $x \in X$. -/
theorem exists_fixedPt_of_dist_le_sub (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (Set.range φ)) (hg : ∀ x, dist x (g x) ≤ φ x - φ (g x)) :
    ∃ x : X, Function.IsFixedPt g x := by
  let ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, hx, -⟩ := exists_fixedPt_and_add_dist_le_of_dist_le_sub hφ hbdd hg x₀
  exact ⟨x, hx⟩

/-- **Caristi's Fixed-Point Theorem** (nonnegative potential specialization): on a nonempty
complete metric space $X$, if $\varphi : X \to \mathbb{R}$ is lower semicontinuous with
$0 \le \varphi(x)$ for all $x \in X$ and $d(x, g(x)) \le \varphi(x) - \varphi(g(x))$ for all
$x \in X$, then $g$ admits at least one fixed point $x \in X$. -/
theorem exists_fixedPt_of_dist_le_sub_of_nonneg (hφ : LowerSemicontinuous φ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hg : ∀ x, dist x (g x) ≤ φ x - φ (g x)) :
    ∃ x : X, Function.IsFixedPt g x :=
  exists_fixedPt_of_dist_le_sub hφ ⟨0, forall_mem_range.mpr hφ_nonneg⟩ hg

end SingleValuedCaristi

/-! ### Pasicki's Multivalued Caristi Variational Principle and Specializations -/

section MultivaluedCaristiTool

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]

/-- **Multivalued Caristi--Pasicki Variational Principle** (positively scaled distance form): on a
nonempty complete metric space $X$, let $\iota : X \to Y$, $F : X \to \mathcal{P}(Y)$, $c > 0$, and
$\varphi : X \to \mathbb{R}$ be lower semicontinuous and bounded below. If every $x \in X$ with
$\iota(x) \notin F(x)$ admits $z \in X$ with $z \ne x$ and
$c \, d(x, z) \le \varphi(x) - \varphi(z)$, then there exists $x \in X$ with $\iota(x) \in F(x)$. -/
theorem exists_mem_of_forall_notMem_exists_ne_mul_dist_le_sub {Y : Type*} {ι : X → Y}
    {F : X → Set Y} {φ : X → ℝ} {c : ℝ} (hc : 0 < c) (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (Set.range φ))
    (hF : ∀ x : X, ι x ∉ F x → ∃ z : X, z ≠ x ∧ c * dist x z ≤ φ x - φ z) :
    ∃ x : X, ι x ∈ F x := by
  let ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, -, hmin⟩ := hφ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd hc x₀
  refine ⟨x, ?_⟩
  by_contra hxF
  obtain ⟨z, hzx, hdist⟩ := hF x hxF
  have hlt : φ x < φ z + c * dist z x := hmin z hzx
  rw [dist_comm] at hlt
  linarith

/-- **Multivalued Caristi--Pasicki Variational Principle**: on a nonempty complete metric space $X$,
let $\iota : X \to Y$, $F : X \to \mathcal{P}(Y)$, and $\varphi : X \to \mathbb{R}$ be lower
semicontinuous and bounded below. If every $x \in X$ with $\iota(x) \notin F(x)$ admits $z \in X$
with $z \ne x$ and $d(x, z) \le \varphi(x) - \varphi(z)$, then there exists $x \in X$ such that
$\iota(x) \in F(x)$. -/
theorem exists_mem_of_forall_notMem_exists_ne_dist_le_sub {Y : Type*} {ι : X → Y}
    {F : X → Set Y} {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    (hF : ∀ x : X, ι x ∉ F x → ∃ z : X, z ≠ x ∧ dist x z ≤ φ x - φ z) :
    ∃ x : X, ι x ∈ F x := by
  refine exists_mem_of_forall_notMem_exists_ne_mul_dist_le_sub one_pos hφ hbdd fun x hx ↦ ?_
  obtain ⟨z, hzx, hdist⟩ := hF x hx
  exact ⟨z, hzx, by simpa only [one_mul] using hdist⟩

/-- Nonnegative potential specialization of
`Metric.exists_mem_of_forall_notMem_exists_ne_dist_le_sub`. -/
theorem exists_mem_of_forall_notMem_exists_ne_dist_le_sub_of_nonneg {Y : Type*} {ι : X → Y}
    {F : X → Set Y} {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hF : ∀ x : X, ι x ∉ F x → ∃ z : X, z ≠ x ∧ dist x z ≤ φ x - φ z) :
    ∃ x : X, ι x ∈ F x :=
  exists_mem_of_forall_notMem_exists_ne_dist_le_sub hφ ⟨0, forall_mem_range.mpr hφ_nonneg⟩ hF

/-- Point-to-set infimum-distance specialization of Pasicki's multivalued Caristi principle: if
$x \mapsto d(\iota(x), F(x))$ is lower semicontinuous on the nonempty complete metric space $X$ and
every $x \in X$ with $\iota(x) \notin F(x)$ admits $z \ne x$ with
$d(x, z) \le d(\iota(x), F(x)) - d(\iota(z), F(z))$, then there exists $x \in X$ with
$\iota(x) \in F(x)$. -/
theorem exists_mem_of_forall_notMem_exists_ne_dist_le_infDist_sub {Y : Type*}
    [PseudoMetricSpace Y] {ι : X → Y} {F : X → Set Y}
    (hlsc : LowerSemicontinuous (fun x ↦ infDist (ι x) (F x)))
    (hF : ∀ x : X, ι x ∉ F x →
      ∃ z : X, z ≠ x ∧ dist x z ≤ infDist (ι x) (F x) - infDist (ι z) (F z)) :
    ∃ x : X, ι x ∈ F x :=
  exists_mem_of_forall_notMem_exists_ne_dist_le_sub_of_nonneg hlsc (fun _ ↦ infDist_nonneg) hF

/-- Positively scaled point-to-set infimum-distance specialization of Pasicki's multivalued Caristi
principle with slope constant $c > 0$. -/
theorem exists_mem_of_forall_notMem_exists_ne_mul_dist_le_infDist_sub {Y : Type*}
    [PseudoMetricSpace Y] {ι : X → Y} {F : X → Set Y} {c : ℝ} (hc : 0 < c)
    (hlsc : LowerSemicontinuous (fun x ↦ infDist (ι x) (F x)))
    (hF : ∀ x : X, ι x ∉ F x →
      ∃ z : X, z ≠ x ∧ c * dist x z ≤ infDist (ι x) (F x) - infDist (ι z) (F z)) :
    ∃ x : X, ι x ∈ F x :=
  exists_mem_of_forall_notMem_exists_ne_mul_dist_le_sub hc hlsc
    ⟨0, forall_mem_range.mpr (fun _ ↦ infDist_nonneg)⟩ hF

/-- Self-correspondence specialization of Pasicki's multivalued Caristi principle ($\iota =
\mathrm{id}_X$): if $\varphi : X \to \mathbb{R}$ is lower semicontinuous and bounded below on a
nonempty complete metric space $X$ and every $x \notin F(x)$ admits $z \ne x$ with
$d(x, z) \le \varphi(x) - \varphi(z)$, then $F$ admits a multivalued fixed point
`Function.IsMultivaluedFixedPt F x`. -/
theorem exists_fixedPt_multivalued_caristi {F : X → Set X} {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    (hF : ∀ x : X, x ∉ F x → ∃ z : X, z ≠ x ∧ dist x z ≤ φ x - φ z) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x := by
  obtain ⟨x, hx⟩ :=
    exists_mem_of_forall_notMem_exists_ne_dist_le_sub (ι := fun x ↦ x) hφ hbdd hF
  exact ⟨x, Function.isMultivaluedFixedPt_iff.mpr hx⟩

/-- Nonnegative potential specialization of `Metric.exists_fixedPt_multivalued_caristi`. -/
theorem exists_fixedPt_multivalued_caristi_of_nonneg {F : X → Set X} {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hF : ∀ x : X, x ∉ F x → ∃ z : X, z ≠ x ∧ dist x z ≤ φ x - φ z) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x :=
  exists_fixedPt_multivalued_caristi hφ ⟨0, forall_mem_range.mpr hφ_nonneg⟩ hF

/-- Classical multivalued Caristi fixed-point theorem: if $\varphi : X \to \mathbb{R}$ is lower
semicontinuous and bounded below on a nonempty complete metric space $X$ and every $x \in X$ admits
$z \in F(x)$ with $d(x, z) \le \varphi(x) - \varphi(z)$, then $F$ admits a multivalued fixed point
`Function.IsMultivaluedFixedPt F x`. -/
theorem exists_fixedPt_multivalued_of_forall_exists_mem_dist_le_sub {F : X → Set X} {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    (hF : ∀ x : X, ∃ z ∈ F x, dist x z ≤ φ x - φ z) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x := by
  refine exists_fixedPt_multivalued_caristi hφ hbdd fun x hxF ↦ ?_
  obtain ⟨z, hzF, hdist⟩ := hF x
  exact ⟨z, fun hzx ↦ hxF (hzx ▸ hzF), hdist⟩

end MultivaluedCaristiTool

section SubtypeInclusionSpecialization

variable {Y : Type*} {s : Set Y} [MetricSpace s] [CompleteSpace s] [Nonempty s]

/-- Subset-inclusion specialization of Pasicki's multivalued Caristi principle: if $s \subseteq Y$
carries a nonempty complete metric space structure, $\varphi : s \to \mathbb{R}$ is lower
semicontinuous and bounded below, and every $x \in s$ with $x \notin F(x)$ admits $z \in s$ with
$z \ne x$ and $d(x, z) \le \varphi(x) - \varphi(z)$, then there exists $x \in s$ with
$(x : Y) \in F(x)$. -/
theorem exists_coe_mem_of_forall_notMem_exists_ne_dist_le_sub {F : s → Set Y} {φ : s → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    (hF : ∀ x : s, (x : Y) ∉ F x → ∃ z : s, z ≠ x ∧ dist x z ≤ φ x - φ z) :
    ∃ x : s, (x : Y) ∈ F x :=
  exists_mem_of_forall_notMem_exists_ne_dist_le_sub (ι := Subtype.val) hφ hbdd hF

end SubtypeInclusionSpecialization

/-! ### Direct Equivalence Between Single-Valued and Multivalued Caristi Principles -/

section CaristiEquivalence

variable {X : Type*} [MetricSpace X]

/-- Singleton reduction: if $g : X \to X$ satisfies $d(x, g(x)) \le \varphi(x) - \varphi(g(x))$ for
all $x \in X$, then the singleton correspondence $F(x) = \{g(x)\}$ satisfies Pasicki's strict
step condition $x \notin F(x) \implies \exists z \ne x,\, d(x, z) \le \varphi(x) - \varphi(z)$. -/
theorem forall_notMem_singleton_exists_ne_dist_le_sub {g : X → X} {φ : X → ℝ}
    (hg : ∀ x, dist x (g x) ≤ φ x - φ (g x)) (x : X) (hx : x ∉ ({g x} : Set X)) :
    ∃ z : X, z ≠ x ∧ dist x z ≤ φ x - φ z :=
  ⟨g x, fun h ↦ hx h.symm, hg x⟩

/-- **Direct bridge (multivalued Caristi implies single-valued Caristi)**: on any metric space $X$
(without assuming completeness), Pasicki's multivalued Caristi principle for self-correspondences
implies Caristi's single-valued fixed-point theorem via $F(x) = \{g(x)\}$. -/
theorem exists_fixedPt_of_multivalued_caristi
    (htool : ∀ (ψ : X → ℝ), LowerSemicontinuous ψ → BddBelow (Set.range ψ) →
      ∀ (F : X → Set X), (∀ x : X, x ∉ F x → ∃ z : X, z ≠ x ∧ dist x z ≤ ψ x - ψ z) →
        ∃ x : X, Function.IsMultivaluedFixedPt F x)
    {g : X → X} {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (Set.range φ))
    (hg : ∀ x, dist x (g x) ≤ φ x - φ (g x)) :
    ∃ x : X, Function.IsFixedPt g x := by
  obtain ⟨x, hx⟩ := htool φ hφ hbdd (fun y ↦ {g y})
    (forall_notMem_singleton_exists_ne_dist_le_sub hg)
  exact ⟨x, Function.isMultivaluedFixedPt_singleton_iff.mp hx⟩

/-- **Direct bridge (single-valued Caristi implies Pasicki's multivalued principle)**: on any metric
space $X$ (without assuming completeness), Caristi's bounded-below single-valued fixed-point
principle implies `exists_mem_of_forall_notMem_exists_ne_dist_le_sub` for arbitrary target types $Y$
and maps $\iota : X \to Y$ via classical choice when assuming $\forall x,\, \iota(x) \notin F(x)$
for contradiction. -/
theorem exists_mem_of_singleValued_caristi
    (hcar : ∀ (ψ : X → ℝ), LowerSemicontinuous ψ → BddBelow (Set.range ψ) →
      ∀ (g : X → X), (∀ x, dist x (g x) ≤ ψ x - ψ (g x)) → ∃ x : X, Function.IsFixedPt g x)
    {Y : Type*} {ι : X → Y} {F : X → Set Y} {φ : X → ℝ} (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (Set.range φ))
    (hF : ∀ x : X, ι x ∉ F x → ∃ z : X, z ≠ x ∧ dist x z ≤ φ x - φ z) :
    ∃ x : X, ι x ∈ F x := by
  classical
  by_contra! hno
  choose g hg_ne hg_dist using fun x ↦ hF x (hno x)
  obtain ⟨x, hx⟩ := hcar φ hφ hbdd g hg_dist
  exact hg_ne x hx.eq

/-- **Direct bridge (nonnegative single-valued Caristi implies Pasicki's bounded-below multivalued
principle)**: on any metric space $X$ (without assuming completeness), Caristi's nonnegative
single-valued fixed-point principle implies `exists_mem_of_forall_notMem_exists_ne_dist_le_sub` by
shifting $\varphi$ by a lower bound and selecting a fixed-point-free Caristi map via classical
choice if $\forall x,\, \iota(x) \notin F(x)$. -/
theorem exists_mem_of_singleValued_caristi_nonneg
    (hcar : ∀ (ψ : X → ℝ), LowerSemicontinuous ψ → (∀ x, 0 ≤ ψ x) →
      ∀ (g : X → X), (∀ x, dist x (g x) ≤ ψ x - ψ (g x)) → ∃ x : X, Function.IsFixedPt g x)
    {Y : Type*} {ι : X → Y} {F : X → Set Y} {φ : X → ℝ} (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (Set.range φ))
    (hF : ∀ x : X, ι x ∉ F x → ∃ z : X, z ≠ x ∧ dist x z ≤ φ x - φ z) :
    ∃ x : X, ι x ∈ F x := by
  refine exists_mem_of_singleValued_caristi (fun ψ hψ hψ_bdd g hg ↦ ?_) hφ hbdd hF
  obtain ⟨B, hB⟩ := hψ_bdd
  let η : X → ℝ := fun x ↦ ψ x + (-B)
  have hη_lsc : LowerSemicontinuous η := hψ.add continuous_const.lowerSemicontinuous
  have hη_nonneg : ∀ x, 0 ≤ η x := fun x ↦ by
    dsimp [η]
    linarith [hB (mem_range_self x)]
  have hg_η : ∀ x, dist x (g x) ≤ η x - η (g x) := fun x ↦ by
    dsimp [η]
    linarith [hg x]
  exact hcar η hη_lsc hη_nonneg g hg_η

/-- Logical equivalence on any metric space $X$ between Pasicki's multivalued Caristi principle for
self-correspondences and Caristi's bounded-below single-valued fixed-point principle. -/
theorem multivalued_caristi_iff_singleValued_caristi :
    (∀ (φ : X → ℝ), LowerSemicontinuous φ → BddBelow (Set.range φ) →
      ∀ (F : X → Set X), (∀ x : X, x ∉ F x → ∃ z : X, z ≠ x ∧ dist x z ≤ φ x - φ z) →
        ∃ x : X, Function.IsMultivaluedFixedPt F x) ↔
    (∀ (φ : X → ℝ), LowerSemicontinuous φ → BddBelow (Set.range φ) →
      ∀ (g : X → X), (∀ x, dist x (g x) ≤ φ x - φ (g x)) →
        ∃ x : X, Function.IsFixedPt g x) := by
  refine ⟨fun htool φ hφ hbdd g hg ↦ exists_fixedPt_of_multivalued_caristi htool hφ hbdd hg,
    fun hcar φ hφ hbdd F hF ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_mem_of_singleValued_caristi hcar (ι := fun x ↦ x) hφ hbdd hF
  exact ⟨x, Function.isMultivaluedFixedPt_iff.mpr hx⟩

/-- Logical equivalence on any metric space $X$ between the bounded-below and nonnegative forms of
Caristi's single-valued fixed-point principle. -/
theorem singleValued_caristi_bddBelow_iff_nonneg :
    (∀ (φ : X → ℝ), LowerSemicontinuous φ → BddBelow (Set.range φ) →
      ∀ (g : X → X), (∀ x, dist x (g x) ≤ φ x - φ (g x)) →
        ∃ x : X, Function.IsFixedPt g x) ↔
    (∀ (φ : X → ℝ), LowerSemicontinuous φ → (∀ x, 0 ≤ φ x) →
      ∀ (g : X → X), (∀ x, dist x (g x) ≤ φ x - φ (g x)) →
        ∃ x : X, Function.IsFixedPt g x) := by
  refine ⟨fun hcar φ hφ hφ_nonneg g hg ↦
    hcar φ hφ ⟨0, forall_mem_range.mpr hφ_nonneg⟩ g hg,
    fun hcar φ hφ hbdd g hg ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_mem_of_singleValued_caristi_nonneg hcar (ι := id)
    (F := fun y ↦ {g y}) hφ hbdd (forall_notMem_singleton_exists_ne_dist_le_sub hg)
  exact ⟨x, hx.symm⟩

end CaristiEquivalence

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses on `[Nontrivial]` Spaces -/

section Witnesses

/-! #### Positive Witness on $\mathbb{R}$ ($g(x) = x / 2$, $\varphi(x) = 2|x|$) -/

/-- Continuity of the Caristi potential $\varphi(x) = 2|x|$ on $\mathbb{R}$. -/
theorem continuous_two_mul_abs : Continuous (fun x : ℝ ↦ 2 * |x|) :=
  continuous_const.mul continuous_abs

/-- Lower semicontinuity of the Caristi potential $\varphi(x) = 2|x|$ on $\mathbb{R}$. -/
theorem lowerSemicontinuous_two_mul_abs : LowerSemicontinuous (fun x : ℝ ↦ 2 * |x|) :=
  continuous_two_mul_abs.lowerSemicontinuous

/-- Boundedness below of $\varphi(x) = 2|x|$ on $\mathbb{R}$. -/
theorem bddBelow_two_mul_abs : BddBelow (Set.range (fun x : ℝ ↦ 2 * |x|)) :=
  ⟨0, forall_mem_range.mpr fun x ↦ mul_nonneg zero_le_two (abs_nonneg x)⟩

/-- The halving map $g(x) = x / 2$ and potential $\varphi(x) = 2|x|$ on $\mathbb{R}$ satisfy
Caristi's dissipative inequality $d(x, x / 2) \le 2|x| - 2|x / 2|$. -/
theorem dist_half_le_two_mul_abs_sub (x : ℝ) :
    dist x (x / 2) ≤ 2 * |x| - 2 * |x / 2| := by
  rw [Real.dist_eq]
  have hsub : x - x / 2 = x / 2 := by ring
  have habs : |x / 2| = |x| / 2 := by rw [abs_div, abs_two]
  rw [hsub, habs]
  linarith [abs_nonneg x]

/-- Zero is a fixed point of $g(x) = x / 2$ on $\mathbb{R}$. -/
theorem isFixedPt_half_zero : Function.IsFixedPt (fun x : ℝ ↦ x / 2) 0 := by
  simp [Function.IsFixedPt]

/-- Non-vacuity witness for `Metric.exists_fixedPt_of_dist_le_sub` on the nontrivial complete
metric space $\mathbb{R}$ via $g(x) = x / 2$ and $\varphi(x) = 2|x|$. -/
theorem exists_nontrivial_caristi_witness :
    ∃ (g : ℝ → ℝ) (φ : ℝ → ℝ),
      g ≠ id ∧ Continuous φ ∧ LowerSemicontinuous φ ∧ BddBelow (Set.range φ) ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x, dist x (g x) ≤ φ x - φ (g x)) ∧
      ∃ x : ℝ, Function.IsFixedPt g x := by
  refine ⟨fun x ↦ x / 2, fun x ↦ 2 * |x|, ?_, continuous_two_mul_abs,
    lowerSemicontinuous_two_mul_abs, bddBelow_two_mul_abs,
    fun x ↦ mul_nonneg zero_le_two (abs_nonneg x), dist_half_le_two_mul_abs_sub,
    exists_fixedPt_of_dist_le_sub lowerSemicontinuous_two_mul_abs bddBelow_two_mul_abs
      dist_half_le_two_mul_abs_sub⟩
  intro heq
  have h1 : (1 : ℝ) / 2 = 1 := congrFun heq 1
  norm_num at h1

/-- Non-vacuity witness for `Metric.exists_fixedPt_multivalued_caristi` on $\mathbb{R}$ via the
non-singleton correspondence $F(x) = \overline{B}(0, |x| / 2)$ and $\varphi(x) = 2|x|$. -/
theorem exists_nontrivial_multivalued_caristi_witness :
    ∃ (F : ℝ → Set ℝ) (φ : ℝ → ℝ),
      (∃ x : ℝ, (F x).Nontrivial) ∧ LowerSemicontinuous φ ∧ BddBelow (Set.range φ) ∧
      (∀ x : ℝ, x ∉ F x → ∃ z : ℝ, z ≠ x ∧ dist x z ≤ φ x - φ z) ∧
      ∃ x : ℝ, Function.IsMultivaluedFixedPt F x := by
  let F : ℝ → Set ℝ := fun x ↦ closedBall 0 (|x| / 2)
  let φ : ℝ → ℝ := fun x ↦ 2 * |x|
  have hnt : (F 2).Nontrivial := by
    refine ⟨0, ?_, 1, ?_, zero_ne_one⟩ <;> norm_num [F, mem_closedBall, Real.dist_eq]
  have hstep : ∀ x : ℝ, x ∉ F x → ∃ z : ℝ, z ≠ x ∧ dist x z ≤ φ x - φ z := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (by simp [F])
    refine ⟨0, hx0.symm, ?_⟩
    simp only [Real.dist_eq, sub_zero, φ, abs_zero, mul_zero]
    linarith [abs_nonneg x]
  exact ⟨F, φ, ⟨2, hnt⟩, lowerSemicontinuous_two_mul_abs, bddBelow_two_mul_abs, hstep,
    exists_fixedPt_multivalued_caristi lowerSemicontinuous_two_mul_abs bddBelow_two_mul_abs hstep⟩

/-! #### Sharpness Without `BddBelow` on $\mathbb{R}$ ($g(x) = x + 1$, $\varphi(x) = -x$) -/

/-- Continuity of the unbounded potential $\varphi(x) = -x$ on $\mathbb{R}$. -/
theorem continuous_neg_real : Continuous (fun x : ℝ ↦ -x) := continuous_neg

/-- Lower semicontinuity of the unbounded potential $\varphi(x) = -x$ on $\mathbb{R}$. -/
theorem lowerSemicontinuous_neg_real : LowerSemicontinuous (fun x : ℝ ↦ -x) :=
  continuous_neg_real.lowerSemicontinuous

/-- The potential $\varphi(x) = -x$ on $\mathbb{R}$ is not bounded below. -/
theorem not_bddBelow_range_neg_real : ¬ BddBelow (Set.range (fun x : ℝ ↦ -x)) := by
  rintro ⟨B, hB⟩
  have hle : B ≤ -(1 - B) := hB (mem_range_self (1 - B))
  linarith

/-- On $\mathbb{R}$, the translation $g(x) = x + 1$ and potential $\varphi(x) = -x$ satisfy
$d(x, x + 1) \le (-x) - (-(x + 1))$. -/
theorem dist_add_one_le_neg_sub (x : ℝ) : dist x (x + 1) ≤ (-x) - (-(x + 1)) := by
  rw [Real.dist_eq]
  have hsub : x - (x + 1) = -1 := by ring
  rw [hsub, abs_neg, abs_one]
  linarith

/-- The translation $g(x) = x + 1$ on $\mathbb{R}$ admits no fixed point. -/
theorem not_isFixedPt_add_one (x : ℝ) : ¬ Function.IsFixedPt (fun y : ℝ ↦ y + 1) x := by
  rw [Function.IsFixedPt]
  linarith

/-- Sharpness of `BddBelow` in Caristi's theorem on the nontrivial complete metric space
$\mathbb{R}$: $g(x) = x + 1$ and $\varphi(x) = -x$ satisfy continuity (hence lower
semicontinuity) and $d(x, g(x)) \le \varphi(x) - \varphi(g(x))$ everywhere, yet $\varphi$ is not
bounded below and $g$ has no fixed point. -/
theorem exists_nontrivial_caristi_no_fixedPt_without_bddBelow :
    ∃ (g : ℝ → ℝ) (φ : ℝ → ℝ),
      Continuous φ ∧ LowerSemicontinuous φ ∧ ¬ BddBelow (Set.range φ) ∧
      (∀ x, dist x (g x) ≤ φ x - φ (g x)) ∧
      (∀ x, ¬ Function.IsFixedPt g x) ∧
      ¬ ∃ x : ℝ, Function.IsMultivaluedFixedPt (fun y ↦ {g y}) x := by
  refine ⟨fun x ↦ x + 1, fun x ↦ -x, continuous_neg_real, lowerSemicontinuous_neg_real,
    not_bddBelow_range_neg_real, dist_add_one_le_neg_sub, not_isFixedPt_add_one, ?_⟩
  rintro ⟨x, hx⟩
  exact not_isFixedPt_add_one x (Function.isMultivaluedFixedPt_singleton_iff.mp hx)

/-! #### Sharpness Without `LowerSemicontinuous` on $[0, 1]$ -/

/-- Fixed-point-free self-map on the compact complete interval $[0, 1]$ sending $x > 0$ to $x / 2$
and $0$ to $1$, witnessing the necessity of lower semicontinuity in Caristi's theorem. -/
noncomputable def caristiDiscontinuousMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (0 : ℝ) < x then ⟨(x : ℝ) / 2, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩
  else ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-- Definitional unfolding of `Metric.caristiDiscontinuousMap`. -/
lemma caristiDiscontinuousMap_def (x : Set.Icc (0 : ℝ) 1) :
    caristiDiscontinuousMap x =
      if (0 : ℝ) < x then ⟨(x : ℝ) / 2, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩
      else ⟨1, right_mem_Icc.mpr zero_le_one⟩ := rfl

/-- Evaluation of `Metric.caristiDiscontinuousMap` at the left endpoint $0 \in [0, 1]$. -/
@[simp, grind =]
lemma caristiDiscontinuousMap_zero :
    caristiDiscontinuousMap 0 = 1 := by
  ext
  simp [caristiDiscontinuousMap]

/-- Evaluation of `Metric.caristiDiscontinuousMap` at $x \in (0, 1]$. -/
lemma coe_caristiDiscontinuousMap_of_pos {x : Set.Icc (0 : ℝ) 1} (hx : (0 : ℝ) < x) :
    (caristiDiscontinuousMap x : ℝ) = (x : ℝ) / 2 := by
  simp [caristiDiscontinuousMap, hx]

/-- Nonnegative potential on $[0, 1]$ taking value $2x$ for $x > 0$ and $4$ at $x = 0$, which fails
lower semicontinuity at $0$. -/
noncomputable def caristiDiscontinuousPotential (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  if (0 : ℝ) < x then 2 * (x : ℝ) else 4

/-- Definitional unfolding of `Metric.caristiDiscontinuousPotential`. -/
lemma caristiDiscontinuousPotential_def (x : Set.Icc (0 : ℝ) 1) :
    caristiDiscontinuousPotential x = if (0 : ℝ) < x then 2 * (x : ℝ) else 4 := rfl

/-- Evaluation of `Metric.caristiDiscontinuousPotential` at $0 \in [0, 1]$. -/
@[simp, grind =]
lemma caristiDiscontinuousPotential_zero :
    caristiDiscontinuousPotential 0 = 4 := by
  simp [caristiDiscontinuousPotential]

/-- Evaluation of `Metric.caristiDiscontinuousPotential` at $x \in (0, 1]$. -/
lemma caristiDiscontinuousPotential_of_pos {x : Set.Icc (0 : ℝ) 1} (hx : (0 : ℝ) < x) :
    caristiDiscontinuousPotential x = 2 * (x : ℝ) := by
  simp [caristiDiscontinuousPotential, hx]

/-- `Metric.caristiDiscontinuousPotential` is nonnegative everywhere on $[0, 1]$. -/
theorem caristiDiscontinuousPotential_nonneg (x : Set.Icc (0 : ℝ) 1) :
    0 ≤ caristiDiscontinuousPotential x := by
  rw [caristiDiscontinuousPotential_def]
  split_ifs with hx
  · positivity
  · norm_num

/-- `Metric.caristiDiscontinuousPotential` is bounded below on $[0, 1]$. -/
theorem bddBelow_caristiDiscontinuousPotential :
    BddBelow (Set.range caristiDiscontinuousPotential) :=
  ⟨0, forall_mem_range.mpr caristiDiscontinuousPotential_nonneg⟩

/-- On $[0, 1]$, `Metric.caristiDiscontinuousMap` and `Metric.caristiDiscontinuousPotential` satisfy
Caristi's dissipative inequality $d(x, g(x)) \le \varphi(x) - \varphi(g(x))$ everywhere. -/
theorem dist_caristiDiscontinuousMap_le_sub (x : Set.Icc (0 : ℝ) 1) :
    dist x (caristiDiscontinuousMap x) ≤
      caristiDiscontinuousPotential x -
        caristiDiscontinuousPotential (caristiDiscontinuousMap x) := by
  by_cases hx : (0 : ℝ) < x
  · have hgx_coe : (caristiDiscontinuousMap x : ℝ) = (x : ℝ) / 2 :=
      coe_caristiDiscontinuousMap_of_pos hx
    have hgx_pos : (0 : ℝ) < caristiDiscontinuousMap x := by
      rw [hgx_coe]
      exact half_pos hx
    rw [Subtype.dist_eq, Real.dist_eq, hgx_coe, caristiDiscontinuousPotential_of_pos hx,
      caristiDiscontinuousPotential_of_pos hgx_pos, hgx_coe]
    have hsub : (x : ℝ) - (x : ℝ) / 2 = (x : ℝ) / 2 := by ring
    rw [hsub, abs_of_pos (half_pos hx)]
    linarith
  · have hx0 : (x : ℝ) = 0 := le_antisymm (not_lt.mp hx) x.property.1
    have hx_eq : x = 0 := Subtype.ext hx0
    subst hx_eq
    have h1_pos : (0 : ℝ) < (1 : Set.Icc (0 : ℝ) 1) := zero_lt_one
    rw [caristiDiscontinuousMap_zero, caristiDiscontinuousPotential_zero,
      caristiDiscontinuousPotential_of_pos h1_pos, Subtype.dist_eq, Real.dist_eq]
    norm_num

/-- `Metric.caristiDiscontinuousMap` admits no fixed point on $[0, 1]$. -/
theorem not_isFixedPt_caristiDiscontinuousMap (x : Set.Icc (0 : ℝ) 1) :
    ¬ Function.IsFixedPt caristiDiscontinuousMap x := by
  intro hfix
  have hval : (caristiDiscontinuousMap x : ℝ) = (x : ℝ) := congrArg Subtype.val hfix.eq
  by_cases hx : (0 : ℝ) < x
  · rw [coe_caristiDiscontinuousMap_of_pos hx] at hval
    linarith
  · have hx0 : (x : ℝ) = 0 := le_antisymm (not_lt.mp hx) x.property.1
    have hx_eq : x = 0 := Subtype.ext hx0
    subst hx_eq
    rw [caristiDiscontinuousMap_zero] at hval
    norm_num at hval

/-- `Metric.caristiDiscontinuousPotential` is not lower semicontinuous on $[0, 1]$. -/
theorem not_lowerSemicontinuous_caristiDiscontinuousPotential :
    ¬ LowerSemicontinuous caristiDiscontinuousPotential := by
  intro hlsc
  let x₀ : Set.Icc (0 : ℝ) 1 := 0
  have hlt : (3 : ℝ) < caristiDiscontinuousPotential x₀ := by
    rw [caristiDiscontinuousPotential_zero]
    norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlsc x₀ 3 hlt)
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  let y : Set.Icc (0 : ℝ) 1 := ⟨t, ⟨ht_pos.le, by linarith⟩⟩
  have hdist : dist y x₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simpa [y, x₀, abs_of_pos ht_pos] using ht_lt_δ
  have hy_gt : 3 < caristiDiscontinuousPotential y := hball hdist
  rw [caristiDiscontinuousPotential_of_pos (show (0 : ℝ) < y from ht_pos)] at hy_gt
  change 3 < 2 * t at hy_gt
  linarith

/-- Sharpness of `LowerSemicontinuous` in Caristi's theorem on the nontrivial compact complete
metric space $[0, 1]$: `caristiDiscontinuousMap` and `caristiDiscontinuousPotential` satisfy
nonnegativity (hence boundedness below) and $d(x, g(x)) \le \varphi(x) - \varphi(g(x))$ everywhere
on $[0, 1]$, yet $\varphi$ is not lower semicontinuous and $g$ has no fixed point. -/
theorem exists_nontrivial_caristi_no_fixedPt_without_lsc :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧ CompactSpace (Set.Icc (0 : ℝ) 1) ∧
    CompleteSpace (Set.Icc (0 : ℝ) 1) ∧
    ∃ (g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (φ : Set.Icc (0 : ℝ) 1 → ℝ),
      ¬ LowerSemicontinuous φ ∧ (∀ x, 0 ≤ φ x) ∧ BddBelow (Set.range φ) ∧
      (∀ x, dist x (g x) ≤ φ x - φ (g x)) ∧
      (∀ x, ¬ Function.IsFixedPt g x) ∧
      ¬ ∃ x : Set.Icc (0 : ℝ) 1, Function.IsMultivaluedFixedPt (fun y ↦ {g y}) x := by
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  refine ⟨hnt, inferInstance, inferInstance, caristiDiscontinuousMap,
    caristiDiscontinuousPotential, not_lowerSemicontinuous_caristiDiscontinuousPotential,
    caristiDiscontinuousPotential_nonneg, bddBelow_caristiDiscontinuousPotential,
    dist_caristiDiscontinuousMap_le_sub, not_isFixedPt_caristiDiscontinuousMap, ?_⟩
  rintro ⟨x, hx⟩
  exact not_isFixedPt_caristiDiscontinuousMap x
    (Function.isMultivaluedFixedPt_singleton_iff.mp hx)

/-! #### Sharpness Without `CompleteSpace` on $(0, \infty)$ -/

/-- Fixed-point-free halving self-map $g(x) = x / 2$ on the incomplete metric space $(0, \infty)$,
witnessing the necessity of completeness in Caristi's theorem. -/
noncomputable def caristiIncompleteMap (x : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(x : ℝ) / 2, half_pos x.property⟩

/-- Definitional unfolding of `Metric.caristiIncompleteMap`. -/
lemma caristiIncompleteMap_def (x : Set.Ioi (0 : ℝ)) :
    caristiIncompleteMap x = ⟨(x : ℝ) / 2, half_pos x.property⟩ := rfl

/-- Coercion of `Metric.caristiIncompleteMap` to $\mathbb{R}$. -/
@[simp, grind =]
lemma coe_caristiIncompleteMap (x : Set.Ioi (0 : ℝ)) :
    (caristiIncompleteMap x : ℝ) = (x : ℝ) / 2 := rfl

/-- Continuous nonnegative Caristi potential $\varphi(x) = 2x$ on $(0, \infty)$. -/
def caristiIncompletePotential (x : Set.Ioi (0 : ℝ)) : ℝ :=
  2 * (x : ℝ)

/-- Definitional unfolding of `Metric.caristiIncompletePotential`. -/
lemma caristiIncompletePotential_def (x : Set.Ioi (0 : ℝ)) :
    caristiIncompletePotential x = 2 * (x : ℝ) := rfl

/-- Evaluation of `Metric.caristiIncompletePotential` on $(0, \infty)$. -/
@[simp, grind =]
lemma caristiIncompletePotential_apply (x : Set.Ioi (0 : ℝ)) :
    caristiIncompletePotential x = 2 * (x : ℝ) := rfl

/-- `Metric.caristiIncompletePotential` is continuous on $(0, \infty)$. -/
theorem continuous_caristiIncompletePotential : Continuous caristiIncompletePotential :=
  continuous_const.mul continuous_subtypeVal

/-- `Metric.caristiIncompletePotential` is lower semicontinuous on $(0, \infty)$. -/
theorem lowerSemicontinuous_caristiIncompletePotential :
    LowerSemicontinuous caristiIncompletePotential :=
  continuous_caristiIncompletePotential.lowerSemicontinuous

/-- `Metric.caristiIncompletePotential` is nonnegative on $(0, \infty)$. -/
theorem caristiIncompletePotential_nonneg (x : Set.Ioi (0 : ℝ)) :
    0 ≤ caristiIncompletePotential x := by
  rw [caristiIncompletePotential_apply]
  exact mul_nonneg zero_le_two x.property.le

/-- `Metric.caristiIncompletePotential` is bounded below on $(0, \infty)$. -/
theorem bddBelow_caristiIncompletePotential : BddBelow (Set.range caristiIncompletePotential) :=
  ⟨0, forall_mem_range.mpr caristiIncompletePotential_nonneg⟩

/-- On $(0, \infty)$, $g(x) = x / 2$ and $\varphi(x) = 2x$ satisfy Caristi's dissipative inequality
$d(x, g(x)) \le \varphi(x) - \varphi(g(x))$. -/
theorem dist_caristiIncompleteMap_le_sub (x : Set.Ioi (0 : ℝ)) :
    dist x (caristiIncompleteMap x) ≤
      caristiIncompletePotential x - caristiIncompletePotential (caristiIncompleteMap x) := by
  rw [Subtype.dist_eq, Real.dist_eq, coe_caristiIncompleteMap, caristiIncompletePotential_apply,
    caristiIncompletePotential_apply, coe_caristiIncompleteMap]
  have hx_pos : (0 : ℝ) < x := x.property
  have hsub : (x : ℝ) - (x : ℝ) / 2 = (x : ℝ) / 2 := by ring
  rw [hsub, abs_of_pos (half_pos hx_pos)]
  linarith [hx_pos]

/-- The halving map $g(x) = x / 2$ on $(0, \infty)$ admits no fixed point. -/
theorem not_isFixedPt_caristiIncompleteMap (x : Set.Ioi (0 : ℝ)) :
    ¬ Function.IsFixedPt caristiIncompleteMap x := by
  intro hfix
  have hx_pos : (0 : ℝ) < x := x.property
  have hval : (caristiIncompleteMap x : ℝ) = (x : ℝ) := congrArg Subtype.val hfix.eq
  rw [coe_caristiIncompleteMap] at hval
  linarith [hx_pos]

/-- The open ray $(0, \infty) \subseteq \mathbb{R}$ is not a complete metric space, deduced directly
from Caristi's fixed-point theorem via `caristiIncompleteMap`. -/
theorem not_completeSpace_Ioi_zero : ¬ CompleteSpace (Set.Ioi (0 : ℝ)) := by
  intro hcomp
  have hne : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  obtain ⟨x, hx⟩ := exists_fixedPt_of_dist_le_sub_of_nonneg
    lowerSemicontinuous_caristiIncompletePotential caristiIncompletePotential_nonneg
    dist_caristiIncompleteMap_le_sub
  exact not_isFixedPt_caristiIncompleteMap x hx

/-- Sharpness of `CompleteSpace` in Caristi's theorem on the nontrivial incomplete metric space
$(0, \infty)$: `caristiIncompleteMap` and `caristiIncompletePotential` satisfy continuity (hence
lower semicontinuity), nonnegativity (hence boundedness below), and
$d(x, g(x)) \le \varphi(x) - \varphi(g(x))$ everywhere, yet $(0, \infty)$ is not complete and $g$
admits no fixed point. -/
theorem exists_nontrivial_caristi_no_fixedPt_without_completeSpace :
    Nontrivial (Set.Ioi (0 : ℝ)) ∧ Nonempty (Set.Ioi (0 : ℝ)) ∧
    ¬ CompleteSpace (Set.Ioi (0 : ℝ)) ∧
    ∃ (g : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (φ : Set.Ioi (0 : ℝ) → ℝ),
      Continuous φ ∧ LowerSemicontinuous φ ∧ (∀ x, 0 ≤ φ x) ∧ BddBelow (Set.range φ) ∧
      (∀ x, dist x (g x) ≤ φ x - φ (g x)) ∧
      (∀ x, ¬ Function.IsFixedPt g x) ∧
      ¬ ∃ x : Set.Ioi (0 : ℝ), Function.IsMultivaluedFixedPt (fun y ↦ {g y}) x := by
  have hnt : Nontrivial (Set.Ioi (0 : ℝ)) :=
    ⟨⟨1, zero_lt_one⟩, ⟨2, zero_lt_two⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩
  refine ⟨hnt, ⟨⟨1, zero_lt_one⟩⟩, not_completeSpace_Ioi_zero, caristiIncompleteMap,
    caristiIncompletePotential, continuous_caristiIncompletePotential,
    lowerSemicontinuous_caristiIncompletePotential, caristiIncompletePotential_nonneg,
    bddBelow_caristiIncompletePotential, dist_caristiIncompleteMap_le_sub,
    not_isFixedPt_caristiIncompleteMap, ?_⟩
  rintro ⟨x, hx⟩
  exact not_isFixedPt_caristiIncompleteMap x
    (Function.isMultivaluedFixedPt_singleton_iff.mp hx)

end Witnesses

end Metric
