module

public import PaperLib.Topology.MetricLike.SymmMetric
public import Mathlib.Topology.MetricSpace.Closeds

import Mathlib.Tactic

/-!
# Partial Hausdorff Metric and Nadler Fixed-Point Theorem

This module develops the Aydi–Abbas–Vetro partial Hausdorff metric on closed bounded subsets of a
partial metric space `(X, p)` (`PaperLib.Metric.IsPartialMetric p`) over an arbitrary carrier
`X : Type*`, together with its comparison to the Hausdorff metric of Matthews' induced symmetric
metric $p^S$, completeness of the compact hyperspace, and the partial-Hausdorff contraction
fixed-point theorem.

1. **Boundedness and closed bounded subsets**: `PaperLib.Metric.IsPartialBounded`,
   `PaperLib.Metric.IsPartialClosed`, `PaperLib.Metric.PartialClosedBoundeds` ($CB^p(X)$), uniform
   pairwise upper bounds on $p$-bounded sets
   (`PaperLib.Metric.IsPartialMetric.bddAbove_image_partial_of_isPartialBounded`),
   and $p$-boundedness of compact sets in `partialSymmMetricSpace`
   (`PaperLib.Metric.IsPartialMetric.isPartialBounded_of_isCompact_partialSymm`).
2. **Point-to-set distance, directional excess, and partial Hausdorff metric**:
   `PaperLib.Metric.partialPtSetDist`, `PaperLib.Metric.partialExcess`,
   `PaperLib.Metric.partialHausdorffDist`, the closure characterization
   (`PaperLib.Metric.IsPartialMetric.mem_closure_partialMetricTopology_iff`), directional excess
   properties, and partial-Hausdorff metric properties including point separation for $CB^p(X)$
   and $p^S$-closed bounded subsets.
3. **Hyperspace comparison, completeness, and fixed-point theorem**: two-sided bounds between
   `PaperLib.Metric.partialHausdorffDist` and `Metric.hausdorffDist` of `partialSymmMetricSpace`,
   completeness of `TopologicalSpace.NonemptyCompacts` for zero-Cauchy sequences under
   `PaperLib.Metric.partialHausdorffDist`, and the Aydi–Abbas–Vetro fixed-point theorem for
   partial-Hausdorff multivalued contractions
   (`PaperLib.Metric.IsPartialMetric.exists_fixedPt_partialHausdorff_contraction`).

## Main declarations

- `PaperLib.Metric.IsPartialBounded`, `PaperLib.Metric.IsPartialClosed`,
  `PaperLib.Metric.PartialClosedBoundeds`,
  `PaperLib.Metric.IsPartialMetric.isPartialBounded_singleton`,
  `PaperLib.Metric.IsPartialMetric.bddAbove_image_partial_of_isPartialBounded`,
  `PaperLib.Metric.IsPartialMetric.isPartialBounded_of_isCompact_partialSymm`.
- `PaperLib.Metric.partialPtSetDist`, `PaperLib.Metric.partialExcess`,
  `PaperLib.Metric.partialHausdorffDist`,
  `PaperLib.Metric.IsPartialMetric.mem_closure_partialMetricTopology_iff`,
  `PaperLib.Metric.IsPartialMetric.partialPtSetDist_nonneg`,
  `PaperLib.Metric.IsPartialMetric.self_le_partialPtSetDist`,
  `PaperLib.Metric.IsPartialMetric.partialPtSetDist_le_of_mem`,
  `PaperLib.Metric.IsPartialMetric.le_partialPtSetDist_iff`,
  `PaperLib.Metric.IsPartialMetric.exists_lt_of_partialPtSetDist_lt`,
  `PaperLib.Metric.IsPartialMetric.partialPtSetDist_triangle`,
  `PaperLib.Metric.IsPartialMetric.partialPtSetDist_singleton`.
- `PaperLib.Metric.IsPartialMetric.partialExcess_nonneg`,
  `PaperLib.Metric.IsPartialMetric.partialExcess_self`,
  `PaperLib.Metric.IsPartialMetric.partialExcess_self_le`,
  `PaperLib.Metric.IsPartialMetric.subset_of_partialExcess_eq_zero`,
  `PaperLib.Metric.IsPartialMetric.subset_of_partialExcess_eq_zero_of_isClosed_partialSymm`,
  `PaperLib.Metric.IsPartialMetric.partialExcess_triangle`.
- `PaperLib.Metric.IsPartialMetric.partialHausdorffDist_nonneg`,
  `PaperLib.Metric.IsPartialMetric.partialHausdorffDist_self_le`,
  `PaperLib.Metric.partialHausdorffDist_symm`,
  `PaperLib.Metric.IsPartialMetric.partialHausdorffDist_symm`,
  `PaperLib.Metric.IsPartialMetric.partialHausdorffDist_triangle`,
  `PaperLib.Metric.IsPartialMetric.eq_of_partialHausdorffDist_eq_zero`,
  `PaperLib.Metric.IsPartialMetric.eq_of_partialHausdorffDist_eq_zero_of_isClosed_partialSymm`,
  `PaperLib.Metric.IsPartialMetric.partialHausdorffDist_singleton`,
  `PaperLib.Metric.IsPartialMetric.partialHausdorffDist_union_le`.
- `PaperLib.Metric.IsPartialMetric.hausdorffDist_partialSymm_le`,
  `PaperLib.Metric.IsPartialMetric.partialHausdorffDist_le_half_add`,
  `PaperLib.Metric.IsPartialMetric.exists_tendsto_partialHausdorff_of_cauchy`,
  `PaperLib.Metric.IsPartialMetric.exists_fixedPt_partialHausdorff_contraction`.

## References

* Talat Nazir, Sergei Silvestrov, *Unique common fixed points of four generalized contractive
  mappings in ordered partial metric spaces*, arXiv:2308.02523 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Metric

/-! ### Boundedness and Closed Bounded Subsets -/

section BoundedAndClosed

variable {X : Type*}

/-- A subset $A \subseteq X$ is *partially bounded* with respect to
$p : X \times X \to \mathbb{R}$ if there exist $x_0 \in X$ and $M \ge 0$ such that
$A \subseteq B_p(x_0, M)$. -/
@[expose]
def IsPartialBounded (p : X → X → ℝ) (A : Set X) : Prop :=
  ∃ x₀ : X, ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ A, a ∈ metricLikeBall p x₀ M

/-- Unfolding characterization of `PaperLib.Metric.IsPartialBounded`. -/
@[grind =]
lemma isPartialBounded_iff {p : X → X → ℝ} {A : Set X} :
    IsPartialBounded p A ↔ ∃ x₀ : X, ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ A, |p x₀ a - p x₀ x₀| < M :=
  Iff.rfl

/-- Every subset of a partially bounded set is partially bounded. -/
lemma IsPartialBounded.subset {p : X → X → ℝ} {A B : Set X} (hB : IsPartialBounded p B)
    (hAB : A ⊆ B) : IsPartialBounded p A := by
  rcases hB with ⟨x₀, M, hM, hB'⟩
  exact ⟨x₀, M, hM, fun a ha ↦ hB' a (hAB ha)⟩

/-- Every singleton set in a partial metric space is partially bounded. -/
theorem IsPartialMetric.isPartialBounded_singleton {p : X → X → ℝ} (_ : IsPartialMetric p)
    (x : X) : IsPartialBounded p {x} :=
  ⟨x, 1, zero_le_one, fun a ha ↦ by
    rw [mem_singleton_iff.mp ha]
    exact mem_metricLikeBall_self p x zero_lt_one⟩

/-- Any pair of partially bounded subsets in a partial metric space admits a uniform upper bound
on pairwise distances. -/
theorem IsPartialMetric.bddAbove_image_partial_of_isPartialBounded {p : X → X → ℝ}
    (hp : IsPartialMetric p) {A B : Set X} (hA : IsPartialBounded p A)
    (hB : IsPartialBounded p B) : ∃ C : ℝ, ∀ a ∈ A, ∀ b ∈ B, p a b ≤ C := by
  rcases hA with ⟨x₀, M₁, _, hA'⟩
  rcases hB with ⟨y₀, M₂, _, hB'⟩
  refine ⟨M₁ + p x₀ y₀ + M₂, fun a ha b hb ↦ ?_⟩
  have ha' := hA' a ha
  have hb' := hB' b hb
  rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le x₀ a))] at ha'
  rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le y₀ b))] at hb'
  have h1 := hp.triangle a x₀ b
  have h2 := hp.triangle x₀ y₀ b
  have hsym : p a x₀ = p x₀ a := hp.symm a x₀
  linarith

/-- A subset $A \subseteq X$ is *partially closed* with respect to $p$ if it is closed in
Matthews' partial-metric topology `PaperLib.Metric.partialMetricTopology p`. -/
@[expose]
def IsPartialClosed (p : X → X → ℝ) (A : Set X) : Prop :=
  @IsClosed X (partialMetricTopology p) A

/-- Unfolding characterization of `PaperLib.Metric.IsPartialClosed`. -/
@[grind =]
lemma isPartialClosed_iff {p : X → X → ℝ} {A : Set X} :
    IsPartialClosed p A ↔ @IsClosed X (partialMetricTopology p) A := Iff.rfl

/-- The collection $CB^p(X)$ of nonempty, partially closed, partially bounded subsets of $(X, p)$.
-/
@[ext]
structure PartialClosedBoundeds {X : Type*} (p : X → X → ℝ) where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Witness that the subset is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- Witness that the subset is closed in `PaperLib.Metric.partialMetricTopology p`. -/
  isClosed' : IsPartialClosed p carrier
  /-- Witness that the subset is partially bounded. -/
  isBounded' : IsPartialBounded p carrier

namespace PartialClosedBoundeds

instance instSetLike {p : X → X → ℝ} : SetLike (PartialClosedBoundeds p) X where
  coe := PartialClosedBoundeds.carrier
  coe_injective s t h := by cases s; cases t; congr

/-- Coercion of `PartialClosedBoundeds.mk` to `Set X`. -/
@[simp]
lemma coe_mk {p : X → X → ℝ} (s : Set X) (hne : s.Nonempty) (hc : IsPartialClosed p s)
    (hb : IsPartialBounded p s) : (mk s hne hc hb : Set X) = s := rfl

/-- Every element of `PartialClosedBoundeds p` is nonempty. -/
lemma nonempty {p : X → X → ℝ} (A : PartialClosedBoundeds p) : (A : Set X).Nonempty :=
  A.nonempty'

/-- Every element of `PartialClosedBoundeds p` is closed in
`PaperLib.Metric.partialMetricTopology p`. -/
lemma isClosed {p : X → X → ℝ} (A : PartialClosedBoundeds p) : IsPartialClosed p (A : Set X) :=
  A.isClosed'

/-- Every element of `PartialClosedBoundeds p` is partially bounded. -/
lemma isBounded {p : X → X → ℝ} (A : PartialClosedBoundeds p) : IsPartialBounded p (A : Set X) :=
  A.isBounded'

end PartialClosedBoundeds

/-- Helper: every nonempty set bounded in a metric space inducing $p^S$ is $p$-bounded. -/
private lemma isPartialBounded_of_isBounded_of_dist_eq [MetricSpace X]
    {p : X → X → ℝ} (hp : IsPartialMetric p)
    (hdist : ∀ x y, dist x y = partialSymmDist p x y) {A : Set X} (hAne : A.Nonempty)
    (hA : Bornology.IsBounded A) : IsPartialBounded p A := by
  rcases hAne with ⟨x₀, _⟩
  rcases hA.subset_ball x₀ with ⟨r, hr⟩
  refine isPartialBounded_iff.mpr ⟨x₀, max r 0, le_max_right _ _, fun a ha ↦ ?_⟩
  have hball : dist a x₀ < r := hr ha
  rw [hdist, hp.partialSymmDist_comm] at hball
  have hle : |p x₀ a - p x₀ x₀| ≤ partialSymmDist p x₀ a := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hp.self_le x₀ a)), partialSymmDist_apply]
    linarith [hp.self_le_right x₀ a]
  exact hle.trans_lt (lt_of_lt_of_le hball (le_max_left _ _))

/-- Every compact subset of the induced symmetric metric space `(X, p^S)` is partially bounded
with respect to $p$. -/
theorem IsPartialMetric.isPartialBounded_of_isCompact_partialSymm [Nonempty X] {p : X → X → ℝ}
    (hp : IsPartialMetric p) {K : Set X}
    (hK : @IsCompact X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace K) :
    IsPartialBounded p K := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨Classical.arbitrary X, 0, le_rfl, fun _ ha ↦ (notMem_empty _ ha).elim⟩
  · exact @isPartialBounded_of_isBounded_of_dist_eq X hp.partialSymmMetricSpace p hp
      hp.partialSymmMetricSpace_dist K hKne hK.isBounded

end BoundedAndClosed

/-! ### Point-to-Set Distance, Directional Excess, and Partial Hausdorff Metric -/

section PartialHausdorffDefinitions

variable {X : Type*}

/-- Point-to-set partial distance $p(x, A) = \inf \{p(x, a) \mid a \in A\}$. -/
@[expose]
noncomputable def partialPtSetDist (p : X → X → ℝ) (x : X) (A : Set X) : ℝ :=
  sInf ((fun a ↦ p x a) '' A)

/-- Evaluation of `PaperLib.Metric.partialPtSetDist`. -/
@[grind =]
lemma partialPtSetDist_apply (p : X → X → ℝ) (x : X) (A : Set X) :
    partialPtSetDist p x A = sInf ((fun a ↦ p x a) '' A) := rfl

/-- Directional excess $\delta_p(A, B) = \sup \{p(a, B) \mid a \in A\}$. -/
@[expose]
noncomputable def partialExcess (p : X → X → ℝ) (A B : Set X) : ℝ :=
  sSup ((fun a ↦ partialPtSetDist p a B) '' A)

/-- Evaluation of `PaperLib.Metric.partialExcess`. -/
@[grind =]
lemma partialExcess_apply (p : X → X → ℝ) (A B : Set X) :
    partialExcess p A B = sSup ((fun a ↦ partialPtSetDist p a B) '' A) := rfl

/-- Partial Hausdorff distance $H_p(A, B) = \max\{\delta_p(A, B), \delta_p(B, A)\}$. -/
@[expose]
noncomputable def partialHausdorffDist (p : X → X → ℝ) (A B : Set X) : ℝ :=
  max (partialExcess p A B) (partialExcess p B A)

/-- Evaluation of `PaperLib.Metric.partialHausdorffDist`. -/
@[grind =]
lemma partialHausdorffDist_apply (p : X → X → ℝ) (A B : Set X) :
    partialHausdorffDist p A B = max (partialExcess p A B) (partialExcess p B A) := rfl

end PartialHausdorffDefinitions

/-! ### Point-to-Set Distance API and Closure Characterization -/

section PtSetDist

variable {X : Type*}

/-- Nonnegativity $0 \le p(x, A)$ of the point-to-set partial distance. -/
theorem IsPartialMetric.partialPtSetDist_nonneg {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x : X) (A : Set X) : 0 ≤ partialPtSetDist p x A := by
  rw [partialPtSetDist_apply]
  exact Real.sInf_nonneg (by rintro _ ⟨a, _, rfl⟩; exact hp.nonneg x a)

/-- Small self-distance bound $p(x, x) \le p(x, A)$ for any nonempty set $A$. -/
theorem IsPartialMetric.self_le_partialPtSetDist {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x : X) {A : Set X} (hA : A.Nonempty) : p x x ≤ partialPtSetDist p x A := by
  rw [partialPtSetDist_apply]
  refine le_csInf (hA.image _) ?_
  rintro _ ⟨a, _, rfl⟩
  exact hp.self_le x a

/-- Pointwise upper bound $p(x, A) \le p(x, a)$ for any $a \in A$. -/
theorem IsPartialMetric.partialPtSetDist_le_of_mem {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x : X) {a : X} {A : Set X} (ha : a ∈ A) : partialPtSetDist p x A ≤ p x a := by
  rw [partialPtSetDist_apply]
  refine csInf_le ⟨0, ?_⟩ ⟨a, ha, rfl⟩
  rintro _ ⟨b, _, rfl⟩
  exact hp.nonneg x b

/-- Lower-bound characterization $r \le p(x, A) \iff \forall a \in A, r \le p(x, a)$ for nonempty
$A$. -/
theorem IsPartialMetric.le_partialPtSetDist_iff {p : X → X → ℝ} (hp : IsPartialMetric p)
    {x : X} {A : Set X} (hA : A.Nonempty) {r : ℝ} :
    r ≤ partialPtSetDist p x A ↔ ∀ a ∈ A, r ≤ p x a := by
  constructor
  · intro h a ha
    exact h.trans (hp.partialPtSetDist_le_of_mem x ha)
  · intro h
    rw [partialPtSetDist_apply]
    refine le_csInf (hA.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha

/-- Extraction of a witness $a \in A$ with $p(x, a) < r$ from $p(x, A) < r$ for nonempty $A$. -/
theorem IsPartialMetric.exists_lt_of_partialPtSetDist_lt {p : X → X → ℝ} (hp : IsPartialMetric p)
    {x : X} {A : Set X} (hA : A.Nonempty) {r : ℝ} (h : partialPtSetDist p x A < r) :
    ∃ a ∈ A, p x a < r := by
  by_contra! hle
  exact h.not_ge ((hp.le_partialPtSetDist_iff hA).mpr hle)

/-- Modified triangle inequality $p(x, A) \le p(x, y) + p(y, A) - p(y, y)$. -/
theorem IsPartialMetric.partialPtSetDist_triangle {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x y : X) (A : Set X) :
    partialPtSetDist p x A ≤ p x y + partialPtSetDist p y A - p y y := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [partialPtSetDist_apply, image_empty, Real.sInf_empty]
    linarith [hp.self_le_right x y]
  · have hle : partialPtSetDist p x A - p x y + p y y ≤ partialPtSetDist p y A := by
      refine (hp.le_partialPtSetDist_iff hA).mpr fun a ha ↦ ?_
      have h1 : partialPtSetDist p x A ≤ p x a := hp.partialPtSetDist_le_of_mem x ha
      have h2 := hp.triangle x y a
      linarith
    linarith

/-- Point-to-singleton distance $p(x, \{y\}) = p(x, y)$. -/
theorem IsPartialMetric.partialPtSetDist_singleton {p : X → X → ℝ} (_ : IsPartialMetric p)
    (x y : X) : partialPtSetDist p x {y} = p x y := by
  simp [partialPtSetDist_apply]

/-- Closure characterization in Matthews' partial-metric topology: for nonempty $A \subseteq X$,
$a \in \overline{A}^{\tau_p}$ if and only if $p(a, A) = p(a, a)$. -/
theorem IsPartialMetric.mem_closure_partialMetricTopology_iff {p : X → X → ℝ}
    (hp : IsPartialMetric p) {a : X} {A : Set X} (hA : A.Nonempty) :
    a ∈ @closure X (partialMetricTopology p) A ↔ partialPtSetDist p a A = p a a := by
  let _ : TopologicalSpace X := partialMetricTopology p
  constructor
  · intro ha
    refine le_antisymm ?_ (hp.self_le_partialPtSetDist a hA)
    refine le_of_forall_pos_lt_add fun r hr ↦ ?_
    have hopen : IsOpen (metricLikeBall p a r) :=
      TopologicalSpace.GenerateOpen.basic _ ⟨a, r, hr, rfl⟩
    have hmem : a ∈ metricLikeBall p a r := mem_metricLikeBall_self p a hr
    rcases (@_root_.mem_closure_iff X (partialMetricTopology p) a A).mp ha
        (metricLikeBall p a r) hopen hmem with ⟨y, hyB, hyA⟩
    rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le a y))] at hyB
    exact (hp.partialPtSetDist_le_of_mem a hyA).trans_lt (by linarith)
  · intro h
    rw [@_root_.mem_closure_iff X (partialMetricTopology p) a A]
    intro U hU haU
    rcases hp.isTopologicalBasis_metricLikeBall.isOpen_iff.mp hU a haU with
      ⟨_, ⟨x, r, hr, rfl⟩, haB, hBU⟩
    rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le x a))] at haB
    have hδ : 0 < r - (p x a - p x x) := sub_pos.mpr haB
    have hlt : partialPtSetDist p a A < p a a + (r - (p x a - p x x)) := by linarith
    rcases hp.exists_lt_of_partialPtSetDist_lt hA hlt with ⟨y, hyA, hy⟩
    refine ⟨y, hBU ?_, hyA⟩
    rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le x y))]
    linarith [hp.triangle x a y]

end PtSetDist

/-! ### Directional Excess and Partial Hausdorff Metric Properties -/

section ExcessAndHausdorff

variable {X : Type*}

/-- Helper: if $A$ is partially bounded, then $\{p(a, B) \mid a \in A\}$ is bounded above. -/
private lemma bddAbove_partialPtSetDist_of_isPartialBounded {p : X → X → ℝ}
    (hp : IsPartialMetric p) {A : Set X} (hA : IsPartialBounded p A) (B : Set X) :
    BddAbove ((fun a ↦ partialPtSetDist p a B) '' A) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    simp [partialPtSetDist_apply]
  · rcases hA with ⟨x₀, M, _, hA'⟩
    refine ⟨M + p x₀ b₀, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have ha' := hA' a ha
    rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le x₀ a))] at ha'
    have h1 := hp.partialPtSetDist_le_of_mem a hb₀
    have h2 := hp.triangle a x₀ b₀
    have hsym : p a x₀ = p x₀ a := hp.symm a x₀
    linarith

/-- Helper: if $A$ is partially bounded, then $\{p(a, a) \mid a \in A\}$ is bounded above. -/
private lemma bddAbove_self_of_isPartialBounded {p : X → X → ℝ} (hp : IsPartialMetric p)
    {A : Set X} (hA : IsPartialBounded p A) :
    BddAbove ((fun a ↦ p a a) '' A) := by
  rcases hA with ⟨x₀, M, _, hA'⟩
  refine ⟨p x₀ x₀ + M, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have ha' := hA' a ha
  rw [mem_metricLikeBall_iff, abs_of_nonneg (sub_nonneg.mpr (hp.self_le x₀ a))] at ha'
  linarith [hp.self_le_right x₀ a]

/-- Nonnegativity $0 \le \delta_p(A, B)$ of the directional excess. -/
theorem IsPartialMetric.partialExcess_nonneg {p : X → X → ℝ} (hp : IsPartialMetric p)
    (A B : Set X) : 0 ≤ partialExcess p A B := by
  rw [partialExcess_apply]
  exact Real.sSup_nonneg (by rintro _ ⟨a, _, rfl⟩; exact hp.partialPtSetDist_nonneg a B)

/-- Self-excess identity $\delta_p(A, A) = \sup \{p(a, a) \mid a \in A\}$. -/
theorem IsPartialMetric.partialExcess_self {p : X → X → ℝ} (hp : IsPartialMetric p)
    (A : Set X) : partialExcess p A A = sSup ((fun a ↦ p a a) '' A) := by
  rw [partialExcess_apply]
  congr 1
  exact Set.image_congr fun a ha ↦
    le_antisymm (hp.partialPtSetDist_le_of_mem a ha) (hp.self_le_partialPtSetDist a ⟨a, ha⟩)

/-- Monotonicity of self-excess: $\delta_p(A, A) \le \delta_p(A, B)$ whenever $A$ is partially
bounded and $B$ is nonempty. -/
theorem IsPartialMetric.partialExcess_self_le {p : X → X → ℝ} (hp : IsPartialMetric p)
    {A B : Set X} (hA : IsPartialBounded p A) (hB : B.Nonempty) :
    partialExcess p A A ≤ partialExcess p A B := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [partialExcess_apply]
  · rw [hp.partialExcess_self]
    refine csSup_le (hAne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (hp.self_le_partialPtSetDist a hB).trans
      (le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hA B) ⟨a, ha, rfl⟩)

/-- Inclusion from vanishing directional excess for a partially closed target set $B$. -/
theorem IsPartialMetric.subset_of_partialExcess_eq_zero {p : X → X → ℝ} (hp : IsPartialMetric p)
    {A B : Set X} (hA : IsPartialBounded p A) (hBne : B.Nonempty) (hB : IsPartialClosed p B)
    (h : partialExcess p A B = 0) : A ⊆ B := by
  intro a ha
  have hle : partialPtSetDist p a B ≤ partialExcess p A B :=
    le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hA B) ⟨a, ha, rfl⟩
  have hdist0 : partialPtSetDist p a B = 0 :=
    le_antisymm (hle.trans_eq h) (hp.partialPtSetDist_nonneg a B)
  have haa0 : p a a = 0 :=
    le_antisymm ((hp.self_le_partialPtSetDist a hBne).trans_eq hdist0) (hp.nonneg a a)
  have hcl : a ∈ @closure X (partialMetricTopology p) B :=
    (hp.mem_closure_partialMetricTopology_iff hBne).mpr (hdist0.trans haa0.symm)
  rwa [@IsClosed.closure_eq X (partialMetricTopology p) B hB] at hcl

/-- Inclusion from vanishing directional excess for a $p^S$-closed target set $B$. -/
theorem IsPartialMetric.subset_of_partialExcess_eq_zero_of_isClosed_partialSymm {p : X → X → ℝ}
    (hp : IsPartialMetric p) {A B : Set X} (hA : IsPartialBounded p A) (hBne : B.Nonempty)
    (hB : @IsClosed X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace B)
    (h : partialExcess p A B = 0) : A ⊆ B := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  intro a ha
  have hle : partialPtSetDist p a B ≤ partialExcess p A B :=
    le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hA B) ⟨a, ha, rfl⟩
  have hdist0 : partialPtSetDist p a B = 0 :=
    le_antisymm (hle.trans_eq h) (hp.partialPtSetDist_nonneg a B)
  rw [← hB.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hlt : partialPtSetDist p a B < ε / 2 := hdist0.symm ▸ half_pos hε
  rcases hp.exists_lt_of_partialPtSetDist_lt hBne hlt with ⟨b, hb, hab⟩
  refine ⟨b, hb, ?_⟩
  rw [hp.partialSymmMetricSpace_dist]
  exact (hp.partialSymmDist_le_two_mul a b).trans_lt (by linarith)

/-- Modified triangle inequality for directional excess:
$\delta_p(A, B) \le \delta_p(A, C) + \delta_p(C, B) - \inf_{c \in C} p(c, c)$. -/
theorem IsPartialMetric.partialExcess_triangle {p : X → X → ℝ} (hp : IsPartialMetric p)
    {A B C : Set X} (hBne : B.Nonempty) (hCne : C.Nonempty) (hA : IsPartialBounded p A)
    (hC : IsPartialBounded p C) :
    partialExcess p A B ≤
      partialExcess p A C + partialExcess p C B - sInf ((fun c ↦ p c c) '' C) := by
  set m := sInf ((fun c ↦ p c c) '' C)
  have hm : ∀ c ∈ C, m ≤ p c c := fun c hc ↦
    csInf_le ⟨0, by rintro _ ⟨d, _, rfl⟩; exact hp.nonneg d d⟩ ⟨c, hc, rfl⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rcases hCne with ⟨c, hc⟩
    have hmle : m ≤ partialExcess p C B :=
      (hm c hc).trans ((hp.self_le_partialPtSetDist c hBne).trans
        (le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hC B) ⟨c, hc, rfl⟩))
    have h0 : partialExcess p ∅ B = 0 := by simp [partialExcess_apply]
    have h0' : partialExcess p ∅ C = 0 := by simp [partialExcess_apply]
    linarith
  · refine csSup_le (hAne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hleC : partialPtSetDist p a B - partialExcess p C B + m ≤ partialPtSetDist p a C := by
      refine (hp.le_partialPtSetDist_iff hCne).mpr fun c hc ↦ ?_
      have htri := hp.partialPtSetDist_triangle a c B
      have hCB : partialPtSetDist p c B ≤ partialExcess p C B :=
        le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hC B) ⟨c, hc, rfl⟩
      have hmc := hm c hc
      linarith
    have haC : partialPtSetDist p a C ≤ partialExcess p A C :=
      le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hA C) ⟨a, ha, rfl⟩
    linarith

/-- Nonnegativity $0 \le H_p(A, B)$ of the partial Hausdorff distance. -/
theorem IsPartialMetric.partialHausdorffDist_nonneg {p : X → X → ℝ} (hp : IsPartialMetric p)
    (A B : Set X) : 0 ≤ partialHausdorffDist p A B :=
  le_max_of_le_left (hp.partialExcess_nonneg A B)

/-- Self-distance bound $H_p(A, A) \le H_p(A, B)$ whenever $A$ is partially bounded and $B$ is
nonempty. -/
theorem IsPartialMetric.partialHausdorffDist_self_le {p : X → X → ℝ} (hp : IsPartialMetric p)
    {A B : Set X} (hA : IsPartialBounded p A) (hB : B.Nonempty) :
    partialHausdorffDist p A A ≤ partialHausdorffDist p A B := by
  rw [partialHausdorffDist_apply, max_self, partialHausdorffDist_apply]
  exact le_max_of_le_left (hp.partialExcess_self_le hA hB)

/-- Symmetry $H_p(A, B) = H_p(B, A)$ of the partial Hausdorff distance. -/
lemma partialHausdorffDist_symm (p : X → X → ℝ) (A B : Set X) :
    partialHausdorffDist p A B = partialHausdorffDist p B A := by
  simp [partialHausdorffDist_apply, max_comm]

/-- Symmetry $H_p(A, B) = H_p(B, A)$ for a partial metric. -/
lemma IsPartialMetric.partialHausdorffDist_symm {p : X → X → ℝ} (_ : IsPartialMetric p)
    (A B : Set X) : partialHausdorffDist p A B = partialHausdorffDist p B A :=
  PaperLib.Metric.partialHausdorffDist_symm p A B

/-- Modified triangle inequality for the partial Hausdorff distance:
$H_p(A, B) \le H_p(A, C) + H_p(C, B) - \inf_{c \in C} p(c, c)$. -/
theorem IsPartialMetric.partialHausdorffDist_triangle {p : X → X → ℝ} (hp : IsPartialMetric p)
    {A B C : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty) (hCne : C.Nonempty)
    (hA : IsPartialBounded p A) (hB : IsPartialBounded p B) (hC : IsPartialBounded p C) :
    partialHausdorffDist p A B ≤
      partialHausdorffDist p A C + partialHausdorffDist p C B -
        sInf ((fun c ↦ p c c) '' C) := by
  rw [partialHausdorffDist_apply, max_le_iff]
  constructor
  · have h1 := hp.partialExcess_triangle hBne hCne hA hC
    have h2 : partialExcess p A C ≤ partialHausdorffDist p A C := le_max_left _ _
    have h3 : partialExcess p C B ≤ partialHausdorffDist p C B := le_max_left _ _
    linarith
  · have h1 := hp.partialExcess_triangle hAne hCne hB hC
    have h2 : partialExcess p B C ≤ partialHausdorffDist p C B := le_max_right _ _
    have h3 : partialExcess p C A ≤ partialHausdorffDist p A C := le_max_right _ _
    linarith

/-- Separation property $H_p(A, B) = 0 \implies A = B$ on $CB^p(X)$. -/
theorem IsPartialMetric.eq_of_partialHausdorffDist_eq_zero {p : X → X → ℝ}
    (hp : IsPartialMetric p) {A B : PartialClosedBoundeds p}
    (h : partialHausdorffDist p A B = 0) : A = B := by
  rw [partialHausdorffDist_apply] at h
  have hAB : partialExcess p A B = 0 :=
    le_antisymm ((le_max_left _ _).trans_eq h) (hp.partialExcess_nonneg A B)
  have hBA : partialExcess p B A = 0 :=
    le_antisymm ((le_max_right _ _).trans_eq h) (hp.partialExcess_nonneg B A)
  exact PartialClosedBoundeds.ext (Subset.antisymm
    (hp.subset_of_partialExcess_eq_zero A.isBounded B.nonempty B.isClosed hAB)
    (hp.subset_of_partialExcess_eq_zero B.isBounded A.nonempty A.isClosed hBA))

/-- Separation property $H_p(A, B) = 0 \implies A = B$ for $p^S$-closed, partially bounded,
nonempty sets. -/
theorem IsPartialMetric.eq_of_partialHausdorffDist_eq_zero_of_isClosed_partialSymm {p : X → X → ℝ}
    (hp : IsPartialMetric p) {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAc : @IsClosed X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace A)
    (hBc : @IsClosed X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace B)
    (hAb : IsPartialBounded p A) (hBb : IsPartialBounded p B)
    (h : partialHausdorffDist p A B = 0) : A = B := by
  rw [partialHausdorffDist_apply] at h
  have hAB : partialExcess p A B = 0 :=
    le_antisymm ((le_max_left _ _).trans_eq h) (hp.partialExcess_nonneg A B)
  have hBA : partialExcess p B A = 0 :=
    le_antisymm ((le_max_right _ _).trans_eq h) (hp.partialExcess_nonneg B A)
  exact Subset.antisymm
    (hp.subset_of_partialExcess_eq_zero_of_isClosed_partialSymm hAb hBne hBc hAB)
    (hp.subset_of_partialExcess_eq_zero_of_isClosed_partialSymm hBb hAne hAc hBA)

/-- Partial Hausdorff distance between singletons: $H_p(\{x\}, \{y\}) = p(x, y)$. -/
theorem IsPartialMetric.partialHausdorffDist_singleton {p : X → X → ℝ} (hp : IsPartialMetric p)
    (x y : X) : partialHausdorffDist p {x} {y} = p x y := by
  simp [partialHausdorffDist_apply, partialExcess_apply, partialPtSetDist_apply, hp.symm y x]

/-- Union bound $H_p(R \cup S, U \cup V) \le \max\{H_p(R, U), H_p(S, V)\}$ for nonempty
partially bounded subsets. -/
theorem IsPartialMetric.partialHausdorffDist_union_le {p : X → X → ℝ} (hp : IsPartialMetric p)
    {R S U V : Set X} (hRne : R.Nonempty) (hSne : S.Nonempty) (hUne : U.Nonempty)
    (hVne : V.Nonempty) (hR : IsPartialBounded p R) (hS : IsPartialBounded p S)
    (hU : IsPartialBounded p U) (hV : IsPartialBounded p V) :
    partialHausdorffDist p (R ∪ S) (U ∪ V) ≤
      max (partialHausdorffDist p R U) (partialHausdorffDist p S V) := by
  have hex : ∀ {A B C D : Set X}, A.Nonempty → B.Nonempty → C.Nonempty → D.Nonempty →
      IsPartialBounded p A → IsPartialBounded p B →
      partialExcess p (A ∪ B) (C ∪ D) ≤ max (partialExcess p A C) (partialExcess p B D) := by
    intro A B C D hAne _ hCne hDne hA hB
    rw [partialExcess_apply]
    refine csSup_le ((hAne.mono subset_union_left).image _) ?_
    rintro _ ⟨x, hxA | hxB, rfl⟩
    · refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hA C)
        ⟨x, hxA, rfl⟩)
      exact (hp.le_partialPtSetDist_iff hCne).mpr fun c hc ↦
        hp.partialPtSetDist_le_of_mem x (subset_union_left hc)
    · refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hB D)
        ⟨x, hxB, rfl⟩)
      exact (hp.le_partialPtSetDist_iff hDne).mpr fun d hd ↦
        hp.partialPtSetDist_le_of_mem x (subset_union_right hd)
  rw [partialHausdorffDist_apply, max_le_iff]
  constructor
  · exact (hex hRne hSne hUne hVne hR hS).trans
      (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact (hex hUne hVne hRne hSne hU hV).trans
      (max_le_max (le_max_right _ _) (le_max_right _ _))

end ExcessAndHausdorff

/-! ### Comparison with Symmetric Hausdorff Distance, Completeness, and Fixed Points -/

section CompletenessAndFixedPoints

variable {X : Type*}

/-- Helper: $H_d(A, B) \le 2 H_p(A, B)$ when `dist = partialSymmDist p`. -/
private lemma hausdorffDist_le_of_dist_eq {X : Type*} [MetricSpace X] {p : X → X → ℝ}
    (hp : IsPartialMetric p) (hdist : ∀ x y, dist x y = partialSymmDist p x y)
    {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) :
    Metric.hausdorffDist A B ≤ 2 * partialHausdorffDist p A B := by
  have hAp : IsPartialBounded p A :=
    isPartialBounded_of_isBounded_of_dist_eq hp hdist hAne hAb
  have hBp : IsPartialBounded p B :=
    isPartialBounded_of_isBounded_of_dist_eq hp hdist hBne hBb
  refine Metric.hausdorffDist_le_of_infDist (by linarith [hp.partialHausdorffDist_nonneg A B])
    (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · have hhalf : Metric.infDist a B / 2 ≤ partialPtSetDist p a B := by
      refine (hp.le_partialPtSetDist_iff hBne).mpr fun b hb ↦ ?_
      have h1 : Metric.infDist a B ≤ dist a b := Metric.infDist_le_dist_of_mem hb
      have h2 : dist a b ≤ 2 * p a b := by
        rw [hdist]
        exact hp.partialSymmDist_le_two_mul a b
      linarith
    have hpt : partialPtSetDist p a B ≤ partialExcess p A B :=
      le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hAp B) ⟨a, ha, rfl⟩
    have hmax : partialExcess p A B ≤ partialHausdorffDist p A B := by
      rw [partialHausdorffDist_apply]
      exact le_max_left _ _
    linarith
  · have hhalf : Metric.infDist b A / 2 ≤ partialPtSetDist p b A := by
      refine (hp.le_partialPtSetDist_iff hAne).mpr fun a ha ↦ ?_
      have h1 : Metric.infDist b A ≤ dist b a := Metric.infDist_le_dist_of_mem ha
      have h2 : dist b a ≤ 2 * p b a := by
        rw [hdist]
        exact hp.partialSymmDist_le_two_mul b a
      linarith
    have hpt : partialPtSetDist p b A ≤ partialExcess p B A :=
      le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp hBp A) ⟨b, hb, rfl⟩
    have hmax : partialExcess p B A ≤ partialHausdorffDist p A B := by
      rw [partialHausdorffDist_apply]
      exact le_max_right _ _
    linarith

/-- Helper: $H_p(A, B) \le \frac{1}{2}(H_d(A, B) + H_p(A, A) + H_p(B, B))$ when
`dist = partialSymmDist p`. -/
private lemma partialHausdorffDist_le_half_add_of_dist_eq {X : Type*} [MetricSpace X]
    {p : X → X → ℝ} (hp : IsPartialMetric p) (hdist : ∀ x y, dist x y = partialSymmDist p x y)
    {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) :
    partialHausdorffDist p A B ≤
      (Metric.hausdorffDist A B + partialHausdorffDist p A A + partialHausdorffDist p B B) /
        2 := by
  have hAp : IsPartialBounded p A :=
    isPartialBounded_of_isBounded_of_dist_eq hp hdist hAne hAb
  have hBp : IsPartialBounded p B :=
    isPartialBounded_of_isBounded_of_dist_eq hp hdist hBne hBb
  have hfinAB : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAb hBb
  have hfinBA : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hBne hAne hBb hAb
  have hselfA : ∀ a ∈ A, p a a ≤ partialHausdorffDist p A A := fun a ha ↦ by
    rw [partialHausdorffDist_apply, max_self, hp.partialExcess_self]
    exact le_csSup (bddAbove_self_of_isPartialBounded hp hAp) ⟨a, ha, rfl⟩
  have hselfB : ∀ b ∈ B, p b b ≤ partialHausdorffDist p B B := fun b hb ↦ by
    rw [partialHausdorffDist_apply, max_self, hp.partialExcess_self]
    exact le_csSup (bddAbove_self_of_isPartialBounded hp hBp) ⟨b, hb, rfl⟩
  rw [partialHausdorffDist_apply, max_le_iff]
  constructor
  · rw [partialExcess_apply]
    refine csSup_le (hAne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hinf : 2 * partialPtSetDist p a B - partialHausdorffDist p A A -
        partialHausdorffDist p B B ≤ Metric.infDist a B := by
      refine (Metric.le_infDist hBne).mpr fun b hb ↦ ?_
      have h1 : partialPtSetDist p a B ≤ p a b := hp.partialPtSetDist_le_of_mem a hb
      have h2 : dist a b = 2 * p a b - p a a - p b b := by
        rw [hdist, partialSymmDist_apply]
      have h3 := hselfA a ha
      have h4 := hselfB b hb
      linarith
    have hhd : Metric.infDist a B ≤ Metric.hausdorffDist A B :=
      Metric.infDist_le_hausdorffDist_of_mem ha hfinAB
    linarith
  · rw [partialExcess_apply]
    refine csSup_le (hBne.image _) ?_
    rintro _ ⟨b, hb, rfl⟩
    have hinf : 2 * partialPtSetDist p b A - partialHausdorffDist p A A -
        partialHausdorffDist p B B ≤ Metric.infDist b A := by
      refine (Metric.le_infDist hAne).mpr fun a ha ↦ ?_
      have h1 : partialPtSetDist p b A ≤ p b a := hp.partialPtSetDist_le_of_mem b ha
      have h2 : dist b a = 2 * p b a - p b b - p a a := by
        rw [hdist, partialSymmDist_apply]
      have h3 := hselfA a ha
      have h4 := hselfB b hb
      linarith
    have hhd : Metric.infDist b A ≤ Metric.hausdorffDist A B := by
      rw [Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hb hfinBA
    linarith

/-- Upper bound on the induced symmetric Hausdorff distance in terms of
`PaperLib.Metric.partialHausdorffDist`: $H_{p^S}(A, B) \le 2 H_p(A, B)$ for nonempty bounded sets
in `partialSymmMetricSpace`. -/
theorem IsPartialMetric.hausdorffDist_partialSymm_le {p : X → X → ℝ} (hp : IsPartialMetric p)
    {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAb : @Bornology.IsBounded X hp.partialSymmMetricSpace.toPseudoMetricSpace.toBornology A)
    (hBb : @Bornology.IsBounded X hp.partialSymmMetricSpace.toPseudoMetricSpace.toBornology B) :
    @Metric.hausdorffDist X hp.partialSymmMetricSpace.toPseudoMetricSpace A B ≤
      2 * partialHausdorffDist p A B :=
  @hausdorffDist_le_of_dist_eq X hp.partialSymmMetricSpace p hp
    hp.partialSymmMetricSpace_dist A B hAne hBne hAb hBb

/-- Upper bound on `PaperLib.Metric.partialHausdorffDist` in terms of the induced symmetric
Hausdorff distance and self-distances:
$H_p(A, B) \le \frac{1}{2}\bigl(H_{p^S}(A, B) + H_p(A, A) + H_p(B, B)\bigr)$. -/
theorem IsPartialMetric.partialHausdorffDist_le_half_add {p : X → X → ℝ} (hp : IsPartialMetric p)
    {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAb : @Bornology.IsBounded X hp.partialSymmMetricSpace.toPseudoMetricSpace.toBornology A)
    (hBb : @Bornology.IsBounded X hp.partialSymmMetricSpace.toPseudoMetricSpace.toBornology B) :
    partialHausdorffDist p A B ≤
      (@Metric.hausdorffDist X hp.partialSymmMetricSpace.toPseudoMetricSpace A B +
        partialHausdorffDist p A A + partialHausdorffDist p B B) / 2 :=
  @partialHausdorffDist_le_half_add_of_dist_eq X hp.partialSymmMetricSpace p hp
    hp.partialSymmMetricSpace_dist A B hAne hBne hAb hBb

/-- Helper for `exists_tendsto_partialHausdorff_of_cauchy` over an abstract complete metric space
whose distance agrees with $p^S$. -/
private lemma exists_tendsto_partialHausdorff_of_cauchy_aux {X : Type*} [MetricSpace X]
    [CompleteSpace X] {p : X → X → ℝ} (hp : IsPartialMetric p)
    (hdist : ∀ x y, dist x y = partialSymmDist p x y)
    (A : ℕ → TopologicalSpace.NonemptyCompacts X)
    (hA : Tendsto (fun q : ℕ × ℕ ↦ partialHausdorffDist p (A q.1) (A q.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    ∃ U : TopologicalSpace.NonemptyCompacts X,
      partialHausdorffDist p U U = 0 ∧
        Tendsto (fun n ↦ partialHausdorffDist p (A n) U) atTop (nhds 0) := by
  have hcauchy : CauchySeq A := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hmem : {q : ℕ × ℕ | partialHausdorffDist p (A q.1) (A q.2) < ε / 2} ∈
        atTop ×ˢ atTop := by
      have hball : Metric.ball (0 : ℝ) (ε / 2) ∈ nhds (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (half_pos hε)
      filter_upwards [hA hball] with q hq
      have hq' : |partialHausdorffDist p (A q.1) (A q.2) - 0| < ε / 2 := hq
      rwa [sub_zero, abs_of_nonneg (hp.partialHausdorffDist_nonneg _ _)] at hq'
    rcases Filter.mem_prod_iff.mp hmem with ⟨S₁, hS₁, S₂, hS₂, hS⟩
    rcases mem_atTop_sets.mp hS₁ with ⟨N₁, hN₁⟩
    rcases mem_atTop_sets.mp hS₂ with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hlt : partialHausdorffDist p (A m) (A n) < ε / 2 :=
      hS (Set.mk_mem_prod (hN₁ m ((le_max_left N₁ N₂).trans hm))
        (hN₂ n ((le_max_right N₁ N₂).trans hn)))
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    have hbd := hausdorffDist_le_of_dist_eq hp hdist (A m).nonempty (A n).nonempty
      (A m).isCompact.isBounded (A n).isCompact.isBounded
    exact hbd.trans_lt (by linarith)
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨U, hU⟩
  have hUdist : Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) (U : Set X))
      atTop (nhds 0) := by
    simpa only [TopologicalSpace.NonemptyCompacts.dist_eq] using
      (tendsto_iff_dist_tendsto_zero.mp hU)
  have hdiag : Tendsto (fun n : ℕ ↦ partialHausdorffDist p (A n) (A n)) atTop (nhds 0) := by
    change Tendsto ((fun q : ℕ × ℕ ↦ partialHausdorffDist p (A q.1) (A q.2)) ∘
      fun n : ℕ ↦ (n, n)) atTop (nhds 0)
    exact hA.comp (tendsto_id.prodMk tendsto_id)
  have hUself_le : ∀ n : ℕ, partialHausdorffDist p U U ≤
      partialHausdorffDist p (A n) (A n) + Metric.hausdorffDist (A n : Set X) (U : Set X) := by
    intro n
    have hAnp : IsPartialBounded p (A n : Set X) :=
      isPartialBounded_of_isBounded_of_dist_eq hp hdist (A n).nonempty (A n).isCompact.isBounded
    have hfin : Metric.hausdorffEDist (A n : Set X) (U : Set X) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (A n).nonempty U.nonempty
        (A n).isCompact.isBounded U.isCompact.isBounded
    rw [partialHausdorffDist_apply, max_self, hp.partialExcess_self]
    refine csSup_le (U.nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlt : Metric.hausdorffDist (A n : Set X) (U : Set X) <
        Metric.hausdorffDist (A n : Set X) (U : Set X) + ε := by linarith
    rcases Metric.exists_dist_lt_of_hausdorffDist_lt' hu hlt hfin with ⟨a, ha, hau⟩
    have hosc : |p a a - p u u| ≤ partialSymmDist p a u := hp.abs_sub_self_le_partialSymmDist a u
    have hpaa : p a a ≤ partialHausdorffDist p (A n) (A n) := by
      rw [partialHausdorffDist_apply, max_self, hp.partialExcess_self]
      exact le_csSup (bddAbove_self_of_isPartialBounded hp hAnp) ⟨a, ha, rfl⟩
    rw [hdist] at hau
    rw [abs_sub_le_iff] at hosc
    linarith
  have hsum_tendsto : Tendsto (fun n : ℕ ↦ partialHausdorffDist p (A n) (A n) +
      Metric.hausdorffDist (A n : Set X) (U : Set X)) atTop (nhds (0 + 0)) :=
    hdiag.add hUdist
  rw [add_zero] at hsum_tendsto
  have hUself : partialHausdorffDist p U U = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_tendsto hUself_le)
      (hp.partialHausdorffDist_nonneg U U)
  refine ⟨U, hUself, ?_⟩
  have hrhs : Tendsto (fun n ↦ (Metric.hausdorffDist (A n : Set X) (U : Set X) +
      partialHausdorffDist p (A n) (A n) + partialHausdorffDist p U U) / 2)
      atTop (nhds ((0 + 0 + 0) / 2)) := by
    have hUconst : Tendsto (fun _ : ℕ ↦ partialHausdorffDist p U U) atTop (nhds 0) := by
      rw [hUself]
      exact tendsto_const_nhds
    exact ((hUdist.add hdiag).add hUconst).div_const 2
  have hzero : (0 + 0 + 0 : ℝ) / 2 = 0 := by norm_num
  rw [hzero] at hrhs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun n ↦ hp.partialHausdorffDist_nonneg (A n) U)
    (fun n ↦ partialHausdorffDist_le_half_add_of_dist_eq hp hdist (A n).nonempty U.nonempty
      (A n).isCompact.isBounded U.isCompact.isBounded)

/-- Zero-Cauchy completeness of `TopologicalSpace.NonemptyCompacts` in `partialSymmMetricSpace`
with respect to `PaperLib.Metric.partialHausdorffDist` when `(X, p)` is complete. -/
theorem IsPartialMetric.exists_tendsto_partialHausdorff_of_cauchy {p : X → X → ℝ}
    (hp : IsPartialMetric p) (hcomp : IsMetricLikeComplete p)
    (A : ℕ → @TopologicalSpace.NonemptyCompacts X
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace)
    (hA : Tendsto (fun q : ℕ × ℕ ↦ partialHausdorffDist p (A q.1) (A q.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    ∃ U : @TopologicalSpace.NonemptyCompacts X
        hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace,
      partialHausdorffDist p U U = 0 ∧
        Tendsto (fun n ↦ partialHausdorffDist p (A n) U) atTop (nhds 0) :=
  @exists_tendsto_partialHausdorff_of_cauchy_aux X hp.partialSymmMetricSpace
    (hp.isMetricLikeComplete_iff_completeSpace_partialSymm.mp hcomp) p hp
    hp.partialSymmMetricSpace_dist A hA

/-- Aydi–Abbas–Vetro fixed-point theorem: every multivalued partial-Hausdorff contraction
$T : X \to CB^p(X)$ with Lipschitz constant $k \in [0, 1)$ on a complete partial metric space
$(X, p)$ admits a fixed point $u \in T u$. -/
theorem IsPartialMetric.exists_fixedPt_partialHausdorff_contraction [Nonempty X]
    {p : X → X → ℝ} (hp : IsPartialMetric p) (hcomp : IsMetricLikeComplete p)
    (T : X → PartialClosedBoundeds p) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hT : ∀ x y : X, partialHausdorffDist p (T x) (T y) ≤ k * p x y) :
    ∃ u : X, u ∈ T u := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  have _ : CompleteSpace X := hp.isMetricLikeComplete_iff_completeSpace_partialSymm.mp hcomp
  let c : ℝ := (k + 1) / 2
  have hkc : k < c := by dsimp [c]; linarith
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hstep : ∀ (x y : X), y ∈ T x → ∃ z ∈ T y, p y z ≤ c * p x y := by
    intro x y hy
    rcases (hp.nonneg x y).eq_or_lt' with hxy0 | hxy_pos
    · have hxy : x = y := hp.eq_of_eq_zero hxy0
      have hyy : p y y = 0 := hp.self_eq_zero_of_eq_zero (by simpa [hxy] using hxy0)
      refine ⟨y, hxy ▸ hy, by rw [hxy0, hyy, mul_zero]⟩
    · have hpt : partialPtSetDist p y (T y) < c * p x y := by
        have h1 : partialPtSetDist p y (T y) ≤ partialExcess p (T x) (T y) :=
          le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp (T x).isBounded (T y))
            ⟨y, hy, rfl⟩
        have h2 : partialExcess p (T x) (T y) ≤ partialHausdorffDist p (T x) (T y) := by
          rw [partialHausdorffDist_apply]
          exact le_max_left _ _
        have h3 : partialHausdorffDist p (T x) (T y) ≤ k * p x y := hT x y
        have h4 : k * p x y < c * p x y := mul_lt_mul_of_pos_right hkc hxy_pos
        linarith
      rcases hp.exists_lt_of_partialPtSetDist_lt (T y).nonempty hpt with ⟨z, hz, hyz⟩
      exact ⟨z, hz, hyz.le⟩
  let x₀ : X := Classical.arbitrary X
  have hx₁_ex := (T x₀).nonempty
  let x₁ : X := hx₁_ex.some
  have hx₁ : x₁ ∈ T x₀ := hx₁_ex.some_mem
  let seq : ℕ → Σ a : X, {b : X // b ∈ T a} := fun n ↦ Nat.recOn n ⟨x₀, ⟨x₁, hx₁⟩⟩
    fun _ s ↦ ⟨s.2.val, ⟨(hstep s.1 s.2.val s.2.property).choose,
        (hstep s.1 s.2.val s.2.property).choose_spec.1⟩⟩
  let x : ℕ → X := fun n ↦ (seq n).1
  have hx_mem : ∀ n : ℕ, x (n + 1) ∈ T (x n) := fun n ↦ (seq n).2.property
  have hx_step : ∀ n : ℕ, p (x (n + 1)) (x (n + 2)) ≤ c * p (x n) (x (n + 1)) := by
    intro n
    exact (hstep (seq n).1 (seq n).2.val (seq n).2.property).choose_spec.2
  have hx_geom : ∀ n : ℕ, p (x n) (x (n + 1)) ≤ p (x 0) (x 1) * c ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        p (x (n + 1)) (x (n + 2)) ≤ c * p (x n) (x (n + 1)) := hx_step n
        _ ≤ c * (p (x 0) (x 1) * c ^ n) := mul_le_mul_of_nonneg_left ih hc0
        _ = p (x 0) (x 1) * c ^ (n + 1) := by ring
  have hcauchy : CauchySeq x := by
    refine cauchySeq_of_le_geometric c (2 * p (x 0) (x 1)) hc1 fun n ↦ ?_
    rw [hp.partialSymmMetricSpace_dist]
    exact (hp.partialSymmDist_le_two_mul (x n) (x (n + 1))).trans (by linarith [hx_geom n])
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨u, hu⟩
  rcases hp.tendsto_partialSymm_iff.mp hu with ⟨hmn, hn⟩
  have hdiag : Tendsto (fun n : ℕ ↦ p (x n) (x n)) atTop (nhds (p u u)) :=
    hmn.comp (tendsto_id.prodMk tendsto_id)
  have hpow : Tendsto (fun n : ℕ ↦ p (x 0) (x 1) * c ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
  have hdiag0 : Tendsto (fun n : ℕ ↦ p (x n) (x n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ hp.nonneg (x n) (x n))
      (fun n ↦ (hp.self_le (x n) (x (n + 1))).trans (hx_geom n))
  have huu : p u u = 0 := tendsto_nhds_unique hdiag hdiag0
  have hnu : Tendsto (fun n : ℕ ↦ p (x n) u) atTop (nhds 0) := by rwa [huu] at hn
  have hnu_shift : Tendsto (fun n : ℕ ↦ p (x (n + 1)) u) atTop (nhds 0) :=
    hnu.comp (tendsto_add_atTop_nat 1)
  have hrhs_tendsto : Tendsto (fun n : ℕ ↦ p (x (n + 1)) u + k * p (x n) u) atTop
      (nhds (0 + k * 0)) := hnu_shift.add (tendsto_const_nhds.mul hnu)
  rw [mul_zero, add_zero] at hrhs_tendsto
  have hle_rhs : ∀ n : ℕ, partialPtSetDist p u (T u) ≤ p (x (n + 1)) u + k * p (x n) u := by
    intro n
    have htri := hp.partialPtSetDist_triangle u (x (n + 1)) (T u)
    have h1 : p u (x (n + 1)) = p (x (n + 1)) u := hp.symm u (x (n + 1))
    have h2 : 0 ≤ p (x (n + 1)) (x (n + 1)) := hp.nonneg _ _
    have h3 : partialPtSetDist p (x (n + 1)) (T u) ≤ partialExcess p (T (x n)) (T u) :=
      le_csSup (bddAbove_partialPtSetDist_of_isPartialBounded hp (T (x n)).isBounded (T u))
        ⟨x (n + 1), hx_mem n, rfl⟩
    have h4 : partialExcess p (T (x n)) (T u) ≤ partialHausdorffDist p (T (x n)) (T u) := by
      rw [partialHausdorffDist_apply]
      exact le_max_left _ _
    have h5 : partialHausdorffDist p (T (x n)) (T u) ≤ k * p (x n) u := hT (x n) u
    linarith
  have hdist0 : partialPtSetDist p u (T u) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tendsto hle_rhs)
      (hp.partialPtSetDist_nonneg u (T u))
  have hcl : u ∈ @closure X (partialMetricTopology p) (T u) :=
    (hp.mem_closure_partialMetricTopology_iff (T u).nonempty).mpr (hdist0.trans huu.symm)
  refine ⟨u, ?_⟩
  change u ∈ (T u : Set X)
  rwa [@IsClosed.closure_eq X (partialMetricTopology p) (T u : Set X) (T u).isClosed] at hcl

end CompletenessAndFixedPoints

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- A genuine non-metric partial metric on `ℝ`: `p(x, y) = |x - y| + max |x| |y|`. -/
private noncomputable def absMaxPartial (x y : ℝ) : ℝ :=
  |x - y| + max |x| |y|

private lemma absMaxPartial_self (x : ℝ) : absMaxPartial x x = |x| := by
  simp only [absMaxPartial, sub_self, abs_zero, zero_add, max_self]

private lemma isPartialMetric_absMaxPartial : IsPartialMetric absMaxPartial := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact add_nonneg (abs_nonneg _) (le_trans (abs_nonneg x) (le_max_left _ _))
  · constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨hxx, hyx⟩
      rw [absMaxPartial_self, absMaxPartial_self] at hxx
      rw [absMaxPartial_self, absMaxPartial] at hyx
      have hmax : max |x| |y| = |y| := by rw [hxx, max_self]
      rw [hmax] at hyx
      exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
  · rw [absMaxPartial_self, absMaxPartial]
    linarith [abs_nonneg (x - y), le_max_left |x| |y|]
  · simp only [absMaxPartial, abs_sub_comm, max_comm]
  · rw [absMaxPartial_self, absMaxPartial, absMaxPartial, absMaxPartial]
    have h1 : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
    have h2 : max |x| |z| ≤ max |x| |y| + max |y| |z| - |y| := by
      rw [max_le_iff]
      exact ⟨by linarith [le_max_left |x| |y|, le_max_left |y| |z|],
        by linarith [le_max_right |x| |y|, le_max_right |y| |z|]⟩
    linarith

private lemma abs_sub_le_partialSymmDist_absMaxPartial (x y : ℝ) :
    |x - y| ≤ partialSymmDist absMaxPartial x y := by
  rw [partialSymmDist_apply, absMaxPartial_self, absMaxPartial_self, absMaxPartial]
  linarith [abs_nonneg (x - y), le_max_left |x| |y|, le_max_right |x| |y|]

private lemma partialSymmDist_absMaxPartial_le_three_mul (x y : ℝ) :
    partialSymmDist absMaxPartial x y ≤ 3 * |x - y| := by
  rw [partialSymmDist_apply, absMaxPartial_self, absMaxPartial_self, absMaxPartial]
  have hle1 : |x| - |y| ≤ |x - y| := by
    have h := abs_add_le (x - y) y
    rw [sub_add_cancel] at h
    linarith
  have hle2 : |y| - |x| ≤ |x - y| := by
    have h := abs_add_le (y - x) x
    rw [sub_add_cancel, abs_sub_comm] at h
    linarith
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

private lemma isMetricLikeComplete_absMaxPartial : IsMetricLikeComplete absMaxPartial := by
  rw [isPartialMetric_absMaxPartial.isMetricLikeComplete_iff_completeSpace_partialSymm]
  refine @Metric.complete_of_cauchySeq_tendsto ℝ
    isPartialMetric_absMaxPartial.partialSymmMetricSpace.toPseudoMetricSpace fun x hx ↦ ?_
  have hx_real : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases (@Metric.cauchySeq_iff ℝ ℕ
      isPartialMetric_absMaxPartial.partialSymmMetricSpace.toPseudoMetricSpace _ _ x).mp hx
      ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : partialSymmDist absMaxPartial (x m) (x n) < ε := by
      simpa only [isPartialMetric_absMaxPartial.partialSymmMetricSpace_dist] using hN m hm n hn
    rw [Real.dist_eq]
    exact (abs_sub_le_partialSymmDist_absMaxPartial (x m) (x n)).trans_lt hdist
  rcases cauchySeq_tendsto_of_complete hx_real with ⟨l, hl⟩
  refine ⟨l, (@Metric.tendsto_atTop ℝ ℕ
    isPartialMetric_absMaxPartial.partialSymmMetricSpace.toPseudoMetricSpace _ _ x l).mpr
    fun ε hε ↦ ?_⟩
  rcases Metric.tendsto_atTop.mp hl (ε / 3) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist : |x n - l| < ε / 3 := by simpa only [Real.dist_eq] using hN n hn
  rw [isPartialMetric_absMaxPartial.partialSymmMetricSpace_dist]
  exact (partialSymmDist_absMaxPartial_le_three_mul (x n) l).trans_lt (by linarith)

private lemma isPartialClosed_absMaxPartial_Icc (r : ℝ) :
    IsPartialClosed absMaxPartial (Set.Icc (-r) r) := by
  have hopen : @IsOpen ℝ (partialMetricTopology absMaxPartial) (Set.Icc (-r) r)ᶜ := by
    rw [@TopologicalSpace.IsTopologicalBasis.isOpen_iff ℝ (partialMetricTopology absMaxPartial)
      _ _ isPartialMetric_absMaxPartial.isTopologicalBasis_metricLikeBall]
    intro y hy
    rcases Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl y hy with ⟨ε, hε, hball⟩
    refine ⟨metricLikeBall absMaxPartial y ε, ⟨y, ε, hε, rfl⟩,
      mem_metricLikeBall_self absMaxPartial y hε, fun z hz ↦ hball ?_⟩
    rw [mem_metricLikeBall_iff, absMaxPartial_self, absMaxPartial] at hz
    have hnonneg : 0 ≤ |y - z| + max |y| |z| - |y| := by
      linarith [abs_nonneg (y - z), le_max_left |y| |z|]
    rw [abs_of_nonneg hnonneg] at hz
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm z y]
    linarith [le_max_left |y| |z|]
  rw [isPartialClosed_iff]
  exact (@isOpen_compl_iff ℝ (Set.Icc (-r) r) (partialMetricTopology absMaxPartial)).mp hopen

private lemma isPartialBounded_absMaxPartial_Icc (r : ℝ) :
    IsPartialBounded absMaxPartial (Set.Icc (-r) r) := by
  refine isPartialBounded_iff.mpr ⟨0, 2 * max r 0 + 1, by linarith [le_max_right r 0],
    fun a ha ↦ ?_⟩
  rcases ha with ⟨ha1, ha2⟩
  have ha_abs : |a| ≤ max r 0 :=
    abs_le.mpr ⟨by linarith [le_max_left r 0], by linarith [le_max_left r 0]⟩
  simp only [absMaxPartial, sub_zero, abs_zero, zero_sub, abs_neg,
    max_eq_right (abs_nonneg a), max_self, zero_add]
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma isCompact_partialSymm_absMaxPartial_Icc (r : ℝ) :
    @IsCompact ℝ
      isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      (Set.Icc (-r) r) := by
  have hcont : @Continuous ℝ ℝ inferInstance
      isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      id := by
    rw [@Metric.continuous_iff ℝ ℝ inferInstance
      isPartialMetric_absMaxPartial.partialSymmMetricSpace.toPseudoMetricSpace id]
    intro x ε hε
    refine ⟨ε / 3, by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy
    rw [isPartialMetric_absMaxPartial.partialSymmMetricSpace_dist]
    exact (partialSymmDist_absMaxPartial_le_three_mul y x).trans_lt (by linarith)
  simpa only [Set.image_id] using
    (@IsCompact.image ℝ ℝ inferInstance
      isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      (Set.Icc (-r) r) id isCompact_Icc hcont)

private noncomputable def absMaxCompactsCarrier
    (K : @TopologicalSpace.NonemptyCompacts ℝ
      isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace) :
    Set ℝ :=
  @TopologicalSpace.Compacts.carrier ℝ
    isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    (@TopologicalSpace.NonemptyCompacts.toCompacts ℝ
      isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace K)

private lemma partialExcess_absMaxPartial_Icc_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    partialExcess absMaxPartial (Set.Icc (-r) r) (Set.Icc (-s) s) ≤ 2 * r := by
  rw [partialExcess_apply]
  have hne : (Set.Icc (-r) r).Nonempty := ⟨0, by constructor <;> linarith⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-s) s := ⟨by linarith, hs⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  have hpt : partialPtSetDist absMaxPartial a (Set.Icc (-s) s) ≤ absMaxPartial a 0 :=
    isPartialMetric_absMaxPartial.partialPtSetDist_le_of_mem a h0
  have ha0 : absMaxPartial a 0 = 2 * |a| := by
    simp only [absMaxPartial, sub_zero, abs_zero, max_eq_left (abs_nonneg a)]
    ring
  have ha_abs : |a| ≤ r := abs_le.mpr ha
  linarith

private lemma partialHausdorffDist_absMaxPartial_Icc_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    partialHausdorffDist absMaxPartial (Set.Icc (-r) r) (Set.Icc (-s) s) ≤ max (2 * r) (2 * s) := by
  rw [partialHausdorffDist_apply]
  exact max_le ((partialExcess_absMaxPartial_Icc_le hr hs).trans (le_max_left _ _))
    ((partialExcess_absMaxPartial_Icc_le hs hr).trans (le_max_right _ _))

example : ¬ ∃ m : MetricSpace ℝ, ∀ x y, @dist ℝ m.toDist x y = absMaxPartial x y := by
  rintro ⟨m, hm⟩
  have hdist : @dist ℝ m.toDist 1 1 = 0 := @dist_self _ m.toPseudoMetricSpace 1
  have hself : absMaxPartial 1 1 = 1 := by simp only [absMaxPartial_self, abs_one]
  linarith [hm 1 1]

example (x : ℝ) (hx : x ≠ 0) :
    ∃ A : PartialClosedBoundeds absMaxPartial,
      (A : Set ℝ) = Set.Icc (-(|x| / 8)) (|x| / 8) ∧ (A : Set ℝ).Nontrivial := by
  have hr : 0 ≤ |x| / 8 := by positivity
  refine ⟨⟨Set.Icc (-(|x| / 8)) (|x| / 8), ⟨0, by constructor <;> linarith⟩,
    isPartialClosed_absMaxPartial_Icc _, isPartialBounded_absMaxPartial_Icc _⟩, rfl, ?_⟩
  have hpos : 0 < |x| / 8 := by positivity
  exact ⟨-(|x| / 8), ⟨le_rfl, by linarith⟩, |x| / 8, ⟨by linarith, le_rfl⟩, by linarith⟩

example :
    ∃ (A : ℕ → @TopologicalSpace.NonemptyCompacts ℝ
        isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace),
      (∀ n : ℕ, absMaxCompactsCarrier (A n) =
          Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) ∧
        ∃ U : @TopologicalSpace.NonemptyCompacts ℝ
            isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace,
          partialHausdorffDist absMaxPartial (absMaxCompactsCarrier U)
              (absMaxCompactsCarrier U) = 0 ∧
            Tendsto (fun n ↦
              partialHausdorffDist absMaxPartial (absMaxCompactsCarrier (A n))
                (absMaxCompactsCarrier U))
              atTop (nhds 0) := by
  let A : ℕ → @TopologicalSpace.NonemptyCompacts ℝ
      isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace :=
    fun n ↦ @TopologicalSpace.NonemptyCompacts.mk ℝ
      isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      (@TopologicalSpace.Compacts.mk ℝ
        isPartialMetric_absMaxPartial.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
        (Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)))
        (isCompact_partialSymm_absMaxPartial_Icc _))
      ⟨0, by have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
             exact ⟨by linarith, h0⟩⟩
  have hA_eq : ∀ n : ℕ, absMaxCompactsCarrier (A n) =
      Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) := fun _ ↦ rfl
  have hA : Tendsto (fun q : ℕ × ℕ ↦
      partialHausdorffDist absMaxPartial (absMaxCompactsCarrier (A q.fst))
        (absMaxCompactsCarrier (A q.snd)))
      (atTop ×ˢ atTop) (nhds 0) := by
    have h1 : Tendsto (fun q : ℕ × ℕ ↦ (2 : ℝ) * (1 / ((q.fst : ℝ) + 1)))
        (atTop ×ˢ atTop) (nhds (2 * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)
    have h2 : Tendsto (fun q : ℕ × ℕ ↦ (2 : ℝ) * (1 / ((q.snd : ℝ) + 1)))
        (atTop ×ˢ atTop) (nhds (2 * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)
    have hmax : Tendsto (fun q : ℕ × ℕ ↦
        max ((2 : ℝ) * (1 / ((q.fst : ℝ) + 1))) ((2 : ℝ) * (1 / ((q.snd : ℝ) + 1))))
        (atTop ×ˢ atTop) (nhds 0) := by
      simpa only [mul_zero, max_self] using h1.max h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
      (fun q ↦ isPartialMetric_absMaxPartial.partialHausdorffDist_nonneg _ _) (fun q ↦ ?_)
    rw [hA_eq, hA_eq]
    exact partialHausdorffDist_absMaxPartial_Icc_le (by positivity) (by positivity)
  exact ⟨A, fun _ ↦ rfl, isPartialMetric_absMaxPartial.exists_tendsto_partialHausdorff_of_cauchy
    isMetricLikeComplete_absMaxPartial A hA⟩

example :
    ∃ (T : ℝ → PartialClosedBoundeds absMaxPartial),
      (∀ x : ℝ, (T x : Set ℝ) = Set.Icc (-(|x| / 8)) (|x| / 8)) ∧
        (∀ x y : ℝ, partialHausdorffDist absMaxPartial (T x) (T y) ≤
          (1 / 2 : ℝ) * absMaxPartial x y) ∧
        ∃ u : ℝ, u ∈ T u := by
  let T : ℝ → PartialClosedBoundeds absMaxPartial := fun x ↦
    ⟨Set.Icc (-(|x| / 8)) (|x| / 8), ⟨0, by constructor <;> linarith [abs_nonneg x]⟩,
      isPartialClosed_absMaxPartial_Icc _, isPartialBounded_absMaxPartial_Icc _⟩
  have hT_eq : ∀ x : ℝ, (T x : Set ℝ) = Set.Icc (-(|x| / 8)) (|x| / 8) := fun _ ↦ rfl
  have hT : ∀ x y : ℝ, partialHausdorffDist absMaxPartial (T x) (T y) ≤
      (1 / 2 : ℝ) * absMaxPartial x y := by
    intro x y
    rw [hT_eq, hT_eq]
    have hbd := partialHausdorffDist_absMaxPartial_Icc_le
      (show 0 ≤ |x| / 8 by positivity) (show 0 ≤ |y| / 8 by positivity)
    have hrhs : max (2 * (|x| / 8)) (2 * (|y| / 8)) ≤ (1 / 2 : ℝ) * absMaxPartial x y := by
      rw [absMaxPartial, max_le_iff]
      constructor
      · linarith [abs_nonneg x, abs_nonneg (x - y), le_max_left |x| |y|]
      · linarith [abs_nonneg y, abs_nonneg (x - y), le_max_right |x| |y|]
    exact hbd.trans hrhs
  exact ⟨T, fun _ ↦ rfl, hT,
    isPartialMetric_absMaxPartial.exists_fixedPt_partialHausdorff_contraction
      isMetricLikeComplete_absMaxPartial T (by norm_num) (by norm_num) hT⟩

end NonVacuityWitnesses

end PaperLib.Metric
