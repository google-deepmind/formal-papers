module

public import PaperLib.Topology.UniformSpace.UniformCharacter
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Weak Metrics, Symmetrization, Topologies, and Log-Supremum Ratios

This module develops asymmetric weak metrics (`Metric.IsWeakMetric`,
`Metric.IsAsymmetricWeakMetric`) on top of `QuasiUniformity.IsQuasiPseudometric`, their
symmetrization `Metric.symmetrizeDist` and canonical `MetricSpace` (`Metric.symmetrizeMetricSpace`),
the induced quasi-uniformity (`Metric.weakMetricUniformity`) and forward open-ball topology
(`Metric.weakMetricTopology`), weak Cauchy sequences and weak completeness (`Metric.IsWeakCauchy`,
`Metric.IsWeakComplete`), pairwise quasi-isometries and subset-localized rough equivalence
(`Metric.ArePairwiseQuasiIsometricWith`, `Metric.ArePairwiseQuasiIsometric`,
`Metric.AreRoughlyEquivalentOn`), and guarded logarithmic supremum ratio calculus
(`Metric.ratioSet`, `Metric.supRatio`, `Metric.logSupRatio`, `Metric.symLogSupRatio`).

## Main declarations

- `Metric.IsWeakMetric`, `Metric.IsAsymmetricWeakMetric`: asymmetric point-separating
  quasi-pseudometrics and strictly asymmetric weak metrics.
- `Metric.symmetrizeDist`, `Metric.symmetrizeMetricSpace`: symmetrized distance
  $\max(\delta(x, y), \delta(y, x))$ and its canonical `MetricSpace` structure.
- `Metric.weakMetricEntourageBase`, `Metric.weakMetricUniformity`, `Metric.weakMetricTopology`,
  `Metric.HaveEquivalentSmallBalls`: bridge from quasi-pseudometrics to
  `QuasiUniformity.preUniformityOfBase`, openness and convergence characterizations for
  `weakMetricTopology`, and equality of induced topologies under small-ball equivalence.
- `Metric.IsWeakCauchy`, `Metric.IsWeakComplete`: forward Cauchy sequences and weak completeness,
  equivalence with convergence in `weakMetricTopology`, and transfer under comparison bounds.
- `Metric.ArePairwiseQuasiIsometricWith`, `Metric.ArePairwiseQuasiIsometric`,
  `Metric.AreRoughlyEquivalentOn`: pairwise quasi-isometric equivalence, unbounded separation
  obstruction, and thick-set rough equivalence preserving divergence to infinity.
- `Metric.ratioSet`, `Metric.supRatio`, `Metric.logSupRatio`, `Metric.symLogSupRatio`: guarded
  supremum-ratio and logarithmic supremum-ratio calculus, submultiplicativity, triangle
  inequality, approximation and sequential-limit evaluation, scaling invariance, square-exponent
  halving, and multiplicative perturbation bounds.
- `Metric.asymmetricLinearWeakMetric`: concrete asymmetric weak metric witness on $\mathbb{R}$,
  complemented by positive and negative witnesses for weak metrics, completeness, and pairwise
  quasi-isometry.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Weak Metrics, Asymmetric Weak Metrics, and Symmetrization -/

section WeakMetrics

variable {X Y : Type*}

/-- A real-valued binary function $\delta : X \to X \to \mathbb{R}$ is a *weak metric* on $X$ if
it is a quasi-pseudometric satisfying point separation: $\delta(x, y) = 0 \implies x = y$. -/
def IsWeakMetric (δ : X → X → ℝ) : Prop :=
  QuasiUniformity.IsQuasiPseudometric δ ∧ ∀ ⦃x y : X⦄, δ x y = 0 → x = y

lemma isWeakMetric_def (δ : X → X → ℝ) :
    IsWeakMetric δ =
      (QuasiUniformity.IsQuasiPseudometric δ ∧ ∀ ⦃x y : X⦄, δ x y = 0 → x = y) := rfl

@[simp, grind =]
lemma isWeakMetric_iff {δ : X → X → ℝ} :
    IsWeakMetric δ ↔
      QuasiUniformity.IsQuasiPseudometric δ ∧ ∀ ⦃x y : X⦄, δ x y = 0 → x = y := Iff.rfl

lemma IsWeakMetric.isQuasiPseudometric {δ : X → X → ℝ} (hδ : IsWeakMetric δ) :
    QuasiUniformity.IsQuasiPseudometric δ := hδ.1

lemma IsWeakMetric.nonneg {δ : X → X → ℝ} (hδ : IsWeakMetric δ) (x y : X) : 0 ≤ δ x y :=
  hδ.1.isPremetric.nonneg x y

lemma IsWeakMetric.self {δ : X → X → ℝ} (hδ : IsWeakMetric δ) (x : X) : δ x x = 0 :=
  hδ.1.isPremetric.self x

lemma IsWeakMetric.triangle {δ : X → X → ℝ} (hδ : IsWeakMetric δ) (x y z : X) :
    δ x z ≤ δ x y + δ y z := hδ.1.triangle x y z

lemma IsWeakMetric.eq_of_eq_zero {δ : X → X → ℝ} (hδ : IsWeakMetric δ) {x y : X}
    (h : δ x y = 0) : x = y := hδ.2 h

lemma IsWeakMetric.eq_zero_iff {δ : X → X → ℝ} (hδ : IsWeakMetric δ) {x y : X} :
    δ x y = 0 ↔ x = y := ⟨hδ.eq_of_eq_zero, fun h ↦ h ▸ hδ.self x⟩

lemma IsWeakMetric.pos_of_ne {δ : X → X → ℝ} (hδ : IsWeakMetric δ) {x y : X} (hxy : x ≠ y) :
    0 < δ x y := lt_of_le_of_ne (hδ.nonneg x y) fun h ↦ hxy (hδ.eq_of_eq_zero h.symm)

lemma IsWeakMetric.pos_iff {δ : X → X → ℝ} (hδ : IsWeakMetric δ) {x y : X} :
    0 < δ x y ↔ x ≠ y := ⟨fun h hxy ↦ by subst hxy; linarith [hδ.self x], hδ.pos_of_ne⟩

variable (X) in
/-- On any metric space $X$, `dist` is a weak metric. -/
theorem isWeakMetric_dist [MetricSpace X] : IsWeakMetric (dist : X → X → ℝ) :=
  ⟨QuasiUniformity.isQuasiPseudometric_dist X, fun _ _ h ↦ eq_of_dist_eq_zero h⟩

/-- The dual function $\delta^*(x, y) = \delta(y, x)$ is a weak metric iff $\delta$ is. -/
theorem isWeakMetric_dualPremetric_iff {δ : X → X → ℝ} :
    IsWeakMetric (QuasiUniformity.dualPremetric δ) ↔ IsWeakMetric δ := by
  simp only [isWeakMetric_iff, QuasiUniformity.isQuasiPseudometric_dualPremetric_iff,
    QuasiUniformity.dualPremetric_apply]
  exact ⟨fun ⟨hq, hs⟩ ↦ ⟨hq, fun _ _ h ↦ (hs h).symm⟩, fun ⟨hq, hs⟩ ↦ ⟨hq, fun _ _ h ↦ (hs h).symm⟩⟩

lemma IsWeakMetric.dualPremetric {δ : X → X → ℝ} (hδ : IsWeakMetric δ) :
    IsWeakMetric (QuasiUniformity.dualPremetric δ) := isWeakMetric_dualPremetric_iff.mpr hδ

/-- Pulling back a weak metric along an injective map yields a weak metric. -/
theorem IsWeakMetric.pullback {δ : Y → Y → ℝ} (hδ : IsWeakMetric δ) {f : X → Y}
    (hf : Function.Injective f) : IsWeakMetric (fun x y ↦ δ (f x) (f y)) :=
  ⟨⟨⟨fun x y ↦ hδ.nonneg (f x) (f y), fun x ↦ hδ.self (f x)⟩,
    fun x y z ↦ hδ.triangle (f x) (f y) (f z)⟩, fun _ _ h ↦ hf (hδ.eq_of_eq_zero h)⟩

/-- A binary function $\delta : X \to X \to \mathbb{R}$ is an *asymmetric weak metric* if it is a
weak metric that fails symmetry at some pair of points. -/
def IsAsymmetricWeakMetric (δ : X → X → ℝ) : Prop :=
  IsWeakMetric δ ∧ ∃ x y : X, δ x y ≠ δ y x

lemma isAsymmetricWeakMetric_def (δ : X → X → ℝ) :
    IsAsymmetricWeakMetric δ = (IsWeakMetric δ ∧ ∃ x y : X, δ x y ≠ δ y x) := rfl

@[simp, grind =]
lemma isAsymmetricWeakMetric_iff {δ : X → X → ℝ} :
    IsAsymmetricWeakMetric δ ↔ IsWeakMetric δ ∧ ∃ x y : X, δ x y ≠ δ y x := Iff.rfl

lemma IsAsymmetricWeakMetric.isWeakMetric {δ : X → X → ℝ} (hδ : IsAsymmetricWeakMetric δ) :
    IsWeakMetric δ := hδ.1

lemma IsAsymmetricWeakMetric.exists_ne {δ : X → X → ℝ} (hδ : IsAsymmetricWeakMetric δ) :
    ∃ x y : X, δ x y ≠ δ y x := hδ.2

/-- The dual function $\delta^*$ is an asymmetric weak metric iff $\delta$ is. -/
theorem isAsymmetricWeakMetric_dualPremetric_iff {δ : X → X → ℝ} :
    IsAsymmetricWeakMetric (QuasiUniformity.dualPremetric δ) ↔ IsAsymmetricWeakMetric δ := by
  simp only [isAsymmetricWeakMetric_iff, isWeakMetric_dualPremetric_iff,
    QuasiUniformity.dualPremetric_apply]
  exact and_congr_right fun _ ↦ ⟨fun ⟨x, y, h⟩ ↦ ⟨y, x, h⟩, fun ⟨x, y, h⟩ ↦ ⟨y, x, h⟩⟩

/-- A weak metric $\delta$ fails to be asymmetric iff it is symmetric everywhere. -/
theorem not_isAsymmetricWeakMetric_iff_forall_comm {δ : X → X → ℝ} (hδ : IsWeakMetric δ) :
    ¬ IsAsymmetricWeakMetric δ ↔ ∀ x y : X, δ x y = δ y x := by
  constructor
  · intro h x y
    by_contra hne
    exact h ⟨hδ, x, y, hne⟩
  · rintro hcomm ⟨_, x, y, hne⟩
    exact hne (hcomm x y)

variable (X) in
/-- On any metric space $X$, `dist` is not an asymmetric weak metric. -/
theorem not_isAsymmetricWeakMetric_dist [MetricSpace X] :
    ¬ IsAsymmetricWeakMetric (dist : X → X → ℝ) :=
  (not_isAsymmetricWeakMetric_iff_forall_comm (isWeakMetric_dist X)).mpr dist_comm

/-- Symmetrization of $\delta : X \to X \to \mathbb{R}$, given by
$\delta^s(x, y) = \max(\delta(x, y), \delta(y, x))$. -/
def symmetrizeDist (δ : X → X → ℝ) (x y : X) : ℝ := max (δ x y) (δ y x)

lemma symmetrizeDist_def (δ : X → X → ℝ) :
    symmetrizeDist δ = fun x y ↦ max (δ x y) (δ y x) := rfl

@[simp, grind =]
lemma symmetrizeDist_apply (δ : X → X → ℝ) (x y : X) :
    symmetrizeDist δ x y = max (δ x y) (δ y x) := rfl

lemma symmetrizeDist_comm (δ : X → X → ℝ) (x y : X) :
    symmetrizeDist δ x y = symmetrizeDist δ y x := max_comm (δ x y) (δ y x)

@[simp, grind =]
lemma symmetrizeDist_dualPremetric (δ : X → X → ℝ) :
    symmetrizeDist (QuasiUniformity.dualPremetric δ) = symmetrizeDist δ := by
  ext x y
  exact max_comm (δ y x) (δ x y)

lemma le_symmetrizeDist_left (δ : X → X → ℝ) (x y : X) : δ x y ≤ symmetrizeDist δ x y :=
  le_max_left (δ x y) (δ y x)

lemma le_symmetrizeDist_right (δ : X → X → ℝ) (x y : X) : δ y x ≤ symmetrizeDist δ x y :=
  le_max_right (δ x y) (δ y x)

/-- Symmetrization preserves the quasi-pseudometric axioms. -/
theorem isQuasiPseudometric_symmetrizeDist {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsQuasiPseudometric δ) :
    QuasiUniformity.IsQuasiPseudometric (symmetrizeDist δ) := by
  refine ⟨⟨fun x y ↦ le_trans (hδ.isPremetric.nonneg x y) (le_symmetrizeDist_left δ x y),
    fun x ↦ by simp [hδ.isPremetric.self x]⟩, fun x y z ↦ ?_⟩
  simp only [symmetrizeDist_apply]
  refine max_le
    (le_trans (hδ.triangle x y z) (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  have htri : δ z x ≤ δ z y + δ y x := hδ.triangle z y x
  linarith [le_max_right (δ x y) (δ y x), le_max_right (δ y z) (δ z y)]

/-- Symmetrization of a weak metric is a weak metric. -/
theorem IsWeakMetric.symmetrizeDist {δ : X → X → ℝ} (hδ : IsWeakMetric δ) :
    IsWeakMetric (symmetrizeDist δ) := by
  refine ⟨isQuasiPseudometric_symmetrizeDist hδ.isQuasiPseudometric, fun x y hxy ↦ ?_⟩
  exact hδ.eq_of_eq_zero (le_antisymm ((le_symmetrizeDist_left δ x y).trans_eq hxy) (hδ.nonneg x y))

/-- The symmetrization `symmetrizeDist δ` of any function $\delta$ is never an asymmetric weak
metric. -/
theorem not_isAsymmetricWeakMetric_symmetrizeDist (δ : X → X → ℝ) :
    ¬ IsAsymmetricWeakMetric (symmetrizeDist δ) :=
  fun h ↦ let ⟨x, y, hne⟩ := h.exists_ne; hne (symmetrizeDist_comm δ x y)

@[simp, grind =]
lemma symmetrizeDist_dist [PseudoMetricSpace X] : symmetrizeDist (dist : X → X → ℝ) = dist := by
  ext x y; simp [symmetrizeDist_apply, dist_comm]

/-- Canonical `MetricSpace` structure on $X$ induced by the symmetrization `symmetrizeDist δ` of a
weak metric $\delta$. -/
@[instance_reducible]
def symmetrizeMetricSpace {δ : X → X → ℝ} (hδ : IsWeakMetric δ) : MetricSpace X where
  dist := symmetrizeDist δ
  dist_self x := by simp [hδ.self x]
  dist_comm x y := symmetrizeDist_comm δ x y
  dist_triangle x y z :=
    (isQuasiPseudometric_symmetrizeDist hδ.isQuasiPseudometric).triangle x y z
  eq_of_dist_eq_zero {x y} hxy := hδ.symmetrizeDist.eq_of_eq_zero hxy

/-- The distance function of `Metric.symmetrizeMetricSpace hδ` is `Metric.symmetrizeDist δ`. -/
@[simp]
theorem dist_symmetrizeMetricSpace {δ : X → X → ℝ} (hδ : IsWeakMetric δ) (x y : X) :
    @dist X (symmetrizeMetricSpace hδ).toDist x y = symmetrizeDist δ x y := rfl

end WeakMetrics

/-! ### Induced Quasi-Uniformity, Forward-Ball Topology, and Completeness -/

section WeakMetricTopology

variable {X : Type*}

/-- The base of strict $\varepsilon$-entourages $\{[\delta]_{<r} \mid r > 0\}$ associated to
$\delta : X \to X \to \mathbb{R}$. -/
def weakMetricEntourageBase (δ : X → X → ℝ) : Set (Set (X × X)) :=
  Set.range fun r : {r : ℝ // 0 < r} ↦ QuasiUniformity.premetricLtEntourage δ r.val

lemma weakMetricEntourageBase_def (δ : X → X → ℝ) :
    weakMetricEntourageBase δ =
      Set.range fun r : {r : ℝ // 0 < r} ↦ QuasiUniformity.premetricLtEntourage δ r.val := rfl

@[simp, grind =]
lemma mem_weakMetricEntourageBase {δ : X → X → ℝ} {U : Set (X × X)} :
    U ∈ weakMetricEntourageBase δ ↔
      ∃ r : ℝ, 0 < r ∧ QuasiUniformity.premetricLtEntourage δ r = U := by
  simp [weakMetricEntourageBase]

/-- The entourage filter family generated by `weakMetricEntourageBase δ`. -/
def weakMetricUniformity (δ : X → X → ℝ) : Set (Set (X × X)) :=
  QuasiUniformity.preUniformityOfBase (weakMetricEntourageBase δ)

lemma weakMetricUniformity_def (δ : X → X → ℝ) :
    weakMetricUniformity δ =
      QuasiUniformity.preUniformityOfBase (weakMetricEntourageBase δ) := rfl

@[grind =]
lemma mem_weakMetricUniformity_iff {δ : X → X → ℝ} {U : Set (X × X)} :
    U ∈ weakMetricUniformity δ ↔
      ∃ r > 0, QuasiUniformity.premetricLtEntourage δ r ⊆ U := by
  rw [weakMetricUniformity_def, QuasiUniformity.mem_preUniformityOfBase_iff]
  refine ⟨fun ⟨B, hB, hBU⟩ ↦ ?_,
    fun ⟨r, hr, hrU⟩ ↦ ⟨_, mem_weakMetricEntourageBase.mpr ⟨r, hr, rfl⟩, hrU⟩⟩
  obtain ⟨r, hr, rfl⟩ := mem_weakMetricEntourageBase.mp hB
  exact ⟨r, hr, hBU⟩

/-- For every premetric $\delta$, $\{[\delta]_{<r} \mid r > 0\}$ is a pre-uniformity base. -/
theorem isPreUniformityBase_weakMetricEntourageBase {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsPremetric δ) :
    QuasiUniformity.IsPreUniformityBase (weakMetricEntourageBase δ) := by
  refine QuasiUniformity.isPreUniformityBase_iff.mpr
    ⟨⟨_, mem_weakMetricEntourageBase.mpr ⟨1, zero_lt_one, rfl⟩⟩, ?_, ?_⟩
  · intro B hB
    obtain ⟨r, hr, rfl⟩ := mem_weakMetricEntourageBase.mp hB
    exact QuasiUniformity.isEntourage_premetricLtEntourage hδ hr
  · intro B₁ h₁ B₂ h₂
    obtain ⟨r₁, hr₁, rfl⟩ := mem_weakMetricEntourageBase.mp h₁
    obtain ⟨r₂, hr₂, rfl⟩ := mem_weakMetricEntourageBase.mp h₂
    exact ⟨_, mem_weakMetricEntourageBase.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, rfl⟩,
      Set.subset_inter (QuasiUniformity.premetricLtEntourage_mono (min_le_left r₁ r₂))
        (QuasiUniformity.premetricLtEntourage_mono (min_le_right r₁ r₂))⟩

/-- For every premetric $\delta$, `weakMetricUniformity δ` is a pre-uniformity. -/
theorem isPreUniformity_weakMetricUniformity {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsPremetric δ) : IsPreUniformity (weakMetricUniformity δ) :=
  QuasiUniformity.isPreUniformity_preUniformityOfBase
    (isPreUniformityBase_weakMetricEntourageBase hδ)

/-- For every quasi-pseudometric $\delta$, `weakMetricUniformity δ` is a quasi-uniformity. -/
theorem isQuasiUniformity_weakMetricUniformity {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsQuasiPseudometric δ) : IsQuasiUniformity (weakMetricUniformity δ) := by
  refine QuasiUniformity.isQuasiUniformity_preUniformityOfBase
    (isPreUniformityBase_weakMetricEntourageBase hδ.isPremetric) fun B hB ↦ ?_
  obtain ⟨r, hr, rfl⟩ := mem_weakMetricEntourageBase.mp hB
  refine ⟨_, mem_weakMetricEntourageBase.mpr ⟨r / 2, half_pos hr, rfl⟩, ?_⟩
  simpa only [add_halves] using
    QuasiUniformity.entourageComp_premetricLtEntourage_subset hδ (r / 2) (r / 2)

/-- Every premetric $\delta$ is uniform with respect to its induced `weakMetricUniformity δ`. -/
theorem isQuasiUniformPremetric_weakMetricUniformity {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsPremetric δ) :
    QuasiUniformity.IsQuasiUniformPremetric (weakMetricUniformity δ) δ :=
  QuasiUniformity.isQuasiUniformPremetric_iff.mpr
    ⟨hδ, fun r hr ↦ mem_weakMetricUniformity_iff.mpr ⟨r, hr, Set.Subset.rfl⟩⟩

/-- Forward open-ball topology on $X$ induced by $\delta : X \to X \to \mathbb{R}$, where a set
$s \subseteq X$ is open iff every $x \in s$ has some $r > 0$ with $B^+_\delta(x, r) \subseteq s$. -/
@[instance_reducible]
def weakMetricTopology (δ : X → X → ℝ) : TopologicalSpace X where
  IsOpen s := ∀ x ∈ s, ∃ r > 0, QuasiUniformity.forwardOpenBall δ x r ⊆ s
  isOpen_univ _ _ := ⟨1, zero_lt_one, Set.subset_univ _⟩
  isOpen_inter s t hs ht x hx := by
    obtain ⟨r₁, hr₁, hsub₁⟩ := hs x hx.1
    obtain ⟨r₂, hr₂, hsub₂⟩ := ht x hx.2
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
    · exact lt_of_lt_of_le (QuasiUniformity.mem_forwardOpenBall.mp hy) (min_le_left r₁ r₂)
    · exact lt_of_lt_of_le (QuasiUniformity.mem_forwardOpenBall.mp hy) (min_le_right r₁ r₂)
  isOpen_sUnion S hS x hx := by
    obtain ⟨t, htS, hxt⟩ := hx
    obtain ⟨r, hr, hsub⟩ := hS t htS x hxt
    exact ⟨r, hr, hsub.trans (Set.subset_sUnion_of_mem htS)⟩

/-- Open-set characterization for `Metric.weakMetricTopology`. -/
theorem isOpen_weakMetricTopology_iff {δ : X → X → ℝ} {s : Set X} :
    @IsOpen X (weakMetricTopology δ) s ↔
      ∀ x ∈ s, ∃ r > 0, QuasiUniformity.forwardOpenBall δ x r ⊆ s := Iff.rfl

/-- For any premetric $\delta$, `weakMetricTopology δ` coincides with the topology induced by
`weakMetricUniformity δ` via `QuasiUniformity.inducedTopology`. -/
theorem weakMetricTopology_eq_inducedTopology {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsPremetric δ) :
    weakMetricTopology δ =
      QuasiUniformity.inducedTopology (isPreUniformity_weakMetricUniformity hδ) := by
  ext s
  rw [isOpen_weakMetricTopology_iff, QuasiUniformity.isOpen_inducedTopology_iff]
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨r, hr, hsub⟩ ↦ ?_, fun ⟨U, hU, hsub⟩ ↦ ?_⟩
  · refine ⟨QuasiUniformity.premetricLtEntourage δ r,
      mem_weakMetricUniformity_iff.mpr ⟨r, hr, Set.Subset.rfl⟩, ?_⟩
    simpa only [QuasiUniformity.entouragePointBall_premetricLtEntourage] using hsub
  · obtain ⟨r, hr, hrU⟩ := mem_weakMetricUniformity_iff.mp hU
    refine ⟨r, hr, ?_⟩
    rw [← QuasiUniformity.entouragePointBall_premetricLtEntourage]
    exact (entouragePointBall_mono hrU x).trans hsub

/-- For any quasi-pseudometric $\delta$, $\delta$ has open forward balls in
`weakMetricTopology δ`. -/
theorem hasOpenBalls_weakMetricTopology {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsQuasiPseudometric δ) :
    @QuasiUniformity.HasOpenBalls X (weakMetricTopology δ) δ := by
  rw [weakMetricTopology_eq_inducedTopology hδ.isPremetric]
  exact (isQuasiUniformPremetric_weakMetricUniformity hδ.isPremetric).hasOpenBalls_inducedTopology
    (isQuasiUniformity_weakMetricUniformity hδ) hδ

/-- For any quasi-pseudometric $\delta$, every forward open ball $B^+_\delta(x, r)$ ($r \in
\mathbb{R}$) is open in `weakMetricTopology δ`. -/
theorem isOpen_forwardOpenBall_weakMetricTopology {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsQuasiPseudometric δ) (x : X) (r : ℝ) :
    @IsOpen X (weakMetricTopology δ) (QuasiUniformity.forwardOpenBall δ x r) := by
  rcases le_or_gt r 0 with hr | hr
  · have hempty : QuasiUniformity.forwardOpenBall δ x r = ∅ := by
      ext y
      simp only [QuasiUniformity.mem_forwardOpenBall, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hr.trans (hδ.isPremetric.nonneg x y)
    rw [hempty]
    exact @isOpen_empty X (weakMetricTopology δ)
  · exact (@QuasiUniformity.hasOpenBalls_iff X (weakMetricTopology δ) δ).mp
      (hasOpenBalls_weakMetricTopology hδ) x r hr

/-- Neighborhood characterization in `weakMetricTopology δ` for a quasi-pseudometric $\delta$. -/
theorem mem_nhds_weakMetricTopology_iff {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsQuasiPseudometric δ) {x : X} {N : Set X} :
    N ∈ @nhds X (weakMetricTopology δ) x ↔
      ∃ r > 0, QuasiUniformity.forwardOpenBall δ x r ⊆ N := by
  rw [weakMetricTopology_eq_inducedTopology hδ.isPremetric,
    (isQuasiUniformity_weakMetricUniformity hδ).mem_nhds_inducedTopology_iff]
  constructor
  · rintro ⟨U, hU, hsub⟩
    obtain ⟨r, hr, hrU⟩ := mem_weakMetricUniformity_iff.mp hU
    refine ⟨r, hr, ?_⟩
    rw [← QuasiUniformity.entouragePointBall_premetricLtEntourage]
    exact (entouragePointBall_mono hrU x).trans hsub
  · rintro ⟨r, hr, hsub⟩
    refine ⟨QuasiUniformity.premetricLtEntourage δ r,
      mem_weakMetricUniformity_iff.mpr ⟨r, hr, Set.Subset.rfl⟩, ?_⟩
    simpa only [QuasiUniformity.entouragePointBall_premetricLtEntourage] using hsub

/-- $\varepsilon$-neighborhood characterization of filter convergence in `weakMetricTopology δ`. -/
theorem tendsto_nhds_weakMetricTopology_iff_forall_lt {α : Type*} {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsQuasiPseudometric δ) {l : Filter α} {f : α → X} {x : X} :
    Filter.Tendsto f l (@nhds X (weakMetricTopology δ) x) ↔
      ∀ ε > 0, ∀ᶠ a in l, δ x (f a) < ε := by
  rw [Filter.tendsto_def]
  exact ⟨fun h ε hε ↦ h _ ((mem_nhds_weakMetricTopology_iff hδ).mpr ⟨ε, hε, Set.Subset.rfl⟩),
    fun h N hN ↦ let ⟨r, hr, hrN⟩ := (mem_nhds_weakMetricTopology_iff hδ).mp hN
      (h r hr).mono fun _ ha ↦ hrN ha⟩

/-- Convergence in `weakMetricTopology δ` is equivalent to $\delta(x, f(a)) \to 0$. -/
theorem tendsto_nhds_weakMetricTopology_iff {α : Type*} {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsQuasiPseudometric δ) {l : Filter α} {f : α → X} {x : X} :
    Filter.Tendsto f l (@nhds X (weakMetricTopology δ) x) ↔
      Filter.Tendsto (fun a ↦ δ x (f a)) l (nhds 0) := by
  rw [tendsto_nhds_weakMetricTopology_iff_forall_lt hδ, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun a ↦ ?_)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ.isPremetric.nonneg x (f a))]

/-- Symmetrized convergence $\delta^s(x, f(a)) \to 0$ holds iff both forward and backward distances
tend to $0$. -/
theorem tendsto_symmetrizeDist_zero_iff {α : Type*} {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsPremetric δ) {l : Filter α} {f : α → X} {x : X} :
    Filter.Tendsto (fun a ↦ symmetrizeDist δ x (f a)) l (nhds 0) ↔
      Filter.Tendsto (fun a ↦ δ x (f a)) l (nhds 0) ∧
        Filter.Tendsto (fun a ↦ δ (f a) x) l (nhds 0) := by
  simp only [Metric.tendsto_nhds, Real.dist_eq, sub_zero, symmetrizeDist_apply]
  have hsymm : ∀ a, |max (δ x (f a)) (δ (f a) x)| = max (δ x (f a)) (δ (f a) x) := fun a ↦
    abs_of_nonneg (le_trans (hδ.nonneg x (f a)) (le_max_left _ _))
  have hfwd : ∀ a, |δ x (f a)| = δ x (f a) := fun a ↦ abs_of_nonneg (hδ.nonneg x (f a))
  have hbwd : ∀ a, |δ (f a) x| = δ (f a) x := fun a ↦ abs_of_nonneg (hδ.nonneg (f a) x)
  simp only [hsymm, hfwd, hbwd, max_lt_iff, eventually_and]
  exact ⟨fun h ↦ ⟨fun ε hε ↦ (h ε hε).1, fun ε hε ↦ (h ε hε).2⟩,
    fun ⟨h₁, h₂⟩ ε hε ↦ ⟨h₁ ε hε, h₂ ε hε⟩⟩

/-- On any pseudometric space $X$, `weakMetricTopology dist` agrees with the metric topology. -/
theorem weakMetricTopology_dist [m : PseudoMetricSpace X] :
    weakMetricTopology (dist : X → X → ℝ) = m.toUniformSpace.toTopologicalSpace := by
  ext s
  rw [isOpen_weakMetricTopology_iff, Metric.isOpen_iff]
  simp only [QuasiUniformity.forwardOpenBall_dist]

/-- Two functions $\delta_1, \delta_2 : X \to X \to \mathbb{R}$ have *equivalent small forward
balls* if every positive $\delta_1$-ball around $x$ contains a positive $\delta_2$-ball around $x$,
and conversely. -/
def HaveEquivalentSmallBalls (δ₁ δ₂ : X → X → ℝ) : Prop :=
  (∀ x : X, ∀ r > 0, ∃ s > 0,
    QuasiUniformity.forwardOpenBall δ₂ x s ⊆ QuasiUniformity.forwardOpenBall δ₁ x r) ∧
  (∀ x : X, ∀ r > 0, ∃ s > 0,
    QuasiUniformity.forwardOpenBall δ₁ x s ⊆ QuasiUniformity.forwardOpenBall δ₂ x r)

lemma haveEquivalentSmallBalls_def (δ₁ δ₂ : X → X → ℝ) :
    HaveEquivalentSmallBalls δ₁ δ₂ =
      ((∀ x : X, ∀ r > 0, ∃ s > 0,
        QuasiUniformity.forwardOpenBall δ₂ x s ⊆ QuasiUniformity.forwardOpenBall δ₁ x r) ∧
      (∀ x : X, ∀ r > 0, ∃ s > 0,
        QuasiUniformity.forwardOpenBall δ₁ x s ⊆ QuasiUniformity.forwardOpenBall δ₂ x r)) := rfl

@[simp, grind =]
lemma haveEquivalentSmallBalls_iff {δ₁ δ₂ : X → X → ℝ} :
    HaveEquivalentSmallBalls δ₁ δ₂ ↔
      (∀ x : X, ∀ r > 0, ∃ s > 0,
        QuasiUniformity.forwardOpenBall δ₂ x s ⊆ QuasiUniformity.forwardOpenBall δ₁ x r) ∧
      (∀ x : X, ∀ r > 0, ∃ s > 0,
        QuasiUniformity.forwardOpenBall δ₁ x s ⊆ QuasiUniformity.forwardOpenBall δ₂ x r) := Iff.rfl

lemma HaveEquivalentSmallBalls.refl (δ : X → X → ℝ) : HaveEquivalentSmallBalls δ δ :=
  ⟨fun _ r hr ↦ ⟨r, hr, Set.Subset.rfl⟩, fun _ r hr ↦ ⟨r, hr, Set.Subset.rfl⟩⟩

lemma HaveEquivalentSmallBalls.symm {δ₁ δ₂ : X → X → ℝ}
    (h : HaveEquivalentSmallBalls δ₁ δ₂) : HaveEquivalentSmallBalls δ₂ δ₁ := ⟨h.2, h.1⟩

lemma HaveEquivalentSmallBalls.trans {δ₁ δ₂ δ₃ : X → X → ℝ}
    (h₁₂ : HaveEquivalentSmallBalls δ₁ δ₂) (h₂₃ : HaveEquivalentSmallBalls δ₂ δ₃) :
    HaveEquivalentSmallBalls δ₁ δ₃ :=
  ⟨fun x r hr ↦ let ⟨s, hs, hs₁⟩ := h₁₂.1 x r hr; let ⟨t, ht, ht₂⟩ := h₂₃.1 x s hs
    ⟨t, ht, ht₂.trans hs₁⟩,
   fun x r hr ↦ let ⟨s, hs, hs₂⟩ := h₂₃.2 x r hr; let ⟨t, ht, ht₁⟩ := h₁₂.2 x s hs
    ⟨t, ht, ht₁.trans hs₂⟩⟩

/-- Functions with equivalent small forward balls induce identical `weakMetricTopology`
instances. -/
theorem weakMetricTopology_eq_of_haveEquivalentSmallBalls {δ₁ δ₂ : X → X → ℝ}
    (h : HaveEquivalentSmallBalls δ₁ δ₂) : weakMetricTopology δ₁ = weakMetricTopology δ₂ := by
  ext U
  simp only [isOpen_weakMetricTopology_iff]
  exact ⟨fun hU x hx ↦ let ⟨r, hr, hrU⟩ := hU x hx; let ⟨s, hs, hsr⟩ := h.1 x r hr
    ⟨s, hs, hsr.trans hrU⟩,
    fun hU x hx ↦ let ⟨r, hr, hrU⟩ := hU x hx; let ⟨s, hs, hsr⟩ := h.2 x r hr
    ⟨s, hs, hsr.trans hrU⟩⟩

/-- Two quasi-pseudometrics induce the same `weakMetricTopology` iff they have equivalent small
forward balls. -/
theorem weakMetricTopology_eq_iff_haveEquivalentSmallBalls {δ₁ δ₂ : X → X → ℝ}
    (h₁ : QuasiUniformity.IsQuasiPseudometric δ₁)
    (h₂ : QuasiUniformity.IsQuasiPseudometric δ₂) :
    weakMetricTopology δ₁ = weakMetricTopology δ₂ ↔ HaveEquivalentSmallBalls δ₁ δ₂ := by
  refine ⟨fun heq ↦ ⟨fun x r hr ↦ ?_, fun x r hr ↦ ?_⟩,
    weakMetricTopology_eq_of_haveEquivalentSmallBalls⟩
  · have hopen : @IsOpen X (weakMetricTopology δ₂) (QuasiUniformity.forwardOpenBall δ₁ x r) :=
      heq ▸ isOpen_forwardOpenBall_weakMetricTopology h₁ x r
    exact (isOpen_weakMetricTopology_iff.mp hopen) x (by simpa [h₁.isPremetric.self x] using hr)
  · have hopen : @IsOpen X (weakMetricTopology δ₁) (QuasiUniformity.forwardOpenBall δ₂ x r) :=
      heq.symm ▸ isOpen_forwardOpenBall_weakMetricTopology h₂ x r
    exact (isOpen_weakMetricTopology_iff.mp hopen) x (by simpa [h₂.isPremetric.self x] using hr)

/-- Two-sided multiplicative comparison implies `Metric.HaveEquivalentSmallBalls`. -/
theorem haveEquivalentSmallBalls_of_mul_bounds {δ₁ δ₂ : X → X → ℝ} {C₁ C₂ : ℝ}
    (h₁₂ : ∀ x y : X, δ₁ x y ≤ C₁ * δ₂ x y) (h₂₁ : ∀ x y : X, δ₂ x y ≤ C₂ * δ₁ x y)
    (hpos₁ : ∀ x y : X, 0 ≤ δ₁ x y) (hpos₂ : ∀ x y : X, 0 ≤ δ₂ x y) :
    HaveEquivalentSmallBalls δ₁ δ₂ := by
  have hstep : ∀ {a b : X → X → ℝ} {C : ℝ}, (∀ x y, a x y ≤ C * b x y) → (∀ x y, 0 ≤ b x y) →
      ∀ x r, 0 < r → ∃ s > 0,
        QuasiUniformity.forwardOpenBall b x s ⊆ QuasiUniformity.forwardOpenBall a x r := by
    intro a b C hab hb x r hr
    have hmax : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    refine ⟨r / max C 1, div_pos hr hmax, fun y hy ↦ ?_⟩
    have hmul : max C 1 * b x y < r :=
      (lt_div_iff₀' hmax).mp (QuasiUniformity.mem_forwardOpenBall.mp hy)
    have hle : C * b x y ≤ max C 1 * b x y := mul_le_mul_of_nonneg_right (le_max_left C 1) (hb x y)
    exact (hab x y).trans_lt (hle.trans_lt hmul)
  exact ⟨hstep h₁₂ hpos₂, hstep h₂₁ hpos₁⟩

/-- The topology of `symmetrizeDist δ` is at least as fine as `weakMetricTopology δ`. -/
theorem weakMetricTopology_symmetrizeDist_le (δ : X → X → ℝ) :
    weakMetricTopology (symmetrizeDist δ) ≤ weakMetricTopology δ := fun _ hU x hx ↦
  let ⟨r, hr, hrU⟩ := (isOpen_weakMetricTopology_iff.mp hU) x hx
  ⟨r, hr, fun y hy ↦ hrU ((le_symmetrizeDist_left δ x y).trans_lt hy)⟩

/-- If $\delta$ and its dual $\delta^*$ have equivalent small forward balls, then `symmetrizeDist δ`
induces the same topology as $\delta$. -/
theorem weakMetricTopology_symmetrizeDist_eq {δ : X → X → ℝ}
    (h : HaveEquivalentSmallBalls δ (QuasiUniformity.dualPremetric δ)) :
    weakMetricTopology (symmetrizeDist δ) = weakMetricTopology δ := by
  apply weakMetricTopology_eq_of_haveEquivalentSmallBalls
  refine ⟨fun x r hr ↦ ?_, fun x r hr ↦ ⟨r, hr, fun y hy ↦ ?_⟩⟩
  · obtain ⟨s, hs, hsub⟩ := h.2 x r hr
    refine ⟨min r s, lt_min hr hs, fun y hy ↦ ?_⟩
    have hy' : δ x y < min r s := QuasiUniformity.mem_forwardOpenBall.mp hy
    have h1 : δ x y < r := lt_of_lt_of_le hy' (min_le_left r s)
    have h2 : δ y x < r := hsub (lt_of_lt_of_le hy' (min_le_right r s))
    exact QuasiUniformity.mem_forwardOpenBall.mpr (max_lt h1 h2)
  · exact (le_symmetrizeDist_left δ x y).trans_lt (QuasiUniformity.mem_forwardOpenBall.mp hy)

/-- A sequence $u : \mathbb{N} \to X$ is *forward weak-Cauchy* for $\delta$ if for every
$\varepsilon > 0$ there exists $N$ such that $\delta(u_m, u_n) < \varepsilon$ for all
$N \le m \le n$. -/
def IsWeakCauchy (δ : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → δ (u m) (u n) < ε

lemma isWeakCauchy_def (δ : X → X → ℝ) (u : ℕ → X) :
    IsWeakCauchy δ u =
      (∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → δ (u m) (u n) < ε) := rfl

@[simp, grind =]
lemma isWeakCauchy_iff {δ : X → X → ℝ} {u : ℕ → X} :
    IsWeakCauchy δ u ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → δ (u m) (u n) < ε := Iff.rfl

/-- Every strictly monotone subsequence of a weak-Cauchy sequence is weak-Cauchy. -/
theorem IsWeakCauchy.subseq {δ : X → X → ℝ} {u : ℕ → X} (hu : IsWeakCauchy δ u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsWeakCauchy δ (u ∘ φ) := fun ε hε ↦
  let ⟨N, hN⟩ := hu ε hε
  ⟨N, fun m _ hm hmn ↦ hN (hm.trans (hφ.id_le m)) (hφ.monotone hmn)⟩

/-- A sequence is weak-Cauchy for `symmetrizeDist δ` iff it is weak-Cauchy for both $\delta$ and
its dual $\delta^*$. -/
theorem isWeakCauchy_symmetrizeDist_iff {δ : X → X → ℝ} {u : ℕ → X} :
    IsWeakCauchy (symmetrizeDist δ) u ↔
      IsWeakCauchy δ u ∧ IsWeakCauchy (QuasiUniformity.dualPremetric δ) u := by
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩, fun ⟨h₁, h₂⟩ ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun _ _ hm hmn ↦ (le_symmetrizeDist_left δ _ _).trans_lt (hN hm hmn)⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun _ _ hm hmn ↦ (le_symmetrizeDist_right δ _ _).trans_lt (hN hm hmn)⟩
  · obtain ⟨N₁, hN₁⟩ := h₁ ε hε
    obtain ⟨N₂, hN₂⟩ := h₂ ε hε
    exact ⟨max N₁ N₂, fun _ _ hm hmn ↦ max_lt
      (hN₁ ((le_max_left N₁ N₂).trans hm) hmn) (hN₂ ((le_max_right N₁ N₂).trans hm) hmn)⟩

/-- On a pseudometric space, `IsWeakCauchy dist u` is equivalent to `CauchySeq u`. -/
theorem isWeakCauchy_dist_iff_cauchySeq [PseudoMetricSpace X] {u : ℕ → X} :
    IsWeakCauchy (dist : X → X → ℝ) u ↔ CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hN hm hmn
    · rw [dist_comm]; exact hN hn hnm
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m _ hm hmn ↦ hN m hm _ (hm.trans hmn)⟩

/-- Multiplicative upper comparison transfers `IsWeakCauchy` from $\delta_1$ to $\delta_2$. -/
theorem IsWeakCauchy.of_le_mul {δ₁ δ₂ : X → X → ℝ} {C : ℝ} {u : ℕ → X}
    (hnonneg : ∀ x y : X, 0 ≤ δ₁ x y) (hle : ∀ x y : X, δ₂ x y ≤ C * δ₁ x y)
    (hu : IsWeakCauchy δ₁ u) : IsWeakCauchy δ₂ u := fun ε hε ↦ by
  have hmax : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨N, hN⟩ := hu (ε / max C 1) (div_pos hε hmax)
  refine ⟨N, fun m n hm hmn ↦ ?_⟩
  have hmul : max C 1 * δ₁ (u m) (u n) < ε := (lt_div_iff₀' hmax).mp (hN hm hmn)
  have hcmul : C * δ₁ (u m) (u n) ≤ max C 1 * δ₁ (u m) (u n) :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) (hnonneg (u m) (u n))
  exact (hle (u m) (u n)).trans_lt (hcmul.trans_lt hmul)

/-- A space $(X, \delta)$ is *weakly complete* if every forward weak-Cauchy sequence
$u : \mathbb{N} \to X$ admits a limit $x \in X$ satisfying $\delta(x, u_n) \to 0$. -/
def IsWeakComplete (δ : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsWeakCauchy δ u →
    ∃ x : X, Filter.Tendsto (fun n ↦ δ x (u n)) Filter.atTop (nhds 0)

lemma isWeakComplete_def (δ : X → X → ℝ) :
    IsWeakComplete δ =
      (∀ u : ℕ → X, IsWeakCauchy δ u →
        ∃ x : X, Filter.Tendsto (fun n ↦ δ x (u n)) Filter.atTop (nhds 0)) := rfl

@[simp, grind =]
lemma isWeakComplete_iff {δ : X → X → ℝ} :
    IsWeakComplete δ ↔
      ∀ u : ℕ → X, IsWeakCauchy δ u →
        ∃ x : X, Filter.Tendsto (fun n ↦ δ x (u n)) Filter.atTop (nhds 0) := Iff.rfl

/-- For any quasi-pseudometric $\delta$, weak completeness is equivalent to convergence of every
weak-Cauchy sequence in `weakMetricTopology δ`. -/
theorem isWeakComplete_iff_tendsto_weakMetricTopology {δ : X → X → ℝ}
    (hδ : QuasiUniformity.IsQuasiPseudometric δ) :
    IsWeakComplete δ ↔
      ∀ u : ℕ → X, IsWeakCauchy δ u →
        ∃ x : X, Filter.Tendsto u Filter.atTop (@nhds X (weakMetricTopology δ) x) :=
  forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ (tendsto_nhds_weakMetricTopology_iff hδ).symm

/-- On a pseudometric space $X$, `IsWeakComplete dist` is equivalent to `CompleteSpace X`. -/
theorem isWeakComplete_dist_iff_completeSpace [PseudoMetricSpace X] :
    IsWeakComplete (dist : X → X → ℝ) ↔ CompleteSpace X := by
  refine ⟨fun h ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h u (isWeakCauchy_dist_iff_cauchySeq.mpr hu)
    exact ⟨x, tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm] using hx)⟩
  · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (isWeakCauchy_dist_iff_cauchySeq.mp hu)
    exact ⟨x, by simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hx⟩

/-- Weak completeness transfers from $\delta_2$ to $\delta_1$ when $\delta_1$ and $\delta_2$ are
quasi-pseudometrics with equivalent small balls and $\delta_1$-Cauchy sequences are
$\delta_2$-Cauchy. -/
theorem IsWeakComplete.of_haveEquivalentSmallBalls {δ₁ δ₂ : X → X → ℝ}
    (h₁ : QuasiUniformity.IsQuasiPseudometric δ₁)
    (h₂ : QuasiUniformity.IsQuasiPseudometric δ₂)
    (heq : HaveEquivalentSmallBalls δ₁ δ₂)
    (hcauchy : ∀ u : ℕ → X, IsWeakCauchy δ₁ u → IsWeakCauchy δ₂ u)
    (hcomp : IsWeakComplete δ₂) : IsWeakComplete δ₁ := by
  rw [isWeakComplete_iff_tendsto_weakMetricTopology h₁]
  intro u hu
  obtain ⟨x, hx⟩ := (isWeakComplete_iff_tendsto_weakMetricTopology h₂).mp hcomp u (hcauchy u hu)
  rw [← weakMetricTopology_eq_of_haveEquivalentSmallBalls heq] at hx
  exact ⟨x, hx⟩

/-- Two-sided multiplicative comparison transfers `IsWeakComplete` between quasi-pseudometrics. -/
theorem IsWeakComplete.of_le_mul {δ₁ δ₂ : X → X → ℝ} {C₁ C₂ : ℝ}
    (h₁ : QuasiUniformity.IsQuasiPseudometric δ₁)
    (h₂ : QuasiUniformity.IsQuasiPseudometric δ₂)
    (h₁₂ : ∀ x y : X, δ₁ x y ≤ C₁ * δ₂ x y) (h₂₁ : ∀ x y : X, δ₂ x y ≤ C₂ * δ₁ x y)
    (hcomp : IsWeakComplete δ₂) : IsWeakComplete δ₁ :=
  IsWeakComplete.of_haveEquivalentSmallBalls h₁ h₂
    (haveEquivalentSmallBalls_of_mul_bounds h₁₂ h₂₁ h₁.isPremetric.nonneg h₂.isPremetric.nonneg)
    (fun _ hu ↦ hu.of_le_mul h₁.isPremetric.nonneg h₂₁) hcomp

/-- Equivalence of `IsWeakComplete` under two-sided multiplicative comparison bounds. -/
theorem isWeakComplete_iff_of_le_mul {δ₁ δ₂ : X → X → ℝ} {C₁ C₂ : ℝ}
    (h₁ : QuasiUniformity.IsQuasiPseudometric δ₁)
    (h₂ : QuasiUniformity.IsQuasiPseudometric δ₂)
    (h₁₂ : ∀ x y : X, δ₁ x y ≤ C₁ * δ₂ x y) (h₂₁ : ∀ x y : X, δ₂ x y ≤ C₂ * δ₁ x y) :
    IsWeakComplete δ₁ ↔ IsWeakComplete δ₂ :=
  ⟨fun h ↦ h.of_le_mul h₂ h₁ h₂₁ h₁₂, fun h ↦ h.of_le_mul h₁ h₂ h₁₂ h₂₁⟩

/-- Under a uniform quasi-symmetry bound $\delta(y, x) \le C\,\delta(x, y)$, weak completeness of
a weak metric $\delta$ is equivalent to completeness of its symmetrized metric space. -/
theorem isWeakComplete_iff_completeSpace_symmetrizeMetricSpace {δ : X → X → ℝ}
    (hδ : IsWeakMetric δ) {C : ℝ} (hsymm : ∀ x y : X, δ y x ≤ C * δ x y) :
    IsWeakComplete δ ↔ @CompleteSpace X (symmetrizeMetricSpace hδ).toUniformSpace := by
  have hsc : ∀ x y : X, symmetrizeDist δ x y ≤ max C 1 * δ x y := fun x y ↦
    max_le (le_mul_of_one_le_left (hδ.nonneg x y) (le_max_right C 1))
      ((hsymm x y).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (hδ.nonneg x y)))
  have h1 : ∀ x y : X, δ x y ≤ 1 * symmetrizeDist δ x y := fun x y ↦ by
    simpa only [one_mul] using le_symmetrizeDist_left δ x y
  have hiff := isWeakComplete_iff_of_le_mul hδ.isQuasiPseudometric
    (isQuasiPseudometric_symmetrizeDist hδ.isQuasiPseudometric) h1 hsc
  exact hiff.trans
    (@isWeakComplete_dist_iff_completeSpace X (symmetrizeMetricSpace hδ).toPseudoMetricSpace)

end WeakMetricTopology

/-! ### Pairwise Quasi-Isometry and Thick-Set Rough Equivalence -/

section PairwiseQuasiIsometry

variable {X : Type*}

/-- Two binary functions $d_1, d_2 : X \to X \to \mathbb{R}$ are *pairwise
$(\lambda, C)$-quasi-isometric* if $\lambda \ge 1$, $C \ge 0$, and
$\lambda^{-1} d_2(x, y) - C \le d_1(x, y) \le \lambda d_2(x, y) + C$ for all $x, y \in X$. -/
def ArePairwiseQuasiIsometricWith (lam C : ℝ) (d₁ d₂ : X → X → ℝ) : Prop :=
  1 ≤ lam ∧ 0 ≤ C ∧ ∀ x y : X, lam⁻¹ * d₂ x y - C ≤ d₁ x y ∧ d₁ x y ≤ lam * d₂ x y + C

lemma arePairwiseQuasiIsometricWith_def (lam C : ℝ) (d₁ d₂ : X → X → ℝ) :
    ArePairwiseQuasiIsometricWith lam C d₁ d₂ =
      (1 ≤ lam ∧ 0 ≤ C ∧
        ∀ x y : X, lam⁻¹ * d₂ x y - C ≤ d₁ x y ∧ d₁ x y ≤ lam * d₂ x y + C) := rfl

@[simp, grind =]
lemma arePairwiseQuasiIsometricWith_iff {lam C : ℝ} {d₁ d₂ : X → X → ℝ} :
    ArePairwiseQuasiIsometricWith lam C d₁ d₂ ↔
      1 ≤ lam ∧ 0 ≤ C ∧ ∀ x y : X, lam⁻¹ * d₂ x y - C ≤ d₁ x y ∧ d₁ x y ≤ lam * d₂ x y + C :=
  Iff.rfl

lemma ArePairwiseQuasiIsometricWith.one_le {lam C : ℝ} {d₁ d₂ : X → X → ℝ}
    (h : ArePairwiseQuasiIsometricWith lam C d₁ d₂) : 1 ≤ lam := h.1

lemma ArePairwiseQuasiIsometricWith.pos {lam C : ℝ} {d₁ d₂ : X → X → ℝ}
    (h : ArePairwiseQuasiIsometricWith lam C d₁ d₂) : 0 < lam := zero_lt_one.trans_le h.1

lemma ArePairwiseQuasiIsometricWith.nonneg {lam C : ℝ} {d₁ d₂ : X → X → ℝ}
    (h : ArePairwiseQuasiIsometricWith lam C d₁ d₂) : 0 ≤ C := h.2.1

lemma ArePairwiseQuasiIsometricWith.le_left {lam C : ℝ} {d₁ d₂ : X → X → ℝ}
    (h : ArePairwiseQuasiIsometricWith lam C d₁ d₂) (x y : X) :
    lam⁻¹ * d₂ x y - C ≤ d₁ x y := (h.2.2 x y).1

lemma ArePairwiseQuasiIsometricWith.left_le {lam C : ℝ} {d₁ d₂ : X → X → ℝ}
    (h : ArePairwiseQuasiIsometricWith lam C d₁ d₂) (x y : X) :
    d₁ x y ≤ lam * d₂ x y + C := (h.2.2 x y).2

/-- Monotonicity of `ArePairwiseQuasiIsometricWith` in `(lam, C)` when $d_2 \ge 0$. -/
theorem ArePairwiseQuasiIsometricWith.mono {lam lam' C C' : ℝ} {d₁ d₂ : X → X → ℝ}
    (h : ArePairwiseQuasiIsometricWith lam C d₁ d₂) (hlam : lam ≤ lam') (hC : C ≤ C')
    (hd₂ : ∀ x y : X, 0 ≤ d₂ x y) : ArePairwiseQuasiIsometricWith lam' C' d₁ d₂ := by
  refine ⟨h.one_le.trans hlam, h.nonneg.trans hC, fun x y ↦ ?_⟩
  have hlo : lam'⁻¹ * d₂ x y ≤ lam⁻¹ * d₂ x y :=
    mul_le_mul_of_nonneg_right (inv_anti₀ h.pos hlam) (hd₂ x y)
  have hhi : lam * d₂ x y ≤ lam' * d₂ x y := mul_le_mul_of_nonneg_right hlam (hd₂ x y)
  exact ⟨by linarith [h.le_left x y], by linarith [h.left_le x y]⟩

/-- Reflexivity of `ArePairwiseQuasiIsometricWith` with constants $(1, 0)$. -/
theorem ArePairwiseQuasiIsometricWith.refl (d : X → X → ℝ) :
    ArePairwiseQuasiIsometricWith 1 0 d d := ⟨le_rfl, le_rfl, fun _ _ ↦ by simp⟩

/-- Symmetry of `ArePairwiseQuasiIsometricWith` with constants $(\lambda, \lambda C)$. -/
theorem ArePairwiseQuasiIsometricWith.symm {lam C : ℝ} {d₁ d₂ : X → X → ℝ}
    (h : ArePairwiseQuasiIsometricWith lam C d₁ d₂) :
    ArePairwiseQuasiIsometricWith lam (lam * C) d₂ d₁ := by
  have hpos : 0 < lam := h.pos
  have hlam : 1 ≤ lam := h.one_le
  have hC : 0 ≤ C := h.nonneg
  have hinv_le : lam⁻¹ ≤ lam := (inv_le_one_of_one_le₀ hlam).trans hlam
  refine ⟨hlam, mul_nonneg hpos.le hC, fun x y ↦ ⟨?_, ?_⟩⟩
  · have hstep : d₁ x y - C ≤ lam * d₂ x y := by linarith [h.left_le x y]
    have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos.le)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    have hC_le : lam⁻¹ * C ≤ lam * C := mul_le_mul_of_nonneg_right hinv_le hC
    linarith
  · have hstep : lam⁻¹ * d₂ x y ≤ d₁ x y + C := by linarith [h.le_left x y]
    have hmul := mul_le_mul_of_nonneg_left hstep hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_add] at hmul
    exact hmul

/-- Transitivity of `ArePairwiseQuasiIsometricWith`. -/
theorem ArePairwiseQuasiIsometricWith.trans {lam₁ C₁ lam₂ C₂ : ℝ} {d₁ d₂ d₃ : X → X → ℝ}
    (h₁₂ : ArePairwiseQuasiIsometricWith lam₁ C₁ d₁ d₂)
    (h₂₃ : ArePairwiseQuasiIsometricWith lam₂ C₂ d₂ d₃) :
    ArePairwiseQuasiIsometricWith (lam₁ * lam₂) (lam₁ * C₂ + C₁) d₁ d₃ := by
  have hp1 : 0 < lam₁ := h₁₂.pos
  have hC₁ : 0 ≤ C₁ := h₁₂.nonneg
  have hC₂ : 0 ≤ C₂ := h₂₃.nonneg
  have hinv_le : lam₁⁻¹ ≤ lam₁ := (inv_le_one_of_one_le₀ h₁₂.one_le).trans h₁₂.one_le
  refine ⟨one_le_mul_of_one_le_of_one_le h₁₂.one_le h₂₃.one_le,
    add_nonneg (mul_nonneg hp1.le hC₂) hC₁, fun x y ↦ ⟨?_, ?_⟩⟩
  · have hmul := mul_le_mul_of_nonneg_left (h₂₃.le_left x y) (inv_nonneg.mpr hp1.le)
    have hinv_mul : (lam₁ * lam₂)⁻¹ * d₃ x y = lam₁⁻¹ * (lam₂⁻¹ * d₃ x y) := by
      rw [mul_inv_rev, mul_comm lam₂⁻¹ lam₁⁻¹, mul_assoc]
    have hC_le : lam₁⁻¹ * C₂ ≤ lam₁ * C₂ := mul_le_mul_of_nonneg_right hinv_le hC₂
    linarith [h₁₂.le_left x y]
  · have hmul := mul_le_mul_of_nonneg_left (h₂₃.left_le x y) hp1.le
    linarith [h₁₂.left_le x y]

/-- Two binary functions $d_1, d_2 : X \to X \to \mathbb{R}$ are *pairwise quasi-isometric* if
there exist $\lambda, C \in \mathbb{R}$ with `ArePairwiseQuasiIsometricWith lam C d₁ d₂`. -/
def ArePairwiseQuasiIsometric (d₁ d₂ : X → X → ℝ) : Prop :=
  ∃ lam C : ℝ, ArePairwiseQuasiIsometricWith lam C d₁ d₂

lemma arePairwiseQuasiIsometric_def (d₁ d₂ : X → X → ℝ) :
    ArePairwiseQuasiIsometric d₁ d₂ =
      ∃ lam C : ℝ, ArePairwiseQuasiIsometricWith lam C d₁ d₂ := rfl

@[simp, grind =]
lemma arePairwiseQuasiIsometric_iff {d₁ d₂ : X → X → ℝ} :
    ArePairwiseQuasiIsometric d₁ d₂ ↔
      ∃ lam C : ℝ, ArePairwiseQuasiIsometricWith lam C d₁ d₂ := Iff.rfl

/-- Reflexivity of `Metric.ArePairwiseQuasiIsometric`. -/
theorem ArePairwiseQuasiIsometric.refl (d : X → X → ℝ) : ArePairwiseQuasiIsometric d d :=
  ⟨1, 0, ArePairwiseQuasiIsometricWith.refl d⟩

/-- Symmetry of `Metric.ArePairwiseQuasiIsometric`. -/
theorem ArePairwiseQuasiIsometric.symm {d₁ d₂ : X → X → ℝ}
    (h : ArePairwiseQuasiIsometric d₁ d₂) : ArePairwiseQuasiIsometric d₂ d₁ :=
  let ⟨lam, C, hwc⟩ := h; ⟨lam, lam * C, hwc.symm⟩

/-- Transitivity of `Metric.ArePairwiseQuasiIsometric`. -/
theorem ArePairwiseQuasiIsometric.trans {d₁ d₂ d₃ : X → X → ℝ}
    (h₁₂ : ArePairwiseQuasiIsometric d₁ d₂) (h₂₃ : ArePairwiseQuasiIsometric d₂ d₃) :
    ArePairwiseQuasiIsometric d₁ d₃ :=
  let ⟨lam₁, C₁, h₁⟩ := h₁₂; let ⟨lam₂, C₂, h₂⟩ := h₂₃
  ⟨lam₁ * lam₂, lam₁ * C₂ + C₁, h₁.trans h₂⟩

/-- If $d_1(x_0, u_n) \le B$ while $d_2(x_0, u_n) \to \infty$ along a nontrivial filter, then
neither `ArePairwiseQuasiIsometric d₁ d₂` nor `ArePairwiseQuasiIsometric d₂ d₁` holds. -/
theorem not_arePairwiseQuasiIsometric_of_bddAbove_tendsto_atTop {ι : Type*} {l : Filter ι}
    [l.NeBot] {d₁ d₂ : X → X → ℝ} {x₀ : X} {u : ι → X} {B : ℝ}
    (hbdd : ∀ n : ι, d₁ x₀ (u n) ≤ B)
    (htend : Filter.Tendsto (fun n ↦ d₂ x₀ (u n)) l Filter.atTop) :
    ¬ ArePairwiseQuasiIsometric d₁ d₂ ∧ ¬ ArePairwiseQuasiIsometric d₂ d₁ := by
  have hnot : ¬ ArePairwiseQuasiIsometric d₁ d₂ := by
    rintro ⟨lam, C, h⟩
    have hev : ∀ᶠ n in l, lam * (B + C) < d₂ x₀ (u n) :=
      (Filter.tendsto_atTop.mp htend (lam * (B + C) + 1)).mono fun _ hn ↦ by linarith
    obtain ⟨n, hn⟩ := hev.exists
    have hstep : lam⁻¹ * d₂ x₀ (u n) ≤ B + C := by linarith [h.le_left x₀ (u n), hbdd n]
    have hmul := mul_le_mul_of_nonneg_left hstep h.pos.le
    rw [← mul_assoc, mul_inv_cancel₀ h.pos.ne', one_mul] at hmul
    linarith
  exact ⟨hnot, fun h₂₁ ↦ hnot h₂₁.symm⟩

/-- Two binary functions $d_1, d_2 : X \to X \to \mathbb{R}$ are *roughly equivalent on* $s$ if
there exists $D \ge 0$ with $d_1(x, y) - D \le d_2(x, y) \le d_1(x, y) + D$ for all $x, y \in s$. -/
def AreRoughlyEquivalentOn (s : Set X) (d₁ d₂ : X → X → ℝ) : Prop :=
  ∃ D ≥ 0, ∀ x ∈ s, ∀ y ∈ s, d₁ x y - D ≤ d₂ x y ∧ d₂ x y ≤ d₁ x y + D

lemma areRoughlyEquivalentOn_def (s : Set X) (d₁ d₂ : X → X → ℝ) :
    AreRoughlyEquivalentOn s d₁ d₂ =
      (∃ D ≥ 0, ∀ x ∈ s, ∀ y ∈ s, d₁ x y - D ≤ d₂ x y ∧ d₂ x y ≤ d₁ x y + D) := rfl

@[simp, grind =]
lemma areRoughlyEquivalentOn_iff {s : Set X} {d₁ d₂ : X → X → ℝ} :
    AreRoughlyEquivalentOn s d₁ d₂ ↔
      ∃ D ≥ 0, ∀ x ∈ s, ∀ y ∈ s, d₁ x y - D ≤ d₂ x y ∧ d₂ x y ≤ d₁ x y + D := Iff.rfl

/-- Absolute-difference characterization of `Metric.AreRoughlyEquivalentOn`. -/
theorem areRoughlyEquivalentOn_iff_abs {s : Set X} {d₁ d₂ : X → X → ℝ} :
    AreRoughlyEquivalentOn s d₁ d₂ ↔ ∃ D ≥ 0, ∀ x ∈ s, ∀ y ∈ s, |d₂ x y - d₁ x y| ≤ D := by
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [abs_sub_le_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

lemma AreRoughlyEquivalentOn.refl (s : Set X) (d : X → X → ℝ) : AreRoughlyEquivalentOn s d d :=
  ⟨0, le_rfl, fun _ _ _ _ ↦ ⟨by linarith, by linarith⟩⟩

lemma AreRoughlyEquivalentOn.symm {s : Set X} {d₁ d₂ : X → X → ℝ}
    (h : AreRoughlyEquivalentOn s d₁ d₂) : AreRoughlyEquivalentOn s d₂ d₁ :=
  let ⟨D, hD, hb⟩ := h
  ⟨D, hD, fun x hx y hy ↦ ⟨by linarith [(hb x hx y hy).2], by linarith [(hb x hx y hy).1]⟩⟩

lemma AreRoughlyEquivalentOn.trans {s : Set X} {d₁ d₂ d₃ : X → X → ℝ}
    (h₁₂ : AreRoughlyEquivalentOn s d₁ d₂) (h₂₃ : AreRoughlyEquivalentOn s d₂ d₃) :
    AreRoughlyEquivalentOn s d₁ d₃ :=
  let ⟨D₁, hD₁, hb₁⟩ := h₁₂; let ⟨D₂, hD₂, hb₂⟩ := h₂₃
  ⟨D₁ + D₂, add_nonneg hD₁ hD₂, fun x hx y hy ↦
    ⟨by linarith [(hb₁ x hx y hy).1, (hb₂ x hx y hy).1],
     by linarith [(hb₁ x hx y hy).2, (hb₂ x hx y hy).2]⟩⟩

lemma AreRoughlyEquivalentOn.mono {s t : Set X} {d₁ d₂ : X → X → ℝ}
    (h : AreRoughlyEquivalentOn t d₁ d₂) (hst : s ⊆ t) : AreRoughlyEquivalentOn s d₁ d₂ :=
  let ⟨D, hD, hb⟩ := h; ⟨D, hD, fun x hx y hy ↦ hb x (hst hx) y (hst hy)⟩

/-- On `Set.univ`, rough equivalence coincides with $(1, D)$-pairwise quasi-isometry. -/
theorem areRoughlyEquivalentOn_univ_iff_arePairwiseQuasiIsometricWith {d₁ d₂ : X → X → ℝ} :
    AreRoughlyEquivalentOn Set.univ d₁ d₂ ↔ ∃ D : ℝ, ArePairwiseQuasiIsometricWith 1 D d₁ d₂ := by
  refine ⟨fun ⟨D, hD, hb⟩ ↦ ⟨D, le_rfl, hD, fun x y ↦ ?_⟩,
    fun ⟨D, _, hD, hb⟩ ↦ ⟨D, hD, fun x _ y _ ↦ ?_⟩⟩
  · obtain ⟨hlo, hhi⟩ := hb x trivial y trivial
    rw [inv_one, one_mul]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hlo, hhi⟩ := hb x y
    rw [inv_one, one_mul] at hlo
    rw [one_mul] at hhi
    exact ⟨by linarith, by linarith⟩

/-- Rough equivalence on $s$ preserves divergence to $\infty$ from $x_0 \in s$ along any filter
eventually lying in $s$. -/
theorem tendsto_atTop_iff_of_areRoughlyEquivalentOn {ι : Type*} {l : Filter ι} {s : Set X}
    {d₁ d₂ : X → X → ℝ} (hs : AreRoughlyEquivalentOn s d₁ d₂) {x₀ : X} (hx₀ : x₀ ∈ s)
    {u : ι → X} (hu : ∀ᶠ n in l, u n ∈ s) :
    Filter.Tendsto (fun n ↦ d₁ x₀ (u n)) l Filter.atTop ↔
      Filter.Tendsto (fun n ↦ d₂ x₀ (u n)) l Filter.atTop := by
  have hfwd : ∀ {a₁ a₂ : X → X → ℝ}, AreRoughlyEquivalentOn s a₁ a₂ →
      Filter.Tendsto (fun n ↦ a₁ x₀ (u n)) l Filter.atTop →
      Filter.Tendsto (fun n ↦ a₂ x₀ (u n)) l Filter.atTop := by
    intro a₁ a₂ ⟨D, _, hb⟩ htend
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [Filter.tendsto_atTop.mp htend (B + D), hu] with n hn hun
    linarith [(hb x₀ hx₀ (u n) hun).1]
  exact ⟨hfwd hs, hfwd hs.symm⟩

/-- Left-argument version of `Metric.tendsto_atTop_iff_of_areRoughlyEquivalentOn`. -/
theorem tendsto_atTop_left_iff_of_areRoughlyEquivalentOn {ι : Type*} {l : Filter ι} {s : Set X}
    {d₁ d₂ : X → X → ℝ} (hs : AreRoughlyEquivalentOn s d₁ d₂) {x₀ : X} (hx₀ : x₀ ∈ s)
    {u : ι → X} (hu : ∀ᶠ n in l, u n ∈ s) :
    Filter.Tendsto (fun n ↦ d₁ (u n) x₀) l Filter.atTop ↔
      Filter.Tendsto (fun n ↦ d₂ (u n) x₀) l Filter.atTop := by
  have hfwd : ∀ {a₁ a₂ : X → X → ℝ}, AreRoughlyEquivalentOn s a₁ a₂ →
      Filter.Tendsto (fun n ↦ a₁ (u n) x₀) l Filter.atTop →
      Filter.Tendsto (fun n ↦ a₂ (u n) x₀) l Filter.atTop := by
    intro a₁ a₂ ⟨D, _, hb⟩ htend
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [Filter.tendsto_atTop.mp htend (B + D), hu] with n hn hun
    linarith [(hb (u n) hun x₀ hx₀).1]
  exact ⟨hfwd hs, hfwd hs.symm⟩

end PairwiseQuasiIsometry

/-! ### Logarithmic Supremum Ratio Calculus -/

section LogSupRatio

variable {ι : Type*}

/-- The set of pointwise ratios $\{f(a) / g(a) \mid a \in s\}$. -/
noncomputable def ratioSet (f g : ι → ℝ) (s : Set ι) : Set ℝ :=
  (fun a ↦ f a / g a) '' s

lemma ratioSet_def (f g : ι → ℝ) (s : Set ι) : ratioSet f g s = (fun a ↦ f a / g a) '' s := rfl

@[simp, grind =]
lemma mem_ratioSet {f g : ι → ℝ} {s : Set ι} {r : ℝ} :
    r ∈ ratioSet f g s ↔ ∃ a ∈ s, f a / g a = r := Iff.rfl

/-- The supremum ratio $\sup_{a \in s} f(a) / g(a) = \mathrm{sSup}(\mathrm{ratioSet}\;f\;g\;s)$.
Callers should guard against $s = \emptyset$, zero denominators, and unbounded ratio sets. -/
noncomputable def supRatio (f g : ι → ℝ) (s : Set ι) : ℝ := sSup (ratioSet f g s)

lemma supRatio_def (f g : ι → ℝ) (s : Set ι) : supRatio f g s = sSup (ratioSet f g s) := rfl

/-- The logarithmic supremum ratio $\log \sup_{a \in s} (f(a) / g(a))$. -/
noncomputable def logSupRatio (f g : ι → ℝ) (s : Set ι) : ℝ := Real.log (supRatio f g s)

lemma logSupRatio_def (f g : ι → ℝ) (s : Set ι) : logSupRatio f g s = Real.log (supRatio f g s) :=
  rfl

/-- Symmetrized logarithmic supremum ratio $\max(\log \sup_s (f / g), \log \sup_s (g / f))$. -/
noncomputable def symLogSupRatio (f g : ι → ℝ) (s : Set ι) : ℝ :=
  symmetrizeDist (fun u v ↦ logSupRatio u v s) f g

lemma symLogSupRatio_def (f g : ι → ℝ) (s : Set ι) :
    symLogSupRatio f g s = symmetrizeDist (fun u v ↦ logSupRatio u v s) f g := rfl

@[simp, grind =]
lemma symLogSupRatio_eq_max_logSupRatio (f g : ι → ℝ) (s : Set ι) :
    symLogSupRatio f g s = max (logSupRatio f g s) (logSupRatio g f s) := rfl

lemma symLogSupRatio_comm (f g : ι → ℝ) (s : Set ι) :
    symLogSupRatio f g s = symLogSupRatio g f s :=
  symmetrizeDist_comm (fun u v ↦ logSupRatio u v s) f g

lemma ratioSet_nonempty {f g : ι → ℝ} {s : Set ι} (hs : s.Nonempty) :
    (ratioSet f g s).Nonempty := hs.image (fun a ↦ f a / g a)

lemma le_supRatio_of_mem {f g : ι → ℝ} {s : Set ι} {a : ι} (ha : a ∈ s)
    (hbdd : BddAbove (ratioSet f g s)) : f a / g a ≤ supRatio f g s :=
  le_csSup hbdd ⟨a, ha, rfl⟩

lemma supRatio_le {f g : ι → ℝ} {s : Set ι} (hs : s.Nonempty) {M : ℝ}
    (hM : ∀ a ∈ s, f a / g a ≤ M) : supRatio f g s ≤ M :=
  csSup_le (ratioSet_nonempty hs) fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ hM a ha

lemma supRatio_nonneg {f g : ι → ℝ} {s : Set ι} (h : ∀ a ∈ s, 0 ≤ f a / g a) :
    0 ≤ supRatio f g s := Real.sSup_nonneg fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ h a ha

/-- Strict positivity $0 < \sup_s (f / g)$ on nonempty $s$ with positive $f, g$ and bounded
ratios. -/
theorem supRatio_pos {f g : ι → ℝ} {s : Set ι} (hs : s.Nonempty) (hf : ∀ a ∈ s, 0 < f a)
    (hg : ∀ a ∈ s, 0 < g a) (hbdd : BddAbove (ratioSet f g s)) : 0 < supRatio f g s :=
  let ⟨a, ha⟩ := hs
  lt_of_lt_of_le (div_pos (hf a ha) (hg a ha)) (le_supRatio_of_mem ha hbdd)

/-- Self-ratio identity $\sup_s (f / f) = 1$ on nonempty $s$ where $f$ is nonzero. -/
theorem supRatio_self {f : ι → ℝ} {s : Set ι} (hs : s.Nonempty) (hf : ∀ a ∈ s, f a ≠ 0) :
    supRatio f f s = 1 := by
  have heq : ratioSet f f s = {1} := by
    ext r
    simp only [mem_ratioSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h.symm.trans (div_self (hf a ha)),
      fun hr ↦ let ⟨a, ha⟩ := hs; ⟨a, ha, (div_self (hf a ha)).trans hr.symm⟩⟩
  rw [supRatio_def, heq, csSup_singleton]

/-- Self-log-ratio vanishing $\log \sup_s (f / f) = 0$ on nonempty $s$ where $f$ is nonzero. -/
theorem logSupRatio_self {f : ι → ℝ} {s : Set ι} (hs : s.Nonempty) (hf : ∀ a ∈ s, f a ≠ 0) :
    logSupRatio f f s = 0 := by rw [logSupRatio_def, supRatio_self hs hf, Real.log_one]

/-- Subset monotonicity of `Metric.supRatio`. -/
theorem supRatio_mono_set {f g : ι → ℝ} {s t : Set ι} (hst : s ⊆ t) (hs : s.Nonempty)
    (hbdd : BddAbove (ratioSet f g t)) : supRatio f g s ≤ supRatio f g t :=
  csSup_le_csSup hbdd (ratioSet_nonempty hs) (Set.image_mono hst)

/-- Subset monotonicity of `Metric.logSupRatio`. -/
theorem logSupRatio_mono_set {f g : ι → ℝ} {s t : Set ι} (hst : s ⊆ t) (hs : s.Nonempty)
    (hf : ∀ a ∈ s, 0 < f a) (hg : ∀ a ∈ s, 0 < g a) (hbdd : BddAbove (ratioSet f g t)) :
    logSupRatio f g s ≤ logSupRatio f g t :=
  Real.log_le_log (supRatio_pos hs hf hg (hbdd.mono (Set.image_mono hst)))
    (supRatio_mono_set hst hs hbdd)

private lemma ratio_le_mul_supRatio {f g h : ι → ℝ} {s : Set ι} {a : ι} (ha : a ∈ s)
    (hf : 0 ≤ f a) (hg : 0 < g a) (hh : 0 < h a)
    (hbdd₁ : BddAbove (ratioSet f g s)) (hbdd₂ : BddAbove (ratioSet g h s)) :
    f a / h a ≤ supRatio f g s * supRatio g h s := by
  have h1 : 0 ≤ f a / g a := div_nonneg hf hg.le
  have h2 : 0 ≤ g a / h a := div_nonneg hg.le hh.le
  have hmul : (f a / g a) * (g a / h a) = f a / h a :=
    div_mul_div_cancel₀ (a := f a) (c := h a) hg.ne'
  rw [← hmul]
  exact mul_le_mul (le_supRatio_of_mem ha hbdd₁) (le_supRatio_of_mem ha hbdd₂) h2
    (h1.trans (le_supRatio_of_mem ha hbdd₁))

/-- Boundedness of `ratioSet f h s` from boundedness of `ratioSet f g s` and `ratioSet g h s`. -/
theorem bddAbove_ratioSet_trans {f g h : ι → ℝ} {s : Set ι} (hf : ∀ a ∈ s, 0 ≤ f a)
    (hg : ∀ a ∈ s, 0 < g a) (hh : ∀ a ∈ s, 0 < h a)
    (hbdd₁ : BddAbove (ratioSet f g s)) (hbdd₂ : BddAbove (ratioSet g h s)) :
    BddAbove (ratioSet f h s) :=
  ⟨supRatio f g s * supRatio g h s, fun _ ⟨a, ha, hEq⟩ ↦
    hEq ▸ ratio_le_mul_supRatio ha (hf a ha) (hg a ha) (hh a ha) hbdd₁ hbdd₂⟩

/-- Submultiplicativity $\sup_s (f / h) \le \sup_s (f / g) \cdot \sup_s (g / h)$. -/
theorem supRatio_triangle {f g h : ι → ℝ} {s : Set ι} (hs : s.Nonempty)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hg : ∀ a ∈ s, 0 < g a) (hh : ∀ a ∈ s, 0 < h a)
    (hbdd₁ : BddAbove (ratioSet f g s)) (hbdd₂ : BddAbove (ratioSet g h s)) :
    supRatio f h s ≤ supRatio f g s * supRatio g h s :=
  supRatio_le hs fun a ha ↦ ratio_le_mul_supRatio ha (hf a ha) (hg a ha) (hh a ha) hbdd₁ hbdd₂

/-- Additive triangle inequality for `Metric.logSupRatio`. -/
theorem logSupRatio_triangle {f g h : ι → ℝ} {s : Set ι} (hs : s.Nonempty)
    (hf : ∀ a ∈ s, 0 < f a) (hg : ∀ a ∈ s, 0 < g a) (hh : ∀ a ∈ s, 0 < h a)
    (hbdd₁ : BddAbove (ratioSet f g s)) (hbdd₂ : BddAbove (ratioSet g h s)) :
    logSupRatio f h s ≤ logSupRatio f g s + logSupRatio g h s := by
  have hbdd₁₃ := bddAbove_ratioSet_trans (fun a ha ↦ (hf a ha).le) hg hh hbdd₁ hbdd₂
  have hpos₁₃ := supRatio_pos hs hf hh hbdd₁₃
  have hpos₁₂ := supRatio_pos hs hf hg hbdd₁
  have hpos₂₃ := supRatio_pos hs hg hh hbdd₂
  calc
    logSupRatio f h s ≤ Real.log (supRatio f g s * supRatio g h s) :=
      Real.log_le_log hpos₁₃ (supRatio_triangle hs (fun a ha ↦ (hf a ha).le) hg hh hbdd₁ hbdd₂)
    _ = logSupRatio f g s + logSupRatio g h s := Real.log_mul hpos₁₂.ne' hpos₂₃.ne'

/-- Additive triangle inequality for `Metric.symLogSupRatio`. -/
theorem symLogSupRatio_triangle {f g h : ι → ℝ} {s : Set ι} (hs : s.Nonempty)
    (hf : ∀ a ∈ s, 0 < f a) (hg : ∀ a ∈ s, 0 < g a) (hh : ∀ a ∈ s, 0 < h a)
    (hbdd₁₂ : BddAbove (ratioSet f g s)) (hbdd₂₁ : BddAbove (ratioSet g f s))
    (hbdd₂₃ : BddAbove (ratioSet g h s)) (hbdd₃₂ : BddAbove (ratioSet h g s)) :
    symLogSupRatio f h s ≤ symLogSupRatio f g s + symLogSupRatio g h s := by
  simp only [symLogSupRatio_eq_max_logSupRatio]
  refine max_le
    ((logSupRatio_triangle hs hf hg hh hbdd₁₂ hbdd₂₃).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  have htri := logSupRatio_triangle hs hh hg hf hbdd₃₂ hbdd₂₁
  linarith [le_max_right (logSupRatio f g s) (logSupRatio g f s),
    le_max_right (logSupRatio g h s) (logSupRatio h g s)]

/-- Evaluates `supRatio f g s = R` from a uniform upper bound and $\varepsilon$-close witnesses. -/
theorem supRatio_eq_of_approx {f g : ι → ℝ} {s : Set ι} {R : ℝ}
    (hle : ∀ a ∈ s, f a / g a ≤ R) (happrox : ∀ ε > 0, ∃ a ∈ s, R - ε < f a / g a) :
    supRatio f g s = R := by
  obtain ⟨a₀, ha₀, _⟩ := happrox 1 zero_lt_one
  have hbdd : BddAbove (ratioSet f g s) := ⟨R, fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ hle a ha⟩
  refine le_antisymm (supRatio_le ⟨a₀, ha₀⟩ hle) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨a, ha, hlt⟩ := happrox ε hε
  linarith [le_supRatio_of_mem ha hbdd]

/-- Evaluates `logSupRatio f g s = L` from a uniform log-ratio bound and $\varepsilon$-close
witnesses. -/
theorem logSupRatio_eq_of_approx {f g : ι → ℝ} {s : Set ι} {L : ℝ}
    (hf : ∀ a ∈ s, 0 < f a) (hg : ∀ a ∈ s, 0 < g a)
    (hle : ∀ a ∈ s, Real.log (f a / g a) ≤ L)
    (happrox : ∀ ε > 0, ∃ a ∈ s, L - ε < Real.log (f a / g a)) :
    logSupRatio f g s = L := by
  obtain ⟨a₀, ha₀, _⟩ := happrox 1 zero_lt_one
  have hs : s.Nonempty := ⟨a₀, ha₀⟩
  have hbdd : BddAbove (ratioSet f g s) := ⟨Real.exp L, fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸
    (Real.log_le_iff_le_exp (div_pos (hf a ha) (hg a ha))).mp (hle a ha)⟩
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rw [logSupRatio_def, Real.log_le_iff_le_exp (supRatio_pos hs hf hg hbdd)]
    exact supRatio_le hs fun a ha ↦
      (Real.log_le_iff_le_exp (div_pos (hf a ha) (hg a ha))).mp (hle a ha)
  · obtain ⟨a, ha, hlt⟩ := happrox ε hε
    have hlog_le : Real.log (f a / g a) ≤ logSupRatio f g s :=
      Real.log_le_log (div_pos (hf a ha) (hg a ha)) (le_supRatio_of_mem ha hbdd)
    linarith

/-- Subset-approximation invariance of `Metric.supRatio`. -/
theorem supRatio_eq_of_subset_approx {f g : ι → ℝ} {s t : Set ι} (hst : t ⊆ s)
    (ht : t.Nonempty) (hbdd : BddAbove (ratioSet f g s))
    (happrox : ∀ a ∈ s, ∀ ε > 0, ∃ b ∈ t, f a / g a - ε < f b / g b) :
    supRatio f g t = supRatio f g s := by
  obtain ⟨b₀, hb₀⟩ := ht
  have hbdd_t : BddAbove (ratioSet f g t) := hbdd.mono (Set.image_mono hst)
  refine le_antisymm (supRatio_mono_set hst ⟨b₀, hb₀⟩ hbdd)
    (supRatio_le ⟨b₀, hst hb₀⟩ fun a ha ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨b, hb, hlt⟩ := happrox a ha ε hε
  linarith [le_supRatio_of_mem hb hbdd_t]

/-- Subset-approximation invariance of `Metric.logSupRatio`. -/
theorem logSupRatio_eq_of_subset_approx {f g : ι → ℝ} {s t : Set ι} (hst : t ⊆ s)
    (ht : t.Nonempty) (hbdd : BddAbove (ratioSet f g s))
    (happrox : ∀ a ∈ s, ∀ ε > 0, ∃ b ∈ t, f a / g a - ε < f b / g b) :
    logSupRatio f g t = logSupRatio f g s := by
  rw [logSupRatio_def, logSupRatio_def, supRatio_eq_of_subset_approx hst ht hbdd happrox]

/-- Evaluates `logSupRatio f g s = L` from a uniform upper bound on $\log(f/g)$ over $s$ and a
sequence in $s$ whose log-ratios tend to $L$. -/
theorem logSupRatio_eq_of_tendsto {f g : ι → ℝ} {s : Set ι} {L : ℝ} {u : ℕ → ι}
    (hf : ∀ a ∈ s, 0 < f a) (hg : ∀ a ∈ s, 0 < g a)
    (hle : ∀ a ∈ s, Real.log (f a / g a) ≤ L) (hu : ∀ n : ℕ, u n ∈ s)
    (htend : Filter.Tendsto (fun n ↦ Real.log (f (u n) / g (u n))) Filter.atTop (nhds L)) :
    logSupRatio f g s = L := by
  refine logSupRatio_eq_of_approx hf hg hle fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hdist : |Real.log (f (u N) / g (u N)) - L| < ε := by
    simpa only [Real.dist_eq] using hN N le_rfl
  exact ⟨u N, hu N, by linarith [(abs_sub_lt_iff.mp hdist).2]⟩

/-- Scale invariance of `Metric.supRatio` under common nonzero scaling. -/
theorem supRatio_scale_invariance {c : ℝ} (hc : c ≠ 0) (f g : ι → ℝ) (s : Set ι) :
    supRatio (fun a ↦ c * f a) (fun a ↦ c * g a) s = supRatio f g s := by
  have heq : ratioSet (fun a ↦ c * f a) (fun a ↦ c * g a) s = ratioSet f g s := by
    ext r; simp only [mem_ratioSet, mul_div_mul_left _ _ hc]
  rw [supRatio_def, heq, ← supRatio_def]

/-- Scale invariance of `Metric.logSupRatio` under common nonzero scaling. -/
theorem logSupRatio_scale_invariance {c : ℝ} (hc : c ≠ 0) (f g : ι → ℝ) (s : Set ι) :
    logSupRatio (fun a ↦ c * f a) (fun a ↦ c * g a) s = logSupRatio f g s := by
  rw [logSupRatio_def, supRatio_scale_invariance hc, ← logSupRatio_def]

/-- Characterization of `Metric.symLogSupRatio` as $\sup_{a \in s} |\log(f(a) / g(a))|$. -/
theorem symLogSupRatio_eq_sSup_abs_log {f g : ι → ℝ} {s : Set ι} (hs : s.Nonempty)
    (hf : ∀ a ∈ s, 0 < f a) (hg : ∀ a ∈ s, 0 < g a)
    (hbdd₁ : BddAbove (ratioSet f g s)) (hbdd₂ : BddAbove (ratioSet g f s)) :
    symLogSupRatio f g s = sSup ((fun a ↦ |Real.log (f a / g a)|) '' s) := by
  have hbound : ∀ a ∈ s, |Real.log (f a / g a)| ≤ max (logSupRatio f g s) (logSupRatio g f s) := by
    intro a ha
    have h1 : Real.log (f a / g a) ≤ logSupRatio f g s :=
      Real.log_le_log (div_pos (hf a ha) (hg a ha)) (le_supRatio_of_mem ha hbdd₁)
    have h2 : -Real.log (f a / g a) ≤ logSupRatio g f s := by
      rw [← Real.log_inv, inv_div]
      exact Real.log_le_log (div_pos (hg a ha) (hf a ha)) (le_supRatio_of_mem ha hbdd₂)
    exact abs_le.mpr ⟨by linarith [le_max_right (logSupRatio f g s) (logSupRatio g f s)],
      h1.trans (le_max_left _ _)⟩
  have hbdd_abs : BddAbove ((fun a ↦ |Real.log (f a / g a)|) '' s) :=
    ⟨max (logSupRatio f g s) (logSupRatio g f s), fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ hbound a ha⟩
  rw [symLogSupRatio_eq_max_logSupRatio]
  refine le_antisymm (max_le ?_ ?_) (csSup_le (hs.image _) fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ hbound a ha)
  · rw [logSupRatio_def, Real.log_le_iff_le_exp (supRatio_pos hs hf hg hbdd₁)]
    exact supRatio_le hs fun a ha ↦ (Real.log_le_iff_le_exp (div_pos (hf a ha) (hg a ha))).mp
      ((le_abs_self _).trans (le_csSup hbdd_abs ⟨a, ha, rfl⟩))
  · rw [logSupRatio_def, Real.log_le_iff_le_exp (supRatio_pos hs hg hf hbdd₂)]
    refine supRatio_le hs fun a ha ↦ (Real.log_le_iff_le_exp (div_pos (hg a ha) (hf a ha))).mp ?_
    rw [show Real.log (g a / f a) = -Real.log (f a / g a) by rw [← Real.log_inv, inv_div]]
    exact (neg_le_abs _).trans (le_csSup hbdd_abs ⟨a, ha, rfl⟩)

/-- Nonnegativity of `Metric.symLogSupRatio` on nonempty $s$ with positive $f, g$ and bounded
ratios. -/
theorem symLogSupRatio_nonneg {f g : ι → ℝ} {s : Set ι} (hs : s.Nonempty)
    (hf : ∀ a ∈ s, 0 < f a) (hg : ∀ a ∈ s, 0 < g a)
    (hbdd₁ : BddAbove (ratioSet f g s)) (hbdd₂ : BddAbove (ratioSet g f s)) :
    0 ≤ symLogSupRatio f g s := by
  rw [symLogSupRatio_eq_sSup_abs_log hs hf hg hbdd₁ hbdd₂]
  exact Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _

/-- Squaring nonnegative numerator and positive denominator squares `Metric.supRatio`. -/
theorem supRatio_sq_eq_sq_supRatio {f g : ι → ℝ} {s : Set ι} (hs : s.Nonempty)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hg : ∀ a ∈ s, 0 < g a) (hbdd : BddAbove (ratioSet f g s)) :
    supRatio (fun a ↦ f a ^ 2) (fun a ↦ g a ^ 2) s = supRatio f g s ^ 2 := by
  have hnonneg := supRatio_nonneg fun a ha ↦ div_nonneg (hf a ha) (hg a ha).le
  have hsq_le : ∀ a ∈ s, f a ^ 2 / g a ^ 2 ≤ supRatio f g s ^ 2 := fun a ha ↦ by
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (hf a ha) (hg a ha).le) (le_supRatio_of_mem ha hbdd) 2
  have hbdd_sq : BddAbove (ratioSet (fun a ↦ f a ^ 2) (fun a ↦ g a ^ 2) s) :=
    ⟨supRatio f g s ^ 2, fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ hsq_le a ha⟩
  refine le_antisymm (supRatio_le hs hsq_le) ?_
  have hrt : supRatio f g s ≤ Real.sqrt (supRatio (fun a ↦ f a ^ 2) (fun a ↦ g a ^ 2) s) :=
    supRatio_le hs fun a ha ↦ Real.le_sqrt_of_sq_le (by
      rw [div_pow]; exact le_supRatio_of_mem ha hbdd_sq)
  calc
    supRatio f g s ^ 2 ≤ Real.sqrt (supRatio (fun a ↦ f a ^ 2) (fun a ↦ g a ^ 2) s) ^ 2 :=
      pow_le_pow_left₀ hnonneg hrt 2
    _ = supRatio (fun a ↦ f a ^ 2) (fun a ↦ g a ^ 2) s :=
      Real.sq_sqrt (supRatio_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Halving identity $\frac{1}{2}\log\sup_s (f^2 / g^2) = \log\sup_s (f / g)$. -/
theorem half_logSupRatio_sq_eq_logSupRatio {f g : ι → ℝ} {s : Set ι} (hs : s.Nonempty)
    (hf : ∀ a ∈ s, 0 < f a) (hg : ∀ a ∈ s, 0 < g a) (hbdd : BddAbove (ratioSet f g s)) :
    (1 / 2 : ℝ) * logSupRatio (fun a ↦ f a ^ 2) (fun a ↦ g a ^ 2) s = logSupRatio f g s := by
  rw [logSupRatio_def, supRatio_sq_eq_sq_supRatio hs (fun a ha ↦ (hf a ha).le) hg hbdd,
    Real.log_pow, ← logSupRatio_def]
  ring

private lemma ratio_le_sq_mul_of_bounds {K a₁ b₁ a₂ b₂ : ℝ} (hK : 0 < K) (ha₂ : 0 ≤ a₂)
    (hb₂ : 0 < b₂) (ha : a₁ ≤ K * a₂) (hb : K⁻¹ * b₂ ≤ b₁) :
    a₁ / b₁ ≤ K ^ 2 * (a₂ / b₂) := by
  have hdiv : a₁ / b₁ ≤ (K * a₂) / (K⁻¹ * b₂) :=
    div_le_div₀ (mul_nonneg hK.le ha₂) ha (mul_pos (inv_pos.mpr hK) hb₂) hb
  have hEq : (K * a₂) / (K⁻¹ * b₂) = K ^ 2 * (a₂ / b₂) := by field_simp
  exact hdiv.trans_eq hEq

/-- Transfers `BddAbove` of `ratioSet f₁ g₁ s` from `ratioSet f₂ g₂ s` under multiplicative
comparison bounds yielding a $K^2$ factor. -/
theorem bddAbove_ratioSet_of_mul_sq_bounds {f₁ g₁ f₂ g₂ : ι → ℝ} {s : Set ι} {K : ℝ}
    (hK : 0 < K) (hf₂ : ∀ a ∈ s, 0 ≤ f₂ a) (hg₂ : ∀ a ∈ s, 0 < g₂ a)
    (hf : ∀ a ∈ s, f₁ a ≤ K * f₂ a) (hg : ∀ a ∈ s, K⁻¹ * g₂ a ≤ g₁ a)
    (hbdd : BddAbove (ratioSet f₂ g₂ s)) : BddAbove (ratioSet f₁ g₁ s) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨K ^ 2 * max M 0, fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ ?_⟩
  have hM' : f₂ a / g₂ a ≤ max M 0 := (hM ⟨a, ha, rfl⟩).trans (le_max_left M 0)
  exact (ratio_le_sq_mul_of_bounds hK (hf₂ a ha) (hg₂ a ha) (hf a ha) (hg a ha)).trans
    (mul_le_mul_of_nonneg_left hM' (sq_nonneg K))

/-- Stability bound $|\log \sup_s (f_1 / g_1) - \log \sup_s (f_2 / g_2)| \le 2 \log K$ under
two-sided multiplicative $K$-comparison of both numerators and denominators. -/
theorem logSupRatio_abs_sub_le_of_mul_sq_bounds {f₁ g₁ f₂ g₂ : ι → ℝ} {s : Set ι} {K : ℝ}
    (hs : s.Nonempty) (hK : 0 < K)
    (hf₁ : ∀ a ∈ s, 0 < f₁ a) (hf₂ : ∀ a ∈ s, 0 < f₂ a)
    (hg₁ : ∀ a ∈ s, 0 < g₁ a) (hg₂ : ∀ a ∈ s, 0 < g₂ a)
    (hf : ∀ a ∈ s, K⁻¹ * f₂ a ≤ f₁ a ∧ f₁ a ≤ K * f₂ a)
    (hg : ∀ a ∈ s, K⁻¹ * g₂ a ≤ g₁ a ∧ g₁ a ≤ K * g₂ a)
    (hbdd₂ : BddAbove (ratioSet f₂ g₂ s)) :
    |logSupRatio f₁ g₁ s - logSupRatio f₂ g₂ s| ≤ 2 * Real.log K := by
  have hbdd₁ := bddAbove_ratioSet_of_mul_sq_bounds hK (fun a ha ↦ (hf₂ a ha).le) hg₂
    (fun a ha ↦ (hf a ha).2) (fun a ha ↦ (hg a ha).1) hbdd₂
  have hpos₁ := supRatio_pos hs hf₁ hg₁ hbdd₁
  have hpos₂ := supRatio_pos hs hf₂ hg₂ hbdd₂
  have h_le₁ : supRatio f₁ g₁ s ≤ K ^ 2 * supRatio f₂ g₂ s := supRatio_le hs fun a ha ↦
    (ratio_le_sq_mul_of_bounds hK (hf₂ a ha).le (hg₂ a ha) (hf a ha).2 (hg a ha).1).trans
      (mul_le_mul_of_nonneg_left (le_supRatio_of_mem ha hbdd₂) (sq_nonneg K))
  have h_le₂ : supRatio f₂ g₂ s ≤ K ^ 2 * supRatio f₁ g₁ s := supRatio_le hs fun a ha ↦ by
    have hf' : f₂ a ≤ K * f₁ a := by
      have hmul := mul_le_mul_of_nonneg_left (hf a ha).1 hK.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hmul
    have hg' : K⁻¹ * g₁ a ≤ g₂ a := by
      have hmul := mul_le_mul_of_nonneg_left (hg a ha).2 (inv_nonneg.mpr hK.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] at hmul
    exact (ratio_le_sq_mul_of_bounds hK (hf₁ a ha).le (hg₁ a ha) hf' hg').trans
      (mul_le_mul_of_nonneg_left (le_supRatio_of_mem ha hbdd₁) (sq_nonneg K))
  have hlog₁ : logSupRatio f₁ g₁ s - logSupRatio f₂ g₂ s ≤ 2 * Real.log K := by
    have h := Real.log_le_log hpos₁ h_le₁
    rw [Real.log_mul (pow_ne_zero 2 hK.ne') hpos₂.ne', Real.log_pow] at h
    norm_num at h
    linarith [logSupRatio_def f₁ g₁ s, logSupRatio_def f₂ g₂ s]
  have hlog₂ : logSupRatio f₂ g₂ s - logSupRatio f₁ g₁ s ≤ 2 * Real.log K := by
    have h := Real.log_le_log hpos₂ h_le₂
    rw [Real.log_mul (pow_ne_zero 2 hK.ne') hpos₁.ne', Real.log_pow] at h
    norm_num at h
    linarith [logSupRatio_def f₁ g₁ s, logSupRatio_def f₂ g₂ s]
  exact abs_sub_le_iff.mpr ⟨hlog₁, hlog₂⟩

end LogSupRatio

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Standard asymmetric linear weak metric $\delta(x, y) = \max(y - x, 0) + 2 \max(x - y, 0)$
on $\mathbb{R}$. -/
def asymmetricLinearWeakMetric (x y : ℝ) : ℝ := max (y - x) 0 + 2 * max (x - y) 0

lemma asymmetricLinearWeakMetric_def (x y : ℝ) :
    asymmetricLinearWeakMetric x y = max (y - x) 0 + 2 * max (x - y) 0 := rfl

@[simp, grind =]
lemma asymmetricLinearWeakMetric_apply (x y : ℝ) :
    asymmetricLinearWeakMetric x y = max (y - x) 0 + 2 * max (x - y) 0 := rfl

private lemma dist_real_eq_max_add_max (x y : ℝ) :
    dist x y = max (y - x) 0 + max (x - y) 0 := by
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), max_eq_left (sub_nonneg.mpr hxy),
      max_eq_right (sub_nonpos.mpr hxy)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_right (sub_nonpos.mpr hyx),
      max_eq_left (sub_nonneg.mpr hyx)]; ring

/-- `Metric.asymmetricLinearWeakMetric` is a weak metric on $\mathbb{R}$. -/
theorem isWeakMetric_asymmetricLinearWeakMetric : IsWeakMetric asymmetricLinearWeakMetric := by
  have hfwd := QuasiUniformity.isQuasiPseudometric_max_sub_zero_real
  have hbwd := QuasiUniformity.isQuasiPseudometric_dualPremetric_iff.mpr hfwd
  refine ⟨⟨⟨fun x y ↦ add_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) (le_max_right _ _)),
    fun x ↦ by simp⟩, fun x y z ↦ ?_⟩, fun x y hxy ↦ ?_⟩
  · have h1 := hfwd.triangle x y z
    have h2 := hbwd.triangle x y z
    simp only [asymmetricLinearWeakMetric_apply, QuasiUniformity.dualPremetric_apply] at h1 h2 ⊢
    linarith
  · rw [asymmetricLinearWeakMetric_apply] at hxy
    have h1 : max (y - x) 0 ≤ 0 := by linarith [le_max_right (x - y) (0 : ℝ)]
    have h2 : max (x - y) 0 ≤ 0 := by linarith [le_max_right (y - x) (0 : ℝ)]
    linarith [(le_max_left (y - x) 0).trans h1, (le_max_left (x - y) 0).trans h2]

/-- Positive witness: `Metric.asymmetricLinearWeakMetric` is an asymmetric weak metric on
$\mathbb{R}$. -/
theorem isAsymmetricWeakMetric_asymmetricLinearWeakMetric :
    IsAsymmetricWeakMetric asymmetricLinearWeakMetric :=
  ⟨isWeakMetric_asymmetricLinearWeakMetric, 0, 1, by norm_num [asymmetricLinearWeakMetric_apply]⟩

/-- Positive witness: `Metric.asymmetricLinearWeakMetric` is pairwise quasi-isometric to `dist` on
$\mathbb{R}$. -/
theorem arePairwiseQuasiIsometric_asymmetricLinearWeakMetric_dist :
    ArePairwiseQuasiIsometric asymmetricLinearWeakMetric (dist : ℝ → ℝ → ℝ) := by
  refine ⟨2, 0, by norm_num, le_rfl, fun x y ↦ ?_⟩
  rw [asymmetricLinearWeakMetric_apply, dist_real_eq_max_add_max]
  have h1 : 0 ≤ max (y - x) 0 := le_max_right _ _
  have h2 : 0 ≤ max (x - y) 0 := le_max_right _ _
  constructor <;> linarith

/-- Positive witness: `Metric.asymmetricLinearWeakMetric` is weakly complete on $\mathbb{R}$. -/
theorem isWeakComplete_asymmetricLinearWeakMetric : IsWeakComplete asymmetricLinearWeakMetric := by
  have hdist : ∀ x y : ℝ, dist x y ≤ 1 * asymmetricLinearWeakMetric x y := fun x y ↦ by
    rw [one_mul, dist_real_eq_max_add_max, asymmetricLinearWeakMetric_apply]
    linarith [le_max_right (x - y) (0 : ℝ)]
  have hupper : ∀ x y : ℝ, asymmetricLinearWeakMetric x y ≤ 2 * dist x y := fun x y ↦ by
    rw [dist_real_eq_max_add_max, asymmetricLinearWeakMetric_apply]
    linarith [le_max_right (y - x) (0 : ℝ)]
  exact IsWeakComplete.of_le_mul isWeakMetric_asymmetricLinearWeakMetric.isQuasiPseudometric
    (QuasiUniformity.isQuasiPseudometric_dist ℝ) hupper hdist
    (isWeakComplete_dist_iff_completeSpace.mpr inferInstance)

/-- Negative witness: the constant zero function on any nontrivial type is not a weak metric. -/
theorem not_isWeakMetric_zero {X : Type*} [Nontrivial X] :
    ¬ IsWeakMetric (fun _ _ : X ↦ (0 : ℝ)) := fun h ↦
  let ⟨_, _, hxy⟩ := exists_pair_ne X; hxy (h.eq_of_eq_zero rfl)

/-- Negative witness separating `IsQuasiPseudometric` from `IsWeakMetric` on $\mathbb{R}$. -/
theorem not_isWeakMetric_max_sub_zero_real :
    ¬ IsWeakMetric (fun x y : ℝ ↦ max (y - x) 0) := fun h ↦ by
  have h10 : (1 : ℝ) = 0 := h.eq_of_eq_zero (by norm_num)
  norm_num at h10

/-- Negative completeness witness: $(0, 1) \subseteq \mathbb{R}$ is not weakly complete for
`dist`. -/
theorem not_isWeakComplete_Ioo_zero_one :
    ¬ IsWeakComplete (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) := by
  intro hcomp
  let u : ℕ → Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by positivity, by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_lt_one (by linarith)]; linarith⟩
  have hcauchy : IsWeakCauchy (dist : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → ℝ) u := by
    rw [isWeakCauchy_dist_iff_cauchySeq]
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : 1 / ((m : ℝ) + 2) < ε / 2 :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by
        have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith)) hN
    have hn' : 1 / ((n : ℝ) + 2) < ε / 2 :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)) hN
    change |1 / ((m : ℝ) + 2) - 1 / ((n : ℝ) + 2)| < ε
    rw [abs_lt]
    constructor <;> linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) by positivity,
      show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) by positivity]
  obtain ⟨x, hx⟩ := hcomp u hcauchy
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
  have hlimx : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds x.val) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Subtype.dist_eq, dist_comm x.val] using hx)
  linarith [x.property.1, tendsto_nhds_unique hlimx hlim0]

/-- Negative witness: on $\mathbb{R}$, $\min(|x - y|, 1)$ and `dist` are not pairwise
quasi-isometric in either order. -/
theorem not_arePairwiseQuasiIsometric_capped_dist_real :
    ¬ ArePairwiseQuasiIsometric (fun x y : ℝ ↦ min (dist x y) 1) (dist : ℝ → ℝ → ℝ) ∧
    ¬ ArePairwiseQuasiIsometric (dist : ℝ → ℝ → ℝ) (fun x y : ℝ ↦ min (dist x y) 1) := by
  refine not_arePairwiseQuasiIsometric_of_bddAbove_tendsto_atTop (l := (Filter.atTop : Filter ℕ))
    (x₀ := (0 : ℝ)) (u := fun n : ℕ ↦ (n : ℝ)) (B := 1) (fun _ ↦ min_le_right _ _) ?_
  simpa only [Real.dist_eq, zero_sub, abs_neg, Nat.abs_cast] using tendsto_natCast_atTop_atTop

/-- Concrete positive witness for `Metric.symLogSupRatio` and
`Metric.half_logSupRatio_sq_eq_logSupRatio` on `Fin 2`. -/
theorem symLogSupRatio_finTwo_witness :
    symLogSupRatio (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1) (fun _ : Fin 2 ↦ (1 : ℝ))
      Set.univ = Real.log 2 ∧
    (1 / 2 : ℝ) * logSupRatio (fun i : Fin 2 ↦ (if i = 0 then (2 : ℝ) else 1) ^ 2)
      (fun _ : Fin 2 ↦ (1 : ℝ) ^ 2) Set.univ = Real.log 2 := by
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let g : Fin 2 → ℝ := fun _ ↦ 1
  have hf : ∀ i ∈ (Set.univ : Set (Fin 2)), 0 < f i := fun i _ ↦ by
    fin_cases i <;> norm_num [f]
  have hg : ∀ i ∈ (Set.univ : Set (Fin 2)), 0 < g i := fun _ _ ↦ zero_lt_one
  have hbdd₁ : BddAbove (ratioSet f g Set.univ) := ⟨2, fun _ ⟨i, _, hEq⟩ ↦
    hEq ▸ by fin_cases i <;> norm_num [f, g]⟩
  have hbdd₂ : BddAbove (ratioSet g f Set.univ) := ⟨1, fun _ ⟨i, _, hEq⟩ ↦
    hEq ▸ by fin_cases i <;> norm_num [f, g]⟩
  have hsup₁ : supRatio f g Set.univ = 2 := le_antisymm
    (supRatio_le ⟨0, trivial⟩ fun i _ ↦ by fin_cases i <;> norm_num [f, g])
    (by simpa [f, g] using le_supRatio_of_mem (a := (0 : Fin 2)) trivial hbdd₁)
  have hsup₂ : supRatio g f Set.univ = 1 := le_antisymm
    (supRatio_le ⟨1, trivial⟩ fun i _ ↦ by fin_cases i <;> norm_num [f, g])
    (by simpa [f, g] using le_supRatio_of_mem (a := (1 : Fin 2)) trivial hbdd₂)
  have hsym : symLogSupRatio f g Set.univ = Real.log 2 := by
    rw [symLogSupRatio_eq_max_logSupRatio, logSupRatio_def, hsup₁, logSupRatio_def, hsup₂,
      Real.log_one, max_eq_left (Real.log_nonneg (by norm_num))]
  have hhalf := half_logSupRatio_sq_eq_logSupRatio ⟨0, trivial⟩ hf hg hbdd₁
  rw [logSupRatio_def f g, hsup₁] at hhalf
  exact ⟨hsym, hhalf⟩

end Witnesses

end Metric

end
