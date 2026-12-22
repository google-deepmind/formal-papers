module

public import PaperLib.Order.Domain.ChainComplete
public import PaperLib.Order.Domain.SeqChainComplete
public import PaperLib.Topology.MetricSpace.QuasiMetric.Basic

/-!
# Smyth Completeness, Weightable Quasi-Metrics, and Specialization Chain-Completeness

This module develops left and right $K$-Cauchy sequences, right $K$-sequential completeness, left
and right Smyth completeness, weightable quasi-metric spaces, specialization $\omega$-chain
completeness, Künzi's theorem, closed subspace inheritance, and quasi-contraction fixed-point
bridges on $T_0$-quasi-metric spaces.

## Main declarations

- `Metric.ForwardZeroDist`, `Metric.toForwardZeroDist`, `Metric.ofForwardZeroDist`,
  `Metric.forwardZeroDistOrderIsoDualZeroDist`: forward specialization partial-order carrier
  ordered by $p \le q \iff d(p, q) = 0$ and its order isomorphism with `Metric.ZeroDist` of
  `QuasiUniformity.dualPremetric`.
- `Metric.IsLeftKCauchy`, `Metric.IsRightKCauchy`, `Metric.IsRightKSequentiallyComplete`,
  `Metric.IsLeftSmythComplete`, `Metric.IsRightSmythComplete`, `Metric.IsWeightable`,
  `Metric.IsSpecChainComplete`: $K$-Cauchy sequences, weightability, Smyth completeness, and
  specialization chain-completeness typeclasses with `@[simp, grind =]` characterizations.
- `Metric.isLUB_of_tendsto_symmetrizeDist_of_monotone`,
  `Metric.isLUB_of_tendsto_weakMetricTopology_of_upperBounds`: limit-as-supremum theorems in
  `Metric.ForwardZeroDist`.
- `Metric.IsWeightable.isLeftSmythComplete_of_isBicomplete`,
  `Metric.IsLeftSmythComplete.isSpecChainComplete`,
  `Metric.IsRightSmythComplete.dual_isSpecChainComplete`,
  `Metric.IsWeightable.isSpecChainComplete_of_isBicomplete`,
  `Metric.IsSpecChainComplete.exists_isLUB_of_monotone`,
  `Metric.instIsSeqChainCompleteForwardZeroDist`, `Metric.instIsChainCompleteForwardZeroDist`,
  `Metric.IsLeftSmythComplete.restrict`, `Metric.IsSpecChainComplete.restrict`: Künzi's theorem,
  completeness implications, and closed subspace inheritance.
- `Metric.tendsto_iterate_succ_of_continuous_weakMetricTopology`,
  `Metric.continuous_weakMetricTopology_monotone_forwardZeroDist`,
  `Metric.isSeqOrderContinuous_of_continuous_weakMetricTopology`,
  `Metric.IsQuasiContractionWith.existsUnique_fixedPoint_of_le_apply`: continuity bridges,
  sequential order continuity of $\tau_d$-continuous self-maps, and the Banach-type fixed-point
  theorem for quasi-contractions on specialization chain-complete spaces.
- Positive and negative witnesses on complete metric spaces, $[0, \infty)$, $[0, 1]$, $\mathbb{R}$,
  and $(0, \infty)$.

## References

* Asier Estevan, Juan-José Minãna, Oscar Valero, *On fixed point theory in partially ordered
  sets and an application to asymptotic complexity of algorithms*, arXiv:2401.13400 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped Topology

open Metric

namespace PaperLib.Metric

/-! ### Forward Specialization Poset `Metric.ForwardZeroDist` -/

section ForwardZeroDist

universe u
variable {X : Type u}

/-- Type synonym for $X$ equipped with the forward specialization `PartialOrder` of a
$T_0$-quasi-metric $d$, defined by $p \le q \iff d(p, q) = 0$. -/
@[expose]
def ForwardZeroDist {X : Type u} (_d : X → X → ℝ) : Type u := X

/-- Canonical equivalence from $X$ to `Metric.ForwardZeroDist d`. -/
@[expose]
def toForwardZeroDist (d : X → X → ℝ) : X ≃ ForwardZeroDist d := Equiv.refl X

/-- Canonical equivalence from `Metric.ForwardZeroDist d` back to $X$. -/
@[expose]
def ofForwardZeroDist (d : X → X → ℝ) : ForwardZeroDist d ≃ X := Equiv.refl X

@[simp, grind =] lemma toForwardZeroDist_symm (d : X → X → ℝ) :
    (toForwardZeroDist d).symm = ofForwardZeroDist d := rfl

@[simp, grind =] lemma ofForwardZeroDist_symm (d : X → X → ℝ) :
    (ofForwardZeroDist d).symm = toForwardZeroDist d := rfl

@[simp, grind =] lemma toForwardZeroDist_ofForwardZeroDist (d : X → X → ℝ)
    (x : ForwardZeroDist d) : toForwardZeroDist d (ofForwardZeroDist d x) = x := rfl

@[simp, grind =] lemma ofForwardZeroDist_toForwardZeroDist (d : X → X → ℝ) (x : X) :
    ofForwardZeroDist d (toForwardZeroDist d x) = x := rfl

/-- Nonemptiness transfers to `Metric.ForwardZeroDist d`. -/
instance instNonemptyForwardZeroDist (d : X → X → ℝ) [Nonempty X] :
    Nonempty (ForwardZeroDist d) :=
  (ofForwardZeroDist d).nonempty

/-- Nontriviality transfers to `Metric.ForwardZeroDist d`. -/
instance instNontrivialForwardZeroDist (d : X → X → ℝ) [Nontrivial X] :
    Nontrivial (ForwardZeroDist d) :=
  (toForwardZeroDist d).injective.nontrivial

/-- Countability transfers to `Metric.ForwardZeroDist d`. -/
instance instCountableForwardZeroDist (d : X → X → ℝ) [Countable X] :
    Countable (ForwardZeroDist d) :=
  (ofForwardZeroDist d).injective.countable

/-- Forward specialization `PartialOrder` on `Metric.ForwardZeroDist d` ordered by
$p \le q \iff d(p, q) = 0$. -/
instance instPartialOrderForwardZeroDist {X : Type*} (d : X → X → ℝ) [IsT0QuasiMetric d] :
    PartialOrder (ForwardZeroDist d) where
  le p q := d (ofForwardZeroDist d p) (ofForwardZeroDist d q) = 0
  le_refl p := IsT0QuasiMetric.self d (ofForwardZeroDist d p)
  le_trans p q r hpq hqr :=
    le_antisymm
      ((IsT0QuasiMetric.triangle d (ofForwardZeroDist d p) (ofForwardZeroDist d q)
          (ofForwardZeroDist d r)).trans_eq
        (by rw [hpq, hqr, add_zero]))
      (IsT0QuasiMetric.nonneg d (ofForwardZeroDist d p) (ofForwardZeroDist d r))
  le_antisymm p q hpq hqp :=
    (ofForwardZeroDist d).injective (IsT0QuasiMetric.eq_of_eq_zero hpq hqp)

/-- In `Metric.ForwardZeroDist d`, `toForwardZeroDist d p ≤ toForwardZeroDist d q` holds iff
`d p q = 0`. -/
@[simp, grind =]
theorem toForwardZeroDist_le_iff {d : X → X → ℝ} [IsT0QuasiMetric d] {p q : X} :
    toForwardZeroDist d p ≤ toForwardZeroDist d q ↔ d p q = 0 := Iff.rfl

/-- Canonical order isomorphism between `Metric.ForwardZeroDist d` and
`Metric.ZeroDist (QuasiUniformity.dualPremetric d)`. -/
@[expose]
def forwardZeroDistOrderIsoDualZeroDist (d : X → X → ℝ) [IsT0QuasiMetric d] :
    ForwardZeroDist d ≃o ZeroDist (QuasiUniformity.dualPremetric d) where
  toEquiv := (ofForwardZeroDist d).trans (toZeroDist (QuasiUniformity.dualPremetric d))
  map_rel_iff' {p q} := by
    change toZeroDist (QuasiUniformity.dualPremetric d) (ofForwardZeroDist d p) ≤
      toZeroDist (QuasiUniformity.dualPremetric d) (ofForwardZeroDist d q) ↔ p ≤ q
    rw [toZeroDist_le_iff, QuasiUniformity.dualPremetric_apply]
    rfl

@[simp] lemma forwardZeroDistOrderIsoDualZeroDist_apply (d : X → X → ℝ) [IsT0QuasiMetric d]
    (p : ForwardZeroDist d) :
    forwardZeroDistOrderIsoDualZeroDist d p =
      toZeroDist (QuasiUniformity.dualPremetric d) (ofForwardZeroDist d p) := rfl

@[simp] lemma forwardZeroDistOrderIsoDualZeroDist_symm_apply (d : X → X → ℝ)
    [IsT0QuasiMetric d] (q : ZeroDist (QuasiUniformity.dualPremetric d)) :
    (forwardZeroDistOrderIsoDualZeroDist d).symm q =
      toForwardZeroDist d (ofZeroDist (QuasiUniformity.dualPremetric d) q) := rfl

end ForwardZeroDist

/-! ### Left/Right $K$-Cauchy Sequences and Smyth Completeness Classes -/

section SmythClasses

variable {X : Type*}

/-- A sequence $u : \mathbb{N} \to X$ is *left $K$-Cauchy* for $d$ if for every $\varepsilon > 0$
there exists $N \in \mathbb{N}$ such that $d(u_m, u_n) < \varepsilon$ whenever
$N \le m \le n$. -/
@[expose]
def IsLeftKCauchy (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → d (u m) (u n) < ε

lemma isLeftKCauchy_def (d : X → X → ℝ) (u : ℕ → X) :
    IsLeftKCauchy d u =
      (∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → d (u m) (u n) < ε) := rfl

@[grind =]
lemma isLeftKCauchy_iff {d : X → X → ℝ} {u : ℕ → X} :
    IsLeftKCauchy d u ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → d (u m) (u n) < ε := Iff.rfl

/-- Left $K$-Cauchy sequences coincide with forward weak-Cauchy sequences (`Metric.IsWeakCauchy`).
-/
theorem isLeftKCauchy_iff_isWeakCauchy {d : X → X → ℝ} {u : ℕ → X} :
    IsLeftKCauchy d u ↔ IsWeakCauchy d u := Iff.rfl

/-- A sequence $u : \mathbb{N} \to X$ is *right $K$-Cauchy* for $d$ if for every $\varepsilon > 0$
there exists $N \in \mathbb{N}$ such that $d(u_n, u_m) < \varepsilon$ whenever
$N \le m \le n$. -/
@[expose]
def IsRightKCauchy (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → d (u n) (u m) < ε

lemma isRightKCauchy_def (d : X → X → ℝ) (u : ℕ → X) :
    IsRightKCauchy d u =
      (∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → d (u n) (u m) < ε) := rfl

@[grind =]
lemma isRightKCauchy_iff {d : X → X → ℝ} {u : ℕ → X} :
    IsRightKCauchy d u ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → d (u n) (u m) < ε := Iff.rfl

/-- Right $K$-Cauchy sequences for $d$ coincide with left $K$-Cauchy sequences for
`QuasiUniformity.dualPremetric d`. -/
theorem isRightKCauchy_iff_isLeftKCauchy_dualPremetric {d : X → X → ℝ} {u : ℕ → X} :
    IsRightKCauchy d u ↔ IsLeftKCauchy (QuasiUniformity.dualPremetric d) u := Iff.rfl

/-- Every sequence that is monotone in `Metric.ForwardZeroDist d` is left $K$-Cauchy. -/
theorem isLeftKCauchy_of_monotone_forwardZeroDist {d : X → X → ℝ} [IsT0QuasiMetric d] {u : ℕ → X}
    (hu : Monotone fun n ↦ toForwardZeroDist d (u n)) : IsLeftKCauchy d u := fun _ hε ↦
  ⟨0, fun _ _ _ hmn ↦ (toForwardZeroDist_le_iff.mp (hu hmn)).symm ▸ hε⟩

/-- Every sequence that is monotone in `Metric.ZeroDist d` is right $K$-Cauchy. -/
theorem isRightKCauchy_of_monotone_zeroDist {d : X → X → ℝ} [IsT0QuasiMetric d] {u : ℕ → X}
    (hu : Monotone fun n ↦ toZeroDist d (u n)) : IsRightKCauchy d u := fun _ hε ↦
  ⟨0, fun _ _ _ hmn ↦ (toZeroDist_le_iff.mp (hu hmn)).symm ▸ hε⟩

/-- A space $(X, d)$ is *right $K$-sequentially complete* if every right $K$-Cauchy sequence
converges in `Metric.weakMetricTopology d`. -/
class IsRightKSequentiallyComplete {X : Type*} (d : X → X → ℝ) : Prop where
  /-- Every right $K$-Cauchy sequence converges in `weakMetricTopology d`. -/
  exists_tendsto_of_isRightKCauchy :
    ∀ u : ℕ → X, IsRightKCauchy d u →
      ∃ x : X, Filter.Tendsto u Filter.atTop (@nhds X (weakMetricTopology d) x)

@[grind =]
theorem isRightKSequentiallyComplete_iff {d : X → X → ℝ} :
    IsRightKSequentiallyComplete d ↔
      ∀ u : ℕ → X, IsRightKCauchy d u →
        ∃ x : X, Filter.Tendsto u Filter.atTop (@nhds X (weakMetricTopology d) x) :=
  ⟨fun h ↦ h.exists_tendsto_of_isRightKCauchy, fun h ↦ ⟨h⟩⟩

/-- A space $(X, d)$ is *left Smyth complete* if every left $K$-Cauchy sequence converges in the
symmetrized topology `Metric.weakMetricTopology (Metric.symmetrizeDist d)`. -/
class IsLeftSmythComplete {X : Type*} (d : X → X → ℝ) : Prop where
  /-- Every left $K$-Cauchy sequence converges in `weakMetricTopology (symmetrizeDist d)`. -/
  exists_tendsto_of_isLeftKCauchy :
    ∀ u : ℕ → X, IsLeftKCauchy d u →
      ∃ x : X, Filter.Tendsto u Filter.atTop (@nhds X (weakMetricTopology (symmetrizeDist d)) x)

@[grind =]
theorem isLeftSmythComplete_iff {d : X → X → ℝ} :
    IsLeftSmythComplete d ↔
      ∀ u : ℕ → X, IsLeftKCauchy d u →
        ∃ x : X, Filter.Tendsto u Filter.atTop
          (@nhds X (weakMetricTopology (symmetrizeDist d)) x) :=
  ⟨fun h ↦ h.exists_tendsto_of_isLeftKCauchy, fun h ↦ ⟨h⟩⟩

/-- A space $(X, d)$ is *right Smyth complete* if every right $K$-Cauchy sequence converges in the
symmetrized topology `Metric.weakMetricTopology (Metric.symmetrizeDist d)`. -/
class IsRightSmythComplete {X : Type*} (d : X → X → ℝ) : Prop where
  /-- Every right $K$-Cauchy sequence converges in `weakMetricTopology (symmetrizeDist d)`. -/
  exists_tendsto_of_isRightKCauchy :
    ∀ u : ℕ → X, IsRightKCauchy d u →
      ∃ x : X, Filter.Tendsto u Filter.atTop (@nhds X (weakMetricTopology (symmetrizeDist d)) x)

@[grind =]
theorem isRightSmythComplete_iff {d : X → X → ℝ} :
    IsRightSmythComplete d ↔
      ∀ u : ℕ → X, IsRightKCauchy d u →
        ∃ x : X, Filter.Tendsto u Filter.atTop
          (@nhds X (weakMetricTopology (symmetrizeDist d)) x) :=
  ⟨fun h ↦ h.exists_tendsto_of_isRightKCauchy, fun h ↦ ⟨h⟩⟩

/-- Right Smyth completeness of $d$ is equivalent to left Smyth completeness of
`QuasiUniformity.dualPremetric d`. -/
theorem isRightSmythComplete_iff_isLeftSmythComplete_dualPremetric {d : X → X → ℝ} :
    IsRightSmythComplete d ↔ IsLeftSmythComplete (QuasiUniformity.dualPremetric d) := by
  rw [isRightSmythComplete_iff, isLeftSmythComplete_iff, symmetrizeDist_dualPremetric]
  simp only [isRightKCauchy_iff_isLeftKCauchy_dualPremetric]

/-- A function $d : X \to X \to \mathbb{R}$ is *weightable* if there exists a nonnegative weight
function $w : X \to \mathbb{R}$ satisfying $d(x, y) + w(x) = d(y, x) + w(y)$ for all
$x, y \in X$. -/
class IsWeightable {X : Type*} (d : X → X → ℝ) : Prop where
  /-- Existence of a nonnegative weight function balancing asymmetry. -/
  exists_weight : ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ ∀ x y, d x y + w x = d y x + w y

@[grind =]
theorem isWeightable_iff {d : X → X → ℝ} :
    IsWeightable d ↔ ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ ∀ x y, d x y + w x = d y x + w y :=
  ⟨fun h ↦ h.exists_weight, fun h ↦ ⟨h⟩⟩

/-- A $T_0$-quasi-metric space $(X, d)$ is *specialization chain-complete* if every
$\mathbb{N}$-chain in `Metric.ForwardZeroDist d` converges in
`Metric.weakMetricTopology (Metric.symmetrizeDist d)`. -/
class IsSpecChainComplete {X : Type*} (d : X → X → ℝ) [IsT0QuasiMetric d] : Prop where
  /-- Every monotone sequence in `ForwardZeroDist d` converges in
  `weakMetricTopology (symmetrizeDist d)`. -/
  exists_tendsto_of_monotone :
    ∀ u : ℕ → X, Monotone (fun n ↦ toForwardZeroDist d (u n)) →
      ∃ x : X, Filter.Tendsto u Filter.atTop (@nhds X (weakMetricTopology (symmetrizeDist d)) x)

@[grind =]
theorem isSpecChainComplete_iff {d : X → X → ℝ} [IsT0QuasiMetric d] :
    IsSpecChainComplete d ↔
      ∀ u : ℕ → X, Monotone (fun n ↦ toForwardZeroDist d (u n)) →
        ∃ x : X, Filter.Tendsto u Filter.atTop
          (@nhds X (weakMetricTopology (symmetrizeDist d)) x) :=
  ⟨fun h ↦ h.exists_tendsto_of_monotone, fun h ↦ ⟨h⟩⟩

end SmythClasses

/-! ### Limit-as-Supremum, Künzi's Theorem, and Completeness Hierarchy -/

section CompletenessHierarchy

variable {X : Type*}

private lemma isQPSymm {X : Type*} (d : X → X → ℝ) [hd : IsT0QuasiMetric d] :
    QuasiUniformity.IsQuasiPseudometric (symmetrizeDist d) :=
  isQuasiPseudometric_symmetrizeDist hd.isQuasiPseudometric

/-- If `toForwardZeroDist d x` is an upper bound of `toForwardZeroDist d ∘ u` and `u` converges to
`x` in `Metric.weakMetricTopology d`, then `toForwardZeroDist d x` is the least upper bound of the
range of `toForwardZeroDist d ∘ u`. -/
theorem isLUB_of_tendsto_weakMetricTopology_of_upperBounds {d : X → X → ℝ} [hd : IsT0QuasiMetric d]
    {u : ℕ → X} {x : X}
    (hub : toForwardZeroDist d x ∈ upperBounds (Set.range fun n ↦ toForwardZeroDist d (u n)))
    (htend : Filter.Tendsto u Filter.atTop (@nhds X (weakMetricTopology d) x)) :
    IsLUB (Set.range fun n ↦ toForwardZeroDist d (u n)) (toForwardZeroDist d x) := by
  refine ⟨hub, fun b hb ↦ ?_⟩
  rw [← toForwardZeroDist_ofForwardZeroDist d b, toForwardZeroDist_le_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (IsT0QuasiMetric.nonneg d x (ofForwardZeroDist d b))
  have hlt := (tendsto_nhds_weakMetricTopology_iff_forall_lt
    hd.isQuasiPseudometric).mp htend ε hε
  obtain ⟨n, hn⟩ := hlt.exists
  have hun_b : d (u n) (ofForwardZeroDist d b) = 0 := by
    have hle : toForwardZeroDist d (u n) ≤ toForwardZeroDist d (ofForwardZeroDist d b) := by
      simpa only [toForwardZeroDist_ofForwardZeroDist] using hb ⟨n, rfl⟩
    exact toForwardZeroDist_le_iff.mp hle
  calc d x (ofForwardZeroDist d b)
      ≤ d x (u n) + d (u n) (ofForwardZeroDist d b) :=
        IsT0QuasiMetric.triangle d x (u n) (ofForwardZeroDist d b)
    _ = d x (u n) := by rw [hun_b, add_zero]
    _ ≤ 0 + ε := by linarith

/-- If `toForwardZeroDist d ∘ u` is monotone and `u` converges to `x` in
`Metric.weakMetricTopology (Metric.symmetrizeDist d)`, then `toForwardZeroDist d x` is the least
upper bound of `Set.range (toForwardZeroDist d ∘ u)`. -/
theorem isLUB_of_tendsto_symmetrizeDist_of_monotone {d : X → X → ℝ} [hd : IsT0QuasiMetric d]
    {u : ℕ → X} {x : X} (hmono : Monotone fun n ↦ toForwardZeroDist d (u n))
    (htend : Filter.Tendsto u Filter.atTop
      (@nhds X (weakMetricTopology (symmetrizeDist d)) x)) :
    IsLUB (Set.range fun n ↦ toForwardZeroDist d (u n)) (toForwardZeroDist d x) := by
  have hsymm_tend : Filter.Tendsto (fun n ↦ symmetrizeDist d x (u n)) Filter.atTop (nhds 0) :=
    (tendsto_nhds_weakMetricTopology_iff (isQPSymm d)).mp htend
  obtain ⟨hfwd, hbwd⟩ := (tendsto_symmetrizeDist_zero_iff
    (IsT0QuasiMetric.isPremetric d)).mp hsymm_tend
  have htend_weak : Filter.Tendsto u Filter.atTop (@nhds X (weakMetricTopology d) x) :=
    (tendsto_nhds_weakMetricTopology_iff hd.isQuasiPseudometric).mpr hfwd
  refine isLUB_of_tendsto_weakMetricTopology_of_upperBounds ?_ htend_weak
  rintro _ ⟨n, rfl⟩
  rw [toForwardZeroDist_le_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (IsT0QuasiMetric.nonneg d (u n) x)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbwd ε hε
  let m := max n N
  have hnm : d (u n) (u m) = 0 := toForwardZeroDist_le_iff.mp (hmono (le_max_left n N))
  have hmx : d (u m) x < ε := by
    have hdist := hN m (le_max_right n N)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (IsT0QuasiMetric.nonneg d (u m) x)] at hdist
  calc d (u n) x
      ≤ d (u n) (u m) + d (u m) x := IsT0QuasiMetric.triangle d (u n) (u m) x
    _ = d (u m) x := by rw [hnm, zero_add]
    _ ≤ 0 + ε := by linarith

/-- **Künzi's Theorem**: every weightable, bicomplete $T_0$-quasi-metric space is left Smyth
complete. -/
theorem IsWeightable.isLeftSmythComplete_of_isBicomplete {d : X → X → ℝ} [IsT0QuasiMetric d]
    (hw : IsWeightable d) (hbi : IsBicomplete d) : IsLeftSmythComplete d := by
  obtain ⟨w, hw_nonneg, hw_eq⟩ := hw
  refine isLeftSmythComplete_iff.mpr fun u hu ↦ ?_
  let a : ℕ → ℝ := fun n ↦ w (u n)
  have ha_bddBelow : ∀ N : ℕ, BddBelow (Set.range fun k : ℕ ↦ a (N + k)) := fun N ↦
    ⟨0, Set.forall_mem_range.mpr fun k ↦ hw_nonneg (u (N + k))⟩
  let b : ℕ → ℝ := fun N ↦ ⨅ k : ℕ, a (N + k)
  have hb_mono : Monotone b := fun M N hMN ↦ le_ciInf fun k ↦
    (ciInf_le (ha_bddBelow M) ((N - M) + k)).trans_eq
      (by dsimp only [a]; rw [← add_assoc, Nat.add_sub_of_le hMN])
  have hb_bdd : BddAbove (Set.range b) := by
    obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
    refine ⟨a N₀ + 1, Set.forall_mem_range.mpr fun N ↦ ?_⟩
    let K := max N N₀
    have h1 : b N ≤ b K := hb_mono (le_max_left N N₀)
    have h2 : b K ≤ a K := by
      simpa only [b, add_zero] using ciInf_le (ha_bddBelow K) 0
    have h3 : a K ≤ a N₀ + 1 := by
      have hwK : a K - a N₀ = d (u N₀) (u K) - d (u K) (u N₀) := by
        dsimp only [a]; linarith [hw_eq (u N₀) (u K)]
      linarith [hN₀ le_rfl (le_max_right N N₀), IsT0QuasiMetric.nonneg d (u K) (u N₀)]
    linarith
  have hb_tend : Filter.Tendsto b Filter.atTop (nhds (⨆ N : ℕ, b N)) :=
    tendsto_atTop_ciSup hb_mono hb_bdd
  set L : ℝ := ⨆ N : ℕ, b N
  have ha_tend : Filter.Tendsto a Filter.atTop (nhds L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hb_tend (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hu (ε / 2) (half_pos hε)
    let N := max N₁ N₂
    have hbN_le : b N ≤ L := le_ciSup hb_bdd N
    have hk₀ : ∃ k₀ : ℕ, a (N + k₀) < L + ε / 2 := by
      by_contra! hge
      have hle : L + ε / 2 ≤ b N := le_ciInf hge
      linarith
    obtain ⟨k₀, hk₀⟩ := hk₀
    refine ⟨N + k₀, fun n hn ↦ ?_⟩
    have hn_upper : a n < L + ε := by
      have hdm : d (u (N + k₀)) (u n) < ε / 2 :=
        hN₂ ((le_max_right N₁ N₂).trans (Nat.le_add_right N k₀)) hn
      have hw_diff : a n - a (N + k₀) = d (u (N + k₀)) (u n) - d (u n) (u (N + k₀)) := by
        dsimp only [a]; linarith [hw_eq (u (N + k₀)) (u n)]
      linarith [IsT0QuasiMetric.nonneg d (u n) (u (N + k₀))]
    have hn_lower : L - ε < a n := by
      have hbn : L - ε / 2 < b n := by
        have hdist := hN₁ n ((le_max_left N₁ N₂).trans ((Nat.le_add_right N k₀).trans hn))
        rw [Real.dist_eq, abs_lt] at hdist
        linarith
      have hba : b n ≤ a n := by
        simpa only [b, add_zero] using ciInf_le (ha_bddBelow n) 0
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have ha_cauchy : CauchySeq a := ha_tend.cauchySeq
  have hsymm_cauchy : CauchySeq (fun n ↦ toSymm d (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hu (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp ha_cauchy (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hstep : ∀ ⦃i j : ℕ⦄, max N₁ N₂ ≤ i → i ≤ j →
        dist (toSymm d (u i)) (toSymm d (u j)) < ε := by
      intro i j hi hij
      rw [dist_toSymm, symmetrizeDist_apply]
      have hij_lt : d (u i) (u j) < ε / 2 := hN₁ ((le_max_left N₁ N₂).trans hi) hij
      have hw_lt : |a i - a j| < ε / 2 := by
        simpa only [Real.dist_eq] using
          hN₂ i ((le_max_right N₁ N₂).trans hi) j ((le_max_right N₁ N₂).trans (hi.trans hij))
      have hji_lt : d (u j) (u i) < ε := by
        have hweq : d (u j) (u i) = d (u i) (u j) + (a i - a j) := by
          dsimp only [a]; linarith [hw_eq (u i) (u j)]
        linarith [(abs_lt.mp hw_lt).2]
      exact max_lt (by linarith) hji_lt
    rcases le_total m n with hmn | hnm
    · exact hstep hm hmn
    · rw [dist_comm]; exact hstep hn hnm
  have _ : CompleteSpace (Symmetrized d) := hbi
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hsymm_cauchy
  refine ⟨ofSymm d p, (tendsto_nhds_weakMetricTopology_iff (isQPSymm d)).mpr ?_⟩
  have hp' : Filter.Tendsto (fun n ↦ dist (toSymm d (u n)) p) Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hp
  refine hp'.congr fun n ↦ ?_
  rw [← toSymm_ofSymm d p, dist_toSymm, symmetrizeDist_comm, ofSymm_toSymm]

/-- Every left Smyth complete $T_0$-quasi-metric space is specialization chain-complete. -/
theorem IsLeftSmythComplete.isSpecChainComplete {d : X → X → ℝ} [IsT0QuasiMetric d]
    (h : IsLeftSmythComplete d) : IsSpecChainComplete d :=
  ⟨fun u hu ↦ h.exists_tendsto_of_isLeftKCauchy u (isLeftKCauchy_of_monotone_forwardZeroDist hu)⟩

/-- If `QuasiUniformity.dualPremetric d` is right Smyth complete, then $d$ is specialization
chain-complete. -/
theorem IsRightSmythComplete.dual_isSpecChainComplete {d : X → X → ℝ} [IsT0QuasiMetric d]
    (h : IsRightSmythComplete (QuasiUniformity.dualPremetric d)) : IsSpecChainComplete d :=
  (isRightSmythComplete_iff_isLeftSmythComplete_dualPremetric.mp h).isSpecChainComplete

/-- Every weightable, bicomplete $T_0$-quasi-metric space is specialization chain-complete. -/
theorem IsWeightable.isSpecChainComplete_of_isBicomplete {d : X → X → ℝ} [IsT0QuasiMetric d]
    (hw : IsWeightable d) (hbi : IsBicomplete d) : IsSpecChainComplete d :=
  (hw.isLeftSmythComplete_of_isBicomplete hbi).isSpecChainComplete

/-- Every left Smyth complete $T_0$-quasi-metric space is bicomplete. -/
theorem IsLeftSmythComplete.isBicomplete {d : X → X → ℝ} [IsT0QuasiMetric d]
    (h : IsLeftSmythComplete d) : IsBicomplete d := by
  rw [isBicomplete_iff]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hleft : IsLeftKCauchy d (fun n ↦ ofSymm d (u n)) := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m n hm hmn ↦ ?_⟩
    have hdist : dist (u m) (u n) < ε := hN m hm n (hm.trans hmn)
    rw [dist_symmetrized_def] at hdist
    exact (le_symmetrizeDist_left d (ofSymm d (u m)) (ofSymm d (u n))).trans_lt hdist
  obtain ⟨x, hx⟩ := h.exists_tendsto_of_isLeftKCauchy (fun n ↦ ofSymm d (u n)) hleft
  refine ⟨toSymm d x, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h0 := (tendsto_nhds_weakMetricTopology_iff (isQPSymm d)).mp hx
  refine h0.congr fun n ↦ ?_
  rw [← toSymm_ofSymm d (u n), dist_toSymm, symmetrizeDist_comm, ofSymm_toSymm]

/-- Every right Smyth complete $T_0$-quasi-metric space is bicomplete. -/
theorem IsRightSmythComplete.isBicomplete {d : X → X → ℝ} [IsT0QuasiMetric d]
    (h : IsRightSmythComplete d) : IsBicomplete d :=
  isBicomplete_dualPremetric_iff.mp
    (isRightSmythComplete_iff_isLeftSmythComplete_dualPremetric.mp h).isBicomplete

/-- Every right Smyth complete space is right $K$-sequentially complete. -/
theorem IsRightSmythComplete.isRightKSequentiallyComplete {d : X → X → ℝ}
    (h : IsRightSmythComplete d) : IsRightKSequentiallyComplete d :=
  ⟨fun u hu ↦ let ⟨x, hx⟩ := h.exists_tendsto_of_isRightKCauchy u hu
    ⟨x, hx.mono_right (nhds_mono (weakMetricTopology_symmetrizeDist_le d))⟩⟩

/-- In a specialization chain-complete $T_0$-quasi-metric space, every monotone sequence in
`Metric.ForwardZeroDist d` admits a least upper bound. -/
theorem IsSpecChainComplete.exists_isLUB_of_monotone {d : X → X → ℝ} [IsT0QuasiMetric d]
    [IsSpecChainComplete d] {u : ℕ → ForwardZeroDist d} (hu : Monotone u) :
    ∃ sup : ForwardZeroDist d, IsLUB (Set.range u) sup := by
  let u' : ℕ → X := fun n ↦ ofForwardZeroDist d (u n)
  have hu' : Monotone fun n ↦ toForwardZeroDist d (u' n) := by
    simpa only [u', toForwardZeroDist_ofForwardZeroDist] using hu
  obtain ⟨x, hx⟩ := IsSpecChainComplete.exists_tendsto_of_monotone u' hu'
  refine ⟨toForwardZeroDist d x, ?_⟩
  simpa only [u', toForwardZeroDist_ofForwardZeroDist] using
    isLUB_of_tendsto_symmetrizeDist_of_monotone hu' hx

/-- Every specialization chain-complete $T_0$-quasi-metric space has a sequentially chain-complete
forward specialization poset `Metric.ForwardZeroDist d`. -/
instance instIsSeqChainCompleteForwardZeroDist (d : X → X → ℝ) [IsT0QuasiMetric d]
    [IsSpecChainComplete d] : Order.IsSeqChainComplete (ForwardZeroDist d) where
  exists_isLUB _ hu := IsSpecChainComplete.exists_isLUB_of_monotone hu

/-- Any countable specialization chain-complete $T_0$-quasi-metric space has a chain-complete
forward specialization poset `Metric.ForwardZeroDist d`. -/
instance instIsChainCompleteForwardZeroDist (d : X → X → ℝ) [IsT0QuasiMetric d]
    [Countable X] [IsSpecChainComplete d] : Order.IsChainComplete (ForwardZeroDist d) where
  exists_isLUB C hne hchain := by
    obtain ⟨c, hc_mono, hcC, hcof⟩ := Order.exists_monotone_cofinal_of_countable_directedOn
      hne hchain.directedOn (Set.to_countable C)
    obtain ⟨sup, hsup⟩ := IsSpecChainComplete.exists_isLUB_of_monotone hc_mono
    refine ⟨sup, fun x hx ↦ ?_, fun b hb ↦ hsup.2 ?_⟩
    · obtain ⟨n, hxn⟩ := hcof x hx
      exact hxn.trans (hsup.1 ⟨n, rfl⟩)
    · rintro _ ⟨n, rfl⟩
      exact hb (hcC n)

@[grind =]
theorem symmetrizeDist_restrictQuasiMetric (d : X → X → ℝ) (R : Set X) (x y : R) :
    symmetrizeDist (restrictQuasiMetric d R) x y = symmetrizeDist d x.val y.val := rfl

private theorem tendsto_restrict_symmetrizeDist_iff {d : X → X → ℝ} [IsT0QuasiMetric d]
    {R : Set X} {u : ℕ → R} {y : R} :
    Filter.Tendsto u Filter.atTop
        (@nhds R (weakMetricTopology (symmetrizeDist (restrictQuasiMetric d R))) y) ↔
      Filter.Tendsto (fun n ↦ (u n).val) Filter.atTop
        (@nhds X (weakMetricTopology (symmetrizeDist d)) y.val) :=
  (tendsto_nhds_weakMetricTopology_iff (isQPSymm (restrictQuasiMetric d R))).trans
    (tendsto_nhds_weakMetricTopology_iff (isQPSymm d)).symm

/-- Left Smyth completeness is inherited by subsets closed in
`Metric.weakMetricTopology (Metric.symmetrizeDist d)`. -/
theorem IsLeftSmythComplete.restrict {d : X → X → ℝ} [IsT0QuasiMetric d]
    (h : IsLeftSmythComplete d) {R : Set X}
    (hR : @IsClosed X (weakMetricTopology (symmetrizeDist d)) R) :
    IsLeftSmythComplete (restrictQuasiMetric d R) := by
  refine isLeftSmythComplete_iff.mpr fun u hu ↦ ?_
  have hu' : IsLeftKCauchy d (fun n ↦ (u n).val) := fun ε hε ↦ hu ε hε
  obtain ⟨x, hx⟩ := h.exists_tendsto_of_isLeftKCauchy (fun n ↦ (u n).val) hu'
  have hxR : x ∈ R := by
    let _ : TopologicalSpace X := weakMetricTopology (symmetrizeDist d)
    exact hR.mem_of_tendsto hx (Filter.Eventually.of_forall fun n ↦ (u n).property)
  exact ⟨⟨x, hxR⟩, tendsto_restrict_symmetrizeDist_iff.mpr hx⟩

/-- Right Smyth completeness is inherited by subsets closed in
`Metric.weakMetricTopology (Metric.symmetrizeDist d)`. -/
theorem IsRightSmythComplete.restrict {d : X → X → ℝ} [IsT0QuasiMetric d]
    (h : IsRightSmythComplete d) {R : Set X}
    (hR : @IsClosed X (weakMetricTopology (symmetrizeDist d)) R) :
    IsRightSmythComplete (restrictQuasiMetric d R) := by
  rw [isRightSmythComplete_iff_isLeftSmythComplete_dualPremetric]
  have hdual : IsLeftSmythComplete (QuasiUniformity.dualPremetric d) :=
    isRightSmythComplete_iff_isLeftSmythComplete_dualPremetric.mp h
  have hR' : @IsClosed X (weakMetricTopology (symmetrizeDist (QuasiUniformity.dualPremetric d)))
      R := (symmetrizeDist_dualPremetric d).symm ▸ hR
  exact hdual.restrict hR'

/-- Right $K$-sequential completeness is inherited by subsets closed in
`Metric.weakMetricTopology d`. -/
theorem IsRightKSequentiallyComplete.restrict {d : X → X → ℝ} [hd : IsT0QuasiMetric d]
    (h : IsRightKSequentiallyComplete d) {R : Set X}
    (hR : @IsClosed X (weakMetricTopology d) R) :
    IsRightKSequentiallyComplete (restrictQuasiMetric d R) := by
  refine isRightKSequentiallyComplete_iff.mpr fun u hu ↦ ?_
  have hu' : IsRightKCauchy d (fun n ↦ (u n).val) := fun ε hε ↦ hu ε hε
  obtain ⟨x, hx⟩ := h.exists_tendsto_of_isRightKCauchy (fun n ↦ (u n).val) hu'
  have hxR : x ∈ R := by
    let _ : TopologicalSpace X := weakMetricTopology d
    exact hR.mem_of_tendsto hx (Filter.Eventually.of_forall fun n ↦ (u n).property)
  have hsub_qp : QuasiUniformity.IsQuasiPseudometric (restrictQuasiMetric d R) :=
    (instIsT0QuasiMetricRestrictQuasiMetric R).isQuasiPseudometric
  exact ⟨⟨x, hxR⟩, (tendsto_nhds_weakMetricTopology_iff hsub_qp).mpr
    ((tendsto_nhds_weakMetricTopology_iff hd.isQuasiPseudometric).mp hx)⟩

/-- Specialization chain-completeness is inherited by subsets closed in
`Metric.weakMetricTopology (Metric.symmetrizeDist d)`. -/
theorem IsSpecChainComplete.restrict {d : X → X → ℝ} [IsT0QuasiMetric d]
    (h : IsSpecChainComplete d) {R : Set X}
    (hR : @IsClosed X (weakMetricTopology (symmetrizeDist d)) R) :
    IsSpecChainComplete (restrictQuasiMetric d R) := by
  refine isSpecChainComplete_iff.mpr fun u hu ↦ ?_
  have hu' : Monotone fun n ↦ toForwardZeroDist d (u n).val := fun m n hmn ↦
    toForwardZeroDist_le_iff.mpr (toForwardZeroDist_le_iff.mp (hu hmn))
  obtain ⟨x, hx⟩ := h.exists_tendsto_of_monotone (fun n ↦ (u n).val) hu'
  have hxR : x ∈ R := by
    let _ : TopologicalSpace X := weakMetricTopology (symmetrizeDist d)
    exact hR.mem_of_tendsto hx (Filter.Eventually.of_forall fun n ↦ (u n).property)
  exact ⟨⟨x, hxR⟩, tendsto_restrict_symmetrizeDist_iff.mpr hx⟩

end CompletenessHierarchy

/-! ### Continuity Bridges and Quasi-Contraction Fixed-Point Theorem -/

section ContinuityAndContractionBridges

variable {X : Type*}

/-- Shifting iterates by one step preserves convergence in `Metric.weakMetricTopology d` for any
$\tau_d$-continuous self-map $f : X \to X$. -/
theorem tendsto_iterate_succ_of_continuous_weakMetricTopology {d : X → X → ℝ}
    {f : X → X} (hf : @Continuous X X (weakMetricTopology d) (weakMetricTopology d) f)
    {x₀ x : X}
    (htend : Filter.Tendsto (fun n : ℕ ↦ f^[n] x₀) Filter.atTop
      (@nhds X (weakMetricTopology d) x)) :
    Filter.Tendsto (fun n : ℕ ↦ f^[n + 1] x₀) Filter.atTop
      (@nhds X (weakMetricTopology d) (f x)) := by
  let _ : TopologicalSpace X := weakMetricTopology d
  exact (hf.continuousAt.tendsto.comp htend).congr fun n ↦
    (Function.iterate_succ_apply' f n x₀).symm

/-- Every $\tau_d$-continuous self-map on a $T_0$-quasi-metric space is monotone with respect to
the forward specialization partial order `Metric.ForwardZeroDist d`. -/
theorem continuous_weakMetricTopology_monotone_forwardZeroDist {d : X → X → ℝ}
    [hd : IsT0QuasiMetric d] {f : X → X}
    (hf : @Continuous X X (weakMetricTopology d) (weakMetricTopology d) f) :
    Monotone (fun p : ForwardZeroDist d ↦ toForwardZeroDist d (f (ofForwardZeroDist d p))) := by
  let _ : TopologicalSpace X := weakMetricTopology d
  intro p q hpq
  change d (ofForwardZeroDist d p) (ofForwardZeroDist d q) = 0 at hpq
  dsimp only
  rw [toForwardZeroDist_le_iff]
  set x := ofForwardZeroDist d p
  set y := ofForwardZeroDist d q
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (IsT0QuasiMetric.nonneg d (f x) (f y))
  have hmem : QuasiUniformity.forwardOpenBall d (f x) ε ∈ nhds (f x) :=
    (mem_nhds_weakMetricTopology_iff hd.isQuasiPseudometric).mpr ⟨ε, hε, Set.Subset.rfl⟩
  have hpre : f ⁻¹' QuasiUniformity.forwardOpenBall d (f x) ε ∈ nhds x :=
    hf.continuousAt.preimage_mem_nhds hmem
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhds_weakMetricTopology_iff hd.isQuasiPseudometric).mp hpre
  have hy : y ∈ QuasiUniformity.forwardOpenBall d x δ := by
    rw [QuasiUniformity.mem_forwardOpenBall, hpq]
    exact hδ
  have hfy : d (f x) (f y) < ε := by
    simpa only [Set.mem_preimage, QuasiUniformity.mem_forwardOpenBall] using hsub hy
  linarith

/-- On a specialization chain-complete $T_0$-quasi-metric space, every $\tau_d$-continuous
self-map is sequentially order continuous on `Metric.ForwardZeroDist d`. -/
theorem isSeqOrderContinuous_of_continuous_weakMetricTopology {d : X → X → ℝ}
    [IsT0QuasiMetric d] [IsSpecChainComplete d] {f : X → X}
    (hf : @Continuous X X (weakMetricTopology d) (weakMetricTopology d) f) :
    Order.IsSeqOrderContinuous
      (fun p : ForwardZeroDist d ↦ toForwardZeroDist d (f (ofForwardZeroDist d p))) := by
  have hf_mono : Monotone
      (fun p : ForwardZeroDist d ↦ toForwardZeroDist d (f (ofForwardZeroDist d p))) :=
    continuous_weakMetricTopology_monotone_forwardZeroDist hf
  intro u p hu hlub
  let u' : ℕ → X := fun n ↦ ofForwardZeroDist d (u n)
  have hu' : Monotone fun n ↦ toForwardZeroDist d (u' n) := by
    simpa only [u', toForwardZeroDist_ofForwardZeroDist] using hu
  obtain ⟨x, hx_symm⟩ := IsSpecChainComplete.exists_tendsto_of_monotone u' hu'
  have hlub_x : IsLUB (Set.range u) (toForwardZeroDist d x) := by
    simpa only [u', toForwardZeroDist_ofForwardZeroDist] using
      isLUB_of_tendsto_symmetrizeDist_of_monotone hu' hx_symm
  have hp_eq : p = toForwardZeroDist d x := hlub.unique hlub_x
  have hx_weak : Filter.Tendsto u' Filter.atTop (@nhds X (weakMetricTopology d) x) :=
    hx_symm.mono_right (nhds_mono (weakMetricTopology_symmetrizeDist_le d))
  have hfx_weak : Filter.Tendsto (f ∘ u') Filter.atTop
      (@nhds X (weakMetricTopology d) (f x)) := by
    let _ : TopologicalSpace X := weakMetricTopology d
    exact hf.continuousAt.tendsto.comp hx_weak
  have hub_fx : toForwardZeroDist d (f x) ∈
      upperBounds (Set.range fun n ↦ toForwardZeroDist d ((f ∘ u') n)) := by
    rintro _ ⟨n, rfl⟩
    have hle : u n ≤ toForwardZeroDist d x := hlub_x.1 ⟨n, rfl⟩
    simpa only [Function.comp_apply, u', ofForwardZeroDist_toForwardZeroDist] using hf_mono hle
  have hlub_fx : IsLUB (Set.range fun n ↦ toForwardZeroDist d ((f ∘ u') n))
      (toForwardZeroDist d (f x)) :=
    isLUB_of_tendsto_weakMetricTopology_of_upperBounds hub_fx hfx_weak
  dsimp only
  rw [hp_eq, ofForwardZeroDist_toForwardZeroDist]
  exact hlub_fx

private theorem monotone_forwardZeroDist_of_contraction {d : X → X → ℝ} [IsT0QuasiMetric d]
    {c : ℝ} (hc : 0 ≤ c) {f : X → X} (hf : IsQuasiContractionWith d c f) :
    Monotone (fun p : ForwardZeroDist d ↦ toForwardZeroDist d (f (ofForwardZeroDist d p))) := by
  intro p q hpq
  rw [toForwardZeroDist_le_iff]
  have hpq' : d (ofForwardZeroDist d p) (ofForwardZeroDist d q) ≤ 0 := le_of_eq hpq
  have hmul : c * d (ofForwardZeroDist d p) (ofForwardZeroDist d q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc hpq'
  exact le_antisymm ((hf (ofForwardZeroDist d p) (ofForwardZeroDist d q)).trans hmul)
    (IsT0QuasiMetric.nonneg d (f (ofForwardZeroDist d p)) (f (ofForwardZeroDist d q)))

private theorem continuous_weakMetricTopology_of_contraction {d : X → X → ℝ}
    [hd : IsT0QuasiMetric d] {c : ℝ} (hc : 0 ≤ c) {f : X → X}
    (hf : IsQuasiContractionWith d c f) :
    @Continuous X X (weakMetricTopology d) (weakMetricTopology d) f := by
  let _ : TopologicalSpace X := weakMetricTopology d
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_nhds_weakMetricTopology_iff_forall_lt hd.isQuasiPseudometric]
  intro ε hε
  have hc1 : 0 < c + 1 := by linarith
  have hr : 0 < ε / (c + 1) := div_pos hε hc1
  have hmem : QuasiUniformity.forwardOpenBall d x (ε / (c + 1)) ∈ nhds x :=
    (mem_nhds_weakMetricTopology_iff hd.isQuasiPseudometric).mpr ⟨ε / (c + 1), hr, Set.Subset.rfl⟩
  refine Filter.mem_of_superset hmem fun y hy ↦ ?_
  rw [QuasiUniformity.mem_forwardOpenBall] at hy
  calc d (f x) (f y)
      ≤ c * d x y := hf x y
    _ ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left hy.le hc
    _ < (c + 1) * (ε / (c + 1)) := mul_lt_mul_of_pos_right (lt_add_one c) hr
    _ = ε := mul_div_cancel₀ ε hc1.ne'

private theorem le_of_le_apply_of_apply_le_contraction {d : X → X → ℝ} [IsT0QuasiMetric d]
    {c : ℝ} (hc : c < 1) {f : X → X} (hf : IsQuasiContractionWith d c f) {v w : X}
    (hv : toForwardZeroDist d v ≤ toForwardZeroDist d (f v))
    (hw : toForwardZeroDist d (f w) ≤ toForwardZeroDist d w) :
    toForwardZeroDist d v ≤ toForwardZeroDist d w := by
  rw [toForwardZeroDist_le_iff] at hv hw ⊢
  have htri : d v w ≤ d v (f v) + (d (f v) (f w) + d (f w) w) :=
    (IsT0QuasiMetric.triangle d v (f v) w).trans
      (add_le_add le_rfl (IsT0QuasiMetric.triangle d (f v) (f w) w))
  have hcon : d (f v) (f w) ≤ c * d v w := hf v w
  have hnn : 0 ≤ d v w := IsT0QuasiMetric.nonneg d v w
  have hmul : (1 - c) * d v w ≤ 0 := by linarith
  have hle : d v w ≤ 0 := le_of_not_gt fun hpos ↦ by linarith [hmul, mul_pos (sub_pos.mpr hc) hpos]
  exact le_antisymm hle hnn

/-- **Smyth-Complete Quasi-Contraction Fixed-Point Theorem**: on a specialization chain-complete
$T_0$-quasi-metric space, any $c$-quasi-contraction $f : X \to X$ ($0 \le c < 1$) admitting
$x_0 \in X$ with $x_0 \le_d f(x_0)$ has a unique fixed point $x_* \in X$, which is the
$\tau_{d^s}$-limit and `ForwardZeroDist d`-supremum of $(f^n(x_0))$ and satisfies $x_* \le_d w$ for
every $w \in X$ with $f(w) \le_d w$. -/
theorem IsQuasiContractionWith.existsUnique_fixedPoint_of_le_apply {d : X → X → ℝ}
    [IsT0QuasiMetric d] [IsSpecChainComplete d] {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) {f : X → X}
    (hf : IsQuasiContractionWith d c f) {x₀ : X}
    (hx₀ : toForwardZeroDist d x₀ ≤ toForwardZeroDist d (f x₀)) :
    ∃! x : X, f x = x ∧
      Filter.Tendsto (fun n : ℕ ↦ f^[n] x₀) Filter.atTop
        (@nhds X (weakMetricTopology (Metric.symmetrizeDist d)) x) ∧
      IsLUB (Set.range fun n : ℕ ↦ toForwardZeroDist d (f^[n] x₀)) (toForwardZeroDist d x) ∧
      ∀ w : X, toForwardZeroDist d (f w) ≤ toForwardZeroDist d w →
        toForwardZeroDist d x ≤ toForwardZeroDist d w := by
  have hmono_f := monotone_forwardZeroDist_of_contraction hc₀ hf
  have hmono : Monotone fun n : ℕ ↦ toForwardZeroDist d (f^[n] x₀) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    induction n with
    | zero => exact hx₀
    | succ k ih =>
      simpa only [Function.iterate_succ_apply', ofForwardZeroDist_toForwardZeroDist] using
        hmono_f ih
  obtain ⟨x, hx_symm⟩ := IsSpecChainComplete.exists_tendsto_of_monotone (fun n ↦ f^[n] x₀) hmono
  have hlub_x : IsLUB (Set.range fun n ↦ toForwardZeroDist d (f^[n] x₀))
      (toForwardZeroDist d x) :=
    isLUB_of_tendsto_symmetrizeDist_of_monotone hmono hx_symm
  have hx_weak : Filter.Tendsto (fun n : ℕ ↦ f^[n] x₀) Filter.atTop
      (@nhds X (weakMetricTopology d) x) :=
    hx_symm.mono_right (nhds_mono (weakMetricTopology_symmetrizeDist_le d))
  have hsucc_weak : Filter.Tendsto (fun n : ℕ ↦ f^[n + 1] x₀) Filter.atTop
      (@nhds X (weakMetricTopology d) (f x)) :=
    tendsto_iterate_succ_of_continuous_weakMetricTopology
      (continuous_weakMetricTopology_of_contraction hc₀ hf) hx_weak
  have hub_fx : toForwardZeroDist d (f x) ∈
      upperBounds (Set.range fun n : ℕ ↦ toForwardZeroDist d (f^[n + 1] x₀)) := by
    rintro _ ⟨n, rfl⟩
    simpa only [Function.iterate_succ_apply', ofForwardZeroDist_toForwardZeroDist] using
      hmono_f (hlub_x.1 ⟨n, rfl⟩)
  have hlub_fx_succ : IsLUB (Set.range fun n ↦ toForwardZeroDist d (f^[n + 1] x₀))
      (toForwardZeroDist d (f x)) :=
    isLUB_of_tendsto_weakMetricTopology_of_upperBounds hub_fx hsucc_weak
  have hlub_fx : IsLUB (Set.range fun n ↦ toForwardZeroDist d (f^[n] x₀))
      (toForwardZeroDist d (f x)) := by
    refine ⟨?_, fun b hb ↦ hlub_fx_succ.2 ?_⟩
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact hx₀.trans (hlub_fx_succ.1 ⟨0, rfl⟩)
      | succ k => exact hlub_fx_succ.1 ⟨k, rfl⟩
    · rintro _ ⟨n, rfl⟩
      exact hb ⟨n + 1, rfl⟩
  have hfx_eq : f x = x :=
    (toForwardZeroDist d).injective (hlub_fx.unique hlub_x)
  have hfx_le : toForwardZeroDist d x ≤ toForwardZeroDist d (f x) := by rw [hfx_eq]
  have hfx_ge : toForwardZeroDist d (f x) ≤ toForwardZeroDist d x := by rw [hfx_eq]
  have hmin : ∀ w : X, toForwardZeroDist d (f w) ≤ toForwardZeroDist d w →
      toForwardZeroDist d x ≤ toForwardZeroDist d w := fun w hw ↦
    le_of_le_apply_of_apply_le_contraction hc₁ hf hfx_le hw
  refine ⟨x, ⟨hfx_eq, hx_symm, hlub_x, hmin⟩, ?_⟩
  rintro y ⟨hfy_eq, _, _, _⟩
  have hfy_le : toForwardZeroDist d y ≤ toForwardZeroDist d (f y) := by rw [hfy_eq]
  have hfy_ge : toForwardZeroDist d (f y) ≤ toForwardZeroDist d y := by rw [hfy_eq]
  exact (toForwardZeroDist d).injective
    (le_antisymm (le_of_le_apply_of_apply_le_contraction hc₁ hf hfy_le hfx_ge) (hmin y hfy_ge))

end ContinuityAndContractionBridges

/-! ### Positive and Negative Completeness Witnesses -/

section Witnesses

private lemma inv_succ_antitone {m n : ℕ} (hmn : m ≤ n) :
    (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)

private lemma isWeightable_restrict_upperQuasiMetric_of_nonneg {A : Set ℝ}
    (hA : ∀ x ∈ A, (0 : ℝ) ≤ x) :
    IsWeightable (restrictQuasiMetric upperQuasiMetric A) := by
  refine isWeightable_iff.mpr ⟨fun x ↦ x.val, fun x ↦ hA x.val x.property, fun x y ↦ ?_⟩
  simp only [restrictQuasiMetric_apply, upperQuasiMetric_apply]
  rcases le_total x.val y.val with hxy | hyx
  · rw [max_eq_left (sub_nonneg.mpr hxy), max_eq_right (sub_nonpos.mpr hxy)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hyx), max_eq_left (sub_nonneg.mpr hyx)]
    ring

private lemma isBicomplete_restrict_upperQuasiMetric_of_isClosed {A : Set ℝ} (hA : IsClosed A) :
    IsBicomplete (restrictQuasiMetric upperQuasiMetric A) := by
  rw [isBicomplete_iff]
  have _ : CompleteSpace A := hA.completeSpace_coe
  let e : A ≃ᵢ Symmetrized (restrictQuasiMetric upperQuasiMetric A) :=
    { toEquiv := toSymm (restrictQuasiMetric upperQuasiMetric A)
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        change dist (toSymm (restrictQuasiMetric upperQuasiMetric A) a)
          (toSymm (restrictQuasiMetric upperQuasiMetric A) b) = dist a b
        rw [dist_toSymm, symmetrizeDist_restrictQuasiMetric,
          symmetrizeDist_upperQuasiMetric_eq_dist, Subtype.dist_eq] }
  exact e.completeSpace_iff.mp inferInstance

private noncomputable def invSuccIoiSeq : ℕ → Set.Ioi (0 : ℝ) :=
  fun n ↦ ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat⟩

private lemma isRightKCauchy_invSuccIoiSeq :
    IsRightKCauchy (restrictQuasiMetric lowerQuasiMetric (Set.Ioi (0 : ℝ))) invSuccIoiSeq :=
  fun _ hε ↦ ⟨0, fun _ _ _ hmn ↦ by
    rw [restrictQuasiMetric_apply, lowerQuasiMetric_apply, invSuccIoiSeq, invSuccIoiSeq,
      max_eq_right (sub_nonpos.mpr (inv_succ_antitone hmn))]
    exact hε⟩

/-- Every complete metric space $(X, \mathrm{dist})$ is left Smyth complete. -/
theorem isLeftSmythComplete_dist (X : Type*) [MetricSpace X] [CompleteSpace X] :
    IsLeftSmythComplete (dist : X → X → ℝ) := by
  refine isLeftSmythComplete_iff.mpr fun u hu ↦ ?_
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (isWeakCauchy_dist_iff_cauchySeq.mp hu)
  refine ⟨x, ?_⟩
  rw [symmetrizeDist_dist, weakMetricTopology_dist]
  exact hx

/-- Every complete metric space $(X, \mathrm{dist})$ is right Smyth complete. -/
theorem isRightSmythComplete_dist (X : Type*) [MetricSpace X] [CompleteSpace X] :
    IsRightSmythComplete (dist : X → X → ℝ) := by
  rw [isRightSmythComplete_iff_isLeftSmythComplete_dualPremetric]
  have hdual : QuasiUniformity.dualPremetric (dist : X → X → ℝ) = dist := by
    ext x y; exact dist_comm y x
  rw [hdual]
  exact isLeftSmythComplete_dist X

/-- Every complete metric space $(X, \mathrm{dist})$ is right $K$-sequentially complete. -/
theorem isRightKSequentiallyComplete_dist (X : Type*) [MetricSpace X] [CompleteSpace X] :
    IsRightKSequentiallyComplete (dist : X → X → ℝ) :=
  (isRightSmythComplete_dist X).isRightKSequentiallyComplete

/-- Every complete metric space $(X, \mathrm{dist})$ is specialization chain-complete. -/
theorem isSpecChainComplete_dist (X : Type*) [MetricSpace X] [CompleteSpace X] :
    IsSpecChainComplete (dist : X → X → ℝ) :=
  (isLeftSmythComplete_dist X).isSpecChainComplete

/-- Positive witness: `restrictQuasiMetric upperQuasiMetric (Set.Ici (0 : ℝ))` is weightable with
weight $w(s) = s \ge 0$. -/
theorem isWeightable_restrict_upperQuasiMetric_Ici :
    IsWeightable (restrictQuasiMetric upperQuasiMetric (Set.Ici (0 : ℝ))) :=
  isWeightable_restrict_upperQuasiMetric_of_nonneg fun _ hx ↦ hx

/-- Positive witness: `restrictQuasiMetric upperQuasiMetric (Set.Ici (0 : ℝ))` is bicomplete. -/
theorem isBicomplete_restrict_upperQuasiMetric_Ici :
    IsBicomplete (restrictQuasiMetric upperQuasiMetric (Set.Ici (0 : ℝ))) :=
  isBicomplete_restrict_upperQuasiMetric_of_isClosed isClosed_Ici

/-- Positive witness: `restrictQuasiMetric upperQuasiMetric (Set.Ici (0 : ℝ))` is left Smyth
complete. -/
theorem isLeftSmythComplete_restrict_upperQuasiMetric_Ici :
    IsLeftSmythComplete (restrictQuasiMetric upperQuasiMetric (Set.Ici (0 : ℝ))) :=
  isWeightable_restrict_upperQuasiMetric_Ici.isLeftSmythComplete_of_isBicomplete
    isBicomplete_restrict_upperQuasiMetric_Ici

/-- Positive witness: `restrictQuasiMetric upperQuasiMetric (Set.Ici (0 : ℝ))` is specialization
chain-complete. -/
theorem isSpecChainComplete_restrict_upperQuasiMetric_Ici :
    IsSpecChainComplete (restrictQuasiMetric upperQuasiMetric (Set.Ici (0 : ℝ))) :=
  isLeftSmythComplete_restrict_upperQuasiMetric_Ici.isSpecChainComplete

/-- Positive witness: `restrictQuasiMetric upperQuasiMetric (Set.Icc (0 : ℝ) 1)` is left Smyth
complete. -/
theorem isLeftSmythComplete_restrict_upperQuasiMetric_Icc :
    IsLeftSmythComplete (restrictQuasiMetric upperQuasiMetric (Set.Icc (0 : ℝ) 1)) :=
  (isWeightable_restrict_upperQuasiMetric_of_nonneg (A := Set.Icc (0 : ℝ) 1)
    fun _ hx ↦ hx.1).isLeftSmythComplete_of_isBicomplete
    (isBicomplete_restrict_upperQuasiMetric_of_isClosed isClosed_Icc)

/-- Positive witness: `restrictQuasiMetric upperQuasiMetric (Set.Icc (0 : ℝ) 1)` is specialization
chain-complete. -/
theorem isSpecChainComplete_restrict_upperQuasiMetric_Icc :
    IsSpecChainComplete (restrictQuasiMetric upperQuasiMetric (Set.Icc (0 : ℝ) 1)) :=
  isLeftSmythComplete_restrict_upperQuasiMetric_Icc.isSpecChainComplete

/-- Positive witness: `restrictQuasiMetric upperQuasiMetric (Set.Icc (0 : ℝ) 1)` is right Smyth
complete. -/
theorem isRightSmythComplete_restrict_upperQuasiMetric_Icc :
    IsRightSmythComplete (restrictQuasiMetric upperQuasiMetric (Set.Icc (0 : ℝ) 1)) := by
  rw [isRightSmythComplete_iff_isLeftSmythComplete_dualPremetric]
  have hw : IsWeightable
      (QuasiUniformity.dualPremetric
        (restrictQuasiMetric upperQuasiMetric (Set.Icc (0 : ℝ) 1))) := by
    refine isWeightable_iff.mpr ⟨fun x ↦ 1 -
        x.val, fun x ↦ sub_nonneg.mpr x.property.2, fun x y ↦ ?_⟩
    simp only [QuasiUniformity.dualPremetric_apply, restrictQuasiMetric_apply,
      upperQuasiMetric_apply]
    rcases le_total x.val y.val with hxy | hyx
    · rw [max_eq_right (sub_nonpos.mpr hxy), max_eq_left (sub_nonneg.mpr hxy)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hyx), max_eq_right (sub_nonpos.mpr hyx)]
      ring
  have hbi : IsBicomplete
      (QuasiUniformity.dualPremetric
        (restrictQuasiMetric upperQuasiMetric (Set.Icc (0 : ℝ) 1))) := by
    rw [isBicomplete_dualPremetric_iff]
    exact isLeftSmythComplete_restrict_upperQuasiMetric_Icc.isBicomplete
  exact hw.isLeftSmythComplete_of_isBicomplete hbi

/-- Negative witness: on all of $\mathbb{R}$, `upperQuasiMetric` fails to be specialization
chain-complete (witnessed by the $\le_u$-monotone sequence $u_n = -n$). -/
theorem not_isSpecChainComplete_upperQuasiMetric :
    ¬ IsSpecChainComplete upperQuasiMetric := by
  intro h
  let u : ℕ → ℝ := fun n ↦ -(n : ℝ)
  have hu : Monotone fun n ↦ toForwardZeroDist upperQuasiMetric (u n) := by
    intro m n hmn
    rw [toForwardZeroDist_le_iff, upperQuasiMetric_apply]
    dsimp only [u]
    exact max_eq_right (sub_nonpos.mpr (neg_le_neg (by exact_mod_cast hmn)))
  obtain ⟨x, hx⟩ := h.exists_tendsto_of_monotone u hu
  have h0 := (tendsto_nhds_weakMetricTopology_iff (isQPSymm upperQuasiMetric)).mp hx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt |x|
  let n := max N (k + 1)
  have hn := hN n (le_max_left N (k + 1))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (IsT0QuasiMetric.nonneg _ _ _),
    symmetrizeDist_upperQuasiMetric_eq_dist, Real.dist_eq] at hn
  have hkn : |x| + 1 ≤ (n : ℝ) := by
    have : (k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N (k + 1)
    linarith
  have hnx : x - u n < 1 := (abs_lt.mp hn).2
  have hux : u n = -(n : ℝ) := rfl
  linarith [hux, neg_abs_le x]

/-- Negative witness: on all of $\mathbb{R}$, `upperQuasiMetric` fails to be left Smyth complete. -/
theorem not_isLeftSmythComplete_upperQuasiMetric :
    ¬ IsLeftSmythComplete upperQuasiMetric :=
  fun h ↦ not_isSpecChainComplete_upperQuasiMetric h.isSpecChainComplete

/-- Negative witness: on all of $\mathbb{R}$, `upperQuasiMetric` fails to be weightable. -/
theorem not_isWeightable_upperQuasiMetric :
    ¬ IsWeightable upperQuasiMetric :=
  fun hw ↦ not_isLeftSmythComplete_upperQuasiMetric
    (hw.isLeftSmythComplete_of_isBicomplete isBicomplete_upperQuasiMetric)

/-- The open-ray restriction `restrictQuasiMetric upperQuasiMetric (Set.Ioi (0 : ℝ))` is
weightable (showing that bicompleteness cannot be dropped from Künzi's theorem). -/
theorem isWeightable_restrict_upperQuasiMetric_Ioi :
    IsWeightable (restrictQuasiMetric upperQuasiMetric (Set.Ioi (0 : ℝ))) :=
  isWeightable_restrict_upperQuasiMetric_of_nonneg fun _ hx ↦ hx.le

/-- Negative witness: `restrictQuasiMetric upperQuasiMetric (Set.Ioi (0 : ℝ))` is not
specialization chain-complete (witnessed by $u_n = 1 / (n + 1)$). -/
theorem not_isSpecChainComplete_restrict_upperQuasiMetric_Ioi :
    ¬ IsSpecChainComplete (restrictQuasiMetric upperQuasiMetric (Set.Ioi (0 : ℝ))) := by
  intro h
  have hu : Monotone fun n ↦
      toForwardZeroDist (restrictQuasiMetric upperQuasiMetric (Set.Ioi (0 : ℝ)))
        (invSuccIoiSeq n) := by
    intro m n hmn
    rw [toForwardZeroDist_le_iff, restrictQuasiMetric_apply, upperQuasiMetric_apply,
      invSuccIoiSeq, invSuccIoiSeq]
    exact max_eq_right (sub_nonpos.mpr (inv_succ_antitone hmn))
  obtain ⟨y, hy⟩ := h.exists_tendsto_of_monotone invSuccIoiSeq hu
  have h0 := (tendsto_nhds_weakMetricTopology_iff (isQPSymm _)).mp hy
  have hy_tend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) +
      1)) Filter.atTop (nhds y.val) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (IsT0QuasiMetric.nonneg _ _ _),
      symmetrizeDist_restrictQuasiMetric, symmetrizeDist_upperQuasiMetric_eq_dist,
      dist_comm] at hdist
    exact hdist
  have hy0 : y.val = 0 := tendsto_nhds_unique hy_tend tendsto_one_div_add_atTop_nhds_zero_nat
  exact y.property.ne' hy0

/-- Negative witness: `restrictQuasiMetric upperQuasiMetric (Set.Ioi (0 : ℝ))` is not left Smyth
complete. -/
theorem not_isLeftSmythComplete_restrict_upperQuasiMetric_Ioi :
    ¬ IsLeftSmythComplete (restrictQuasiMetric upperQuasiMetric (Set.Ioi (0 : ℝ))) :=
  fun h ↦ not_isSpecChainComplete_restrict_upperQuasiMetric_Ioi h.isSpecChainComplete

/-- Negative witness: `restrictQuasiMetric lowerQuasiMetric (Set.Ioi (0 : ℝ))` is not right Smyth
complete (witnessed by $u_n = 1 / (n + 1)$). -/
theorem not_isRightSmythComplete_restrict_lowerQuasiMetric_Ioi :
    ¬ IsRightSmythComplete (restrictQuasiMetric lowerQuasiMetric (Set.Ioi (0 : ℝ))) := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_tendsto_of_isRightKCauchy invSuccIoiSeq isRightKCauchy_invSuccIoiSeq
  have h0 := (tendsto_nhds_weakMetricTopology_iff (isQPSymm _)).mp hy
  have hy_tend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) +
      1)) Filter.atTop (nhds y.val) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (IsT0QuasiMetric.nonneg _ _ _),
      symmetrizeDist_restrictQuasiMetric, symmetrizeDist_lowerQuasiMetric_eq_dist,
      dist_comm] at hdist
    exact hdist
  have hy0 : y.val = 0 := tendsto_nhds_unique hy_tend tendsto_one_div_add_atTop_nhds_zero_nat
  exact y.property.ne' hy0

/-- Negative witness: `restrictQuasiMetric lowerQuasiMetric (Set.Ioi (0 : ℝ))` is not right
$K$-sequentially complete. -/
theorem not_isRightKSequentiallyComplete_restrict_lowerQuasiMetric_Ioi :
    ¬ IsRightKSequentiallyComplete (restrictQuasiMetric lowerQuasiMetric (Set.Ioi (0 : ℝ))) := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_tendsto_of_isRightKCauchy invSuccIoiSeq isRightKCauchy_invSuccIoiSeq
  have hsub_qp : QuasiUniformity.IsQuasiPseudometric
      (restrictQuasiMetric lowerQuasiMetric (Set.Ioi (0 : ℝ))) :=
    (instIsT0QuasiMetricRestrictQuasiMetric _).isQuasiPseudometric
  have hlt := (tendsto_nhds_weakMetricTopology_iff_forall_lt hsub_qp).mp hy (y.val / 2)
      (half_pos y.property)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlt
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos y.property)
  let n := max N k
  have hn : restrictQuasiMetric lowerQuasiMetric (Set.Ioi (0 : ℝ)) y (invSuccIoiSeq n) <
      y.val / 2 := hN n (le_max_left N k)
  rw [restrictQuasiMetric_apply, lowerQuasiMetric_apply, invSuccIoiSeq] at hn
  have hk_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((k : ℝ) + 1) :=
    inv_succ_antitone (le_max_right N k)
  linarith [le_max_left (y.val - (1 : ℝ) / ((n : ℝ) + 1)) 0]

end Witnesses

end PaperLib.Metric
