module

public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Basic
public import Mathlib.Topology.Defs.Sequences

import Mathlib.Tactic

/-!
# Hitzler–Seda Topology, Metrizability, Sequential Continuity, and Compactness

Building on `PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Basic`, this module develops the
Hitzler–Seda topology $\tau_\delta^{\mathrm{HS}}$ on a dislocated metric space $(X, \delta)$:

1. **Hitzler–Seda balls and topology**: `PaperLib.DislocatedMetric.hsBall`,
   `PaperLib.DislocatedMetric.hsTopology`, identification of positive-radius balls with open balls
   of the zero-diagonal metric `zeroDiagMetricSpace`
   (`PaperLib.DislocatedMetric.IsDislocatedMetric.hsBall_eq_ball_zeroDiagMetric`), identification
   of $\tau_\delta^{\mathrm{HS}}$ with the zero-diagonal metric topology
   (`PaperLib.DislocatedMetric.IsDislocatedMetric.hsTopology_eq_zeroDiagMetric`), metrizability
   and Hausdorff separation
   (`PaperLib.DislocatedMetric.IsDislocatedMetric.metrizableSpace_hsTopology`,
   `PaperLib.DislocatedMetric.IsDislocatedMetric.t2Space_hsTopology`), neighborhood
   characterization (`PaperLib.DislocatedMetric.IsDislocatedMetric.mem_nhds_hsTopology_iff`), and
   isolation of points with strictly positive self-distance
   (`PaperLib.DislocatedMetric.IsDislocatedMetric.hsBall_half_self_eq_singleton`,
   `PaperLib.DislocatedMetric.IsDislocatedMetric.isOpen_singleton_of_self_pos`).
2. **Sequential convergence dichotomy and sequential continuity**: characterization of sequential
   convergence in $\tau_\delta^{\mathrm{HS}}$ via $d_0$, via $0$-convergence or eventual
   constancy (`IsDislocatedMetric.tendsto_hsTopology_iff_convergesToZero_or_eventually_eq`),
   the $\delta(l, l) = 0$ and $\delta(l, l) > 0$ branches,
   `PaperLib.DislocatedMetric.IsSeqContinuous`, and equivalence of topological and sequential
   continuity
   (`PaperLib.DislocatedMetric.IsDislocatedMetric.continuous_hsTopology_iff_isSeqContinuous`).
3. **Boundedness, closedness, and compactness**: `PaperLib.DislocatedMetric.IsBoundedSet`,
   `PaperLib.DislocatedMetric.IsClosedSet`, `PaperLib.DislocatedMetric.IsCompactSet`,
   `PaperLib.DislocatedMetric.IsSeqCompactSet`, equivalence of $\delta$-boundedness with
   $d_0$-boundedness
   (`PaperLib.DislocatedMetric.IsDislocatedMetric.isBoundedSet_iff_isBounded_zeroDiagMetric`),
   closedness and boundedness of compact sets, Bolzano–Weierstrass equivalence
   (`PaperLib.DislocatedMetric.IsDislocatedMetric.isCompactSet_iff_isSeqCompactSet`), continuous
   and sequentially continuous image preservation, metric specializations, and concrete isolation
   witnesses on $(\mathbb{R}, \delta_{3/2})$.

## Main definitions

- `PaperLib.DislocatedMetric.hsBall`: Hitzler–Seda open balls $B_\delta^{\mathrm{HS}}(x, r)$.
- `PaperLib.DislocatedMetric.hsTopology`: the Hitzler–Seda topology $\tau_\delta^{\mathrm{HS}}$.
- `PaperLib.DislocatedMetric.IsSeqContinuous`: sequential continuity between Hitzler–Seda
  topologies.
- `PaperLib.DislocatedMetric.IsBoundedSet`, `PaperLib.DislocatedMetric.IsClosedSet`,
  `PaperLib.DislocatedMetric.IsCompactSet`, `PaperLib.DislocatedMetric.IsSeqCompactSet`:
  $\delta$-boundedness, closedness, compactness, and sequential compactness.

## Main results

All declarations reside in `namespace PaperLib.DislocatedMetric`:

- `PaperLib.DislocatedMetric.isOpen_hsTopology_iff`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.hsBall_eq_ball_zeroDiagMetric`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.hsTopology_eq_zeroDiagMetric`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isOpen_hsBall`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.mem_nhds_hsTopology_iff`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.metrizableSpace_hsTopology`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.t2Space_hsTopology`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.hsBall_half_self_eq_singleton`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isOpen_singleton_of_self_pos`,
  `PaperLib.DislocatedMetric.hsTopology_dist_eq`.
- `PaperLib.DislocatedMetric.IsDislocatedMetric.tendsto_hsTopology_iff_tendsto_zeroDiagDist`,
  `IsDislocatedMetric.tendsto_hsTopology_iff_convergesToZero_of_self_eq_zero`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.tendsto_hsTopology_iff_eventually_eq_of_self_pos`,
  `IsDislocatedMetric.tendsto_hsTopology_iff_convergesToZero_or_eventually_eq`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.continuous_hsTopology_iff_isSeqContinuous`.
- `PaperLib.DislocatedMetric.IsBoundedSet.subset`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isBoundedSet_singleton`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isBoundedSet_union`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isBoundedSet_iff_isBounded_zeroDiagMetric`,
  `PaperLib.DislocatedMetric.isBoundedSet_dist_iff`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isClosedSet_iff_seq`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isClosedSet_singleton`,
  `PaperLib.DislocatedMetric.IsClosedSet.union`, `PaperLib.DislocatedMetric.isClosedSet_dist_iff`,
  `PaperLib.DislocatedMetric.isCompactSet_singleton`,
  `PaperLib.DislocatedMetric.IsCompactSet.union`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isClosedSet_of_isCompactSet`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isBoundedSet_of_isCompactSet`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isCompactSet_iff_isSeqCompactSet`,
  `PaperLib.DislocatedMetric.IsCompactSet.image`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isCompactSet_image_of_isSeqContinuous`,
  `PaperLib.DislocatedMetric.isCompactSet_dist_iff`.

## References

* P. Hitzler and A. K. Seda, *Dislocated Topologies*, J. Electr. Eng. 51 (2000), 3–7.
* P. Hitzler and A. Seda, *Mathematical Aspects of Logic Programming Semantics*, CRC Press,
  Boca Raton, FL, 2011, ISBN:978-1-4398-2961-5.
* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics 6, Heldermann
  Verlag, Berlin, 1989, ISBN:3-88538-006-4.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  ISBN:0-13-181629-2.
* Talat Nazir, Sergei Silvestrov, *Generalized Iterated Function System and Common Attractors of
  Generalized Hutchinson Operators in Dislocated Metric Spaces*, arXiv:2306.00729 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.DislocatedMetric

/-! ### Hitzler–Seda Balls, Topology, Metrizability, and Isolated Points -/

section HitzlerSedaTopology

variable {X : Type*}

/-- The Hitzler–Seda ball
$B_\delta^{\mathrm{HS}}(x, r) = \{x\} \cup \{y \in X \mid \delta(x, y) < r\}$. -/
@[expose]
def hsBall (δ : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y | y = x ∨ δ x y < r}

/-- Definitional unfolding of `PaperLib.DislocatedMetric.hsBall`. -/
lemma hsBall_def (δ : X → X → ℝ) (x : X) (r : ℝ) :
    hsBall δ x r = {y | y = x ∨ δ x y < r} := rfl

/-- Membership criterion for `PaperLib.DislocatedMetric.hsBall`. -/
@[simp, grind =]
lemma mem_hsBall_iff {δ : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ hsBall δ x r ↔ y = x ∨ δ x y < r := Iff.rfl

/-- Every center lies in its Hitzler–Seda ball for every radius $r \in \mathbb{R}$. -/
theorem hsBall_mem_self (δ : X → X → ℝ) (x : X) (r : ℝ) : x ∈ hsBall δ x r :=
  Or.inl rfl

/-- Monotonicity of Hitzler–Seda balls with respect to the radius. -/
lemma hsBall_subset_hsBall {δ : X → X → ℝ} {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    hsBall δ x r₁ ⊆ hsBall δ x r₂ :=
  fun _ hy ↦ hy.elim Or.inl fun h ↦ Or.inr (lt_of_lt_of_le h hr)

/-- On an ordinary metric space, any positive-radius Hitzler–Seda ball for `dist` coincides with
`Metric.ball`. -/
theorem hsBall_dist_eq_of_pos [MetricSpace X] {x : X} {r : ℝ} (hr : 0 < r) :
    hsBall (dist : X → X → ℝ) x r = Metric.ball x r := by
  ext y
  rw [mem_hsBall_iff, Metric.mem_ball, dist_comm]
  constructor
  · rintro (rfl | h)
    · simpa using hr
    · exact h
  · intro h
    exact Or.inr h

/-- For $r > 0$, the Hitzler–Seda ball $B_\delta^{\mathrm{HS}}(x, r)$ equals the open ball
$B_{d_0}(x, r)$ of the zero-diagonal induced metric `zeroDiagMetricSpace`. -/
theorem IsDislocatedMetric.hsBall_eq_ball_zeroDiagMetric {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {x : X} {r : ℝ} (hr : 0 < r) :
    hsBall δ x r = @Metric.ball X hd.zeroDiagMetricSpace.toPseudoMetricSpace x r := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  ext y
  rw [mem_hsBall_iff, Metric.mem_ball, hd.zeroDiagMetricSpace_dist y x]
  by_cases hyx : y = x
  · subst hyx
    simpa [zeroDiagDist_self] using hr
  · rw [zeroDiagDist_of_ne hyx, hd.symm y x]
    exact ⟨fun h ↦ h.resolve_left hyx, Or.inr⟩

/-- The Hitzler–Seda topology $\tau_\delta^{\mathrm{HS}}$ on $X$: a subset $U \subseteq X$ is
open if every $x \in U$ admits $r > 0$ such that $B_\delta^{\mathrm{HS}}(x, r) \subseteq U$. -/
@[expose, instance_reducible]
def hsTopology (δ : X → X → ℝ) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r > 0, hsBall δ x r ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x ⟨hxU, hxV⟩
    rcases hU x hxU with ⟨r₁, hr₁, hsub₁⟩
    rcases hV x hxV with ⟨r₂, hr₂, hsub₂⟩
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, subset_inter
      ((hsBall_subset_hsBall (min_le_left _ _)).trans hsub₁)
      ((hsBall_subset_hsBall (min_le_right _ _)).trans hsub₂)⟩
  isOpen_sUnion := by
    intro S hS x ⟨U, hUS, hxU⟩
    rcases hS U hUS x hxU with ⟨r, hr, hsub⟩
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hUS)⟩

/-- Openness criterion in `PaperLib.DislocatedMetric.hsTopology`. -/
lemma isOpen_hsTopology_iff {δ : X → X → ℝ} {U : Set X} :
    @IsOpen X (hsTopology δ) U ↔ ∀ x ∈ U, ∃ r > 0, hsBall δ x r ⊆ U := Iff.rfl

/-- The Hitzler–Seda topology $\tau_\delta^{\mathrm{HS}}$ coincides identically with the metric
topology of the zero-diagonal induced metric `zeroDiagMetricSpace`. -/
theorem IsDislocatedMetric.hsTopology_eq_zeroDiagMetric {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) :
    hsTopology δ = hd.zeroDiagMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  ext U
  rw [isOpen_hsTopology_iff, Metric.isOpen_iff]
  refine forall₂_congr fun x _ ↦ exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  rw [hd.hsBall_eq_ball_zeroDiagMetric hr]

/-- On an ordinary metric space, `PaperLib.DislocatedMetric.hsTopology dist` agrees with the
underlying metric topology. -/
theorem hsTopology_dist_eq [MetricSpace X] :
    hsTopology (dist : X → X → ℝ) = (inferInstance : TopologicalSpace X) := by
  ext U
  rw [isOpen_hsTopology_iff, Metric.isOpen_iff]
  refine forall₂_congr fun x _ ↦ exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  rw [hsBall_dist_eq_of_pos hr]

/-- Every positive-radius Hitzler–Seda ball in a dislocated metric space is open in
`PaperLib.DislocatedMetric.hsTopology`. -/
theorem IsDislocatedMetric.isOpen_hsBall {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {x : X} {r : ℝ} (hr : 0 < r) : @IsOpen X (hsTopology δ) (hsBall δ x r) := by
  rw [hd.hsTopology_eq_zeroDiagMetric, hd.hsBall_eq_ball_zeroDiagMetric hr]
  exact @Metric.isOpen_ball X hd.zeroDiagMetricSpace.toPseudoMetricSpace x r

/-- Every positive-radius Hitzler–Seda ball centered at $x$ belongs to the neighborhood filter of
$x$ in `PaperLib.DislocatedMetric.hsTopology`. -/
theorem IsDislocatedMetric.hsBall_mem_nhds_hsTopology {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (x : X) {r : ℝ} (hr : 0 < r) :
    hsBall δ x r ∈ @nhds X (hsTopology δ) x := by
  let _ : TopologicalSpace X := hsTopology δ
  exact (hd.isOpen_hsBall hr).mem_nhds (hsBall_mem_self δ x r)

/-- Neighborhood filter characterization in `PaperLib.DislocatedMetric.hsTopology`: a set $U$ is
a neighborhood of $x$ if and only if it contains some positive-radius Hitzler–Seda ball centered
at $x$. -/
theorem IsDislocatedMetric.mem_nhds_hsTopology_iff {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {x : X} {U : Set X} :
    U ∈ @nhds X (hsTopology δ) x ↔ ∃ r > 0, hsBall δ x r ⊆ U := by
  let _ : TopologicalSpace X := hsTopology δ
  refine ⟨fun hU ↦ ?_,
    fun ⟨r, hr, hsub⟩ ↦ mem_of_superset (hd.hsBall_mem_nhds_hsTopology x hr) hsub⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
  rcases isOpen_hsTopology_iff.mp hVopen x hxV with ⟨r, hr, hball⟩
  exact ⟨r, hr, hball.trans hVU⟩

/-- The Hitzler–Seda topology of any dislocated metric is metrizable. -/
theorem IsDislocatedMetric.metrizableSpace_hsTopology {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) : @TopologicalSpace.MetrizableSpace X (hsTopology δ) := by
  rw [hd.hsTopology_eq_zeroDiagMetric]
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  have _ : TopologicalSpace.PseudoMetrizableSpace X := inferInstance
  exact TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace

/-- The Hitzler–Seda topology of any dislocated metric is Hausdorff (`T2Space`). -/
theorem IsDislocatedMetric.t2Space_hsTopology {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) :
    @T2Space X (hsTopology δ) := by
  let _ : TopologicalSpace X := hsTopology δ
  have _ : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace_hsTopology
  infer_instance

/-- The Hitzler–Seda ball of radius $\frac{1}{2}\delta(x, x)$ centered at $x$ in a dislocated
metric space is the singleton $\{x\}$. -/
theorem IsDislocatedMetric.hsBall_half_self_eq_singleton {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (x : X) :
    hsBall δ x (δ x x / 2) = {x} := by
  ext y
  rw [mem_hsBall_iff, mem_singleton_iff]
  refine ⟨fun hy ↦ hy.elim id fun hlt ↦ ?_, Or.inl⟩
  exfalso
  linarith [hd.self_le_two_mul x y]

/-- Every point $x$ of strictly positive self-distance $\delta(x, x) > 0$ is isolated in the
Hitzler–Seda topology: $\{x\}$ is open. -/
theorem IsDislocatedMetric.isOpen_singleton_of_self_pos {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {x : X} (hx : 0 < δ x x) :
    @IsOpen X (hsTopology δ) {x} := by
  rw [← hd.hsBall_half_self_eq_singleton x]
  exact hd.isOpen_hsBall (half_pos hx)

end HitzlerSedaTopology

/-! ### Sequential Convergence Dichotomy and Sequential Continuity -/

section ConvergenceAndContinuity

variable {X Y : Type*}

/-- Sequential convergence in `PaperLib.DislocatedMetric.hsTopology δ` is equivalent to
$d_0(x_n, l) \to 0$ for the zero-diagonal distance `zeroDiagDist δ`. -/
theorem IsDislocatedMetric.tendsto_hsTopology_iff_tendsto_zeroDiagDist {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {x : ℕ → X} {l : X} :
    @Tendsto ℕ X x atTop (@nhds X (hsTopology δ) l) ↔
      Tendsto (fun n ↦ zeroDiagDist δ (x n) l) atTop (nhds 0) := by
  rw [hd.hsTopology_eq_zeroDiagMetric]
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  simpa [hd.zeroDiagMetricSpace_dist] using tendsto_iff_dist_tendsto_zero (f := x) (x := atTop)

/-- At a point $l$ with $\delta(l, l) = 0$, sequential convergence in
`PaperLib.DislocatedMetric.hsTopology δ` coincides with $0$-convergence
`ConvergesToZero δ x l`. -/
theorem IsDislocatedMetric.tendsto_hsTopology_iff_convergesToZero_of_self_eq_zero
    {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) {x : ℕ → X} {l : X} (hll : δ l l = 0) :
    @Tendsto ℕ X x atTop (@nhds X (hsTopology δ) l) ↔ ConvergesToZero δ x l := by
  rw [hd.hsTopology_eq_zeroDiagMetric]
  exact ⟨fun h ↦ hd.convergesToZero_iff_tendsto_zeroDiagMetric.mpr ⟨h, hll⟩,
    fun h ↦ (hd.convergesToZero_iff_tendsto_zeroDiagMetric.mp h).1⟩

/-- At a point $l$ with $\delta(l, l) > 0$, a sequence converges to $l$ in
`PaperLib.DislocatedMetric.hsTopology δ` if and only if $x_n = l$ eventually. -/
theorem IsDislocatedMetric.tendsto_hsTopology_iff_eventually_eq_of_self_pos
    {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) {x : ℕ → X} {l : X} (hll : 0 < δ l l) :
    @Tendsto ℕ X x atTop (@nhds X (hsTopology δ) l) ↔ ∀ᶠ n in atTop, x n = l := by
  let _ : TopologicalSpace X := hsTopology δ
  constructor
  · intro hx
    have hmem : ({l} : Set X) ∈ nhds l := (hd.isOpen_singleton_of_self_pos hll).mem_nhds rfl
    simpa using hx hmem
  · intro hev
    exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)

/-- Sequential convergence dichotomy in `PaperLib.DislocatedMetric.hsTopology δ`: $(x_n)$
converges to $l$ if and only if either $(x_n)$ $0$-converges to $l$ or $x_n = l$ eventually. -/
theorem IsDislocatedMetric.tendsto_hsTopology_iff_convergesToZero_or_eventually_eq
    {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) {x : ℕ → X} {l : X} :
    @Tendsto ℕ X x atTop (@nhds X (hsTopology δ) l) ↔
      ConvergesToZero δ x l ∨ ∀ᶠ n in atTop, x n = l := by
  rcases (hd.nonneg l l).eq_or_lt with hll | hll
  · rw [hd.tendsto_hsTopology_iff_convergesToZero_of_self_eq_zero hll.symm]
    refine ⟨Or.inl, fun h ↦ h.elim id fun hev ↦ ?_⟩
    rw [convergesToZero_iff]
    refine tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ ?_)
    dsimp only
    rw [hn, ← hll]
  · rw [hd.tendsto_hsTopology_iff_eventually_eq_of_self_pos hll]
    refine ⟨Or.inr, fun h ↦ h.elim (fun hconv ↦ ?_) id⟩
    exfalso
    linarith [hd.self_eq_zero_of_convergesToZero hconv]

/-- A mapping $f : X \to Y$ is *sequentially continuous* with respect to $\tau_\delta^{\mathrm{HS}}$
and $\tau_{\delta'}^{\mathrm{HS}}$ if $x_n \to l$ in $\tau_\delta^{\mathrm{HS}}$ implies
$f(x_n) \to f(l)$ in $\tau_{\delta'}^{\mathrm{HS}}$. -/
@[expose]
def IsSeqContinuous (δ : X → X → ℝ) (δ' : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ (x : ℕ → X) (l : X),
    @Tendsto ℕ X x atTop (@nhds X (hsTopology δ) l) →
    @Tendsto ℕ Y (f ∘ x) atTop (@nhds Y (hsTopology δ') (f l))

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsSeqContinuous`. -/
lemma isSeqContinuous_def (δ : X → X → ℝ) (δ' : Y → Y → ℝ) (f : X → Y) :
    IsSeqContinuous δ δ' f =
      (∀ (x : ℕ → X) (l : X),
        @Tendsto ℕ X x atTop (@nhds X (hsTopology δ) l) →
        @Tendsto ℕ Y (f ∘ x) atTop (@nhds Y (hsTopology δ') (f l))) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsSeqContinuous`. -/
@[grind =]
lemma isSeqContinuous_iff {δ : X → X → ℝ} {δ' : Y → Y → ℝ} {f : X → Y} :
    IsSeqContinuous δ δ' f ↔
      ∀ (x : ℕ → X) (l : X),
        @Tendsto ℕ X x atTop (@nhds X (hsTopology δ) l) →
        @Tendsto ℕ Y (f ∘ x) atTop (@nhds Y (hsTopology δ') (f l)) := Iff.rfl

/-- On metric spaces, `PaperLib.DislocatedMetric.IsSeqContinuous dist dist` coincides with
`SeqContinuous`. -/
theorem isSeqContinuous_dist_iff [MetricSpace X] [MetricSpace Y] {f : X → Y} :
    IsSeqContinuous (dist : X → X → ℝ) (dist : Y → Y → ℝ) f ↔ SeqContinuous f := by
  rw [isSeqContinuous_iff, hsTopology_dist_eq (X := X), hsTopology_dist_eq (X := Y)]
  exact ⟨fun h _ _ hx ↦ h _ _ hx, fun h _ _ hx ↦ h hx⟩

/-- Between $(X, \tau_\delta^{\mathrm{HS}})$ (for a dislocated metric $\delta$) and
$(Y, \tau_{\delta'}^{\mathrm{HS}})$, topological continuity coincides with sequential
continuity. -/
theorem IsDislocatedMetric.continuous_hsTopology_iff_isSeqContinuous
    {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) {δ' : Y → Y → ℝ} {f : X → Y} :
    @Continuous X Y (hsTopology δ) (hsTopology δ') f ↔ IsSeqContinuous δ δ' f := by
  let _ : TopologicalSpace X := hsTopology δ
  let _ : TopologicalSpace Y := hsTopology δ'
  have _ : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace_hsTopology
  rw [continuous_iff_seqContinuous]
  exact ⟨fun h _ _ hx ↦ h hx, fun h _ _ hx ↦ h _ _ hx⟩

end ConvergenceAndContinuity

/-! ### Boundedness, Closedness, and Compactness -/

section BoundednessClosednessCompactness

variable {X Y : Type*}

/-- A subset $A \subseteq X$ is *$\delta$-bounded* if there exists $M \ge 0$ such that
$\delta(x, y) \le M$ for all $x, y \in A$. -/
@[expose]
def IsBoundedSet (δ : X → X → ℝ) (A : Set X) : Prop :=
  ∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, δ x y ≤ M

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsBoundedSet`. -/
lemma isBoundedSet_def (δ : X → X → ℝ) (A : Set X) :
    IsBoundedSet δ A = (∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, δ x y ≤ M) := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsBoundedSet`. -/
@[grind =]
lemma isBoundedSet_iff {δ : X → X → ℝ} {A : Set X} :
    IsBoundedSet δ A ↔ ∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, δ x y ≤ M := Iff.rfl

/-- The empty set is $\delta$-bounded. -/
theorem isBoundedSet_empty (δ : X → X → ℝ) : IsBoundedSet δ (∅ : Set X) :=
  ⟨0, le_rfl, fun _ hx ↦ False.elim hx⟩

/-- Every subset of a $\delta$-bounded set is $\delta$-bounded. -/
theorem IsBoundedSet.subset {δ : X → X → ℝ} {A B : Set X} (hB : IsBoundedSet δ B)
    (hAB : A ⊆ B) : IsBoundedSet δ A := by
  rcases hB with ⟨M, hM0, hM⟩
  exact ⟨M, hM0, fun x hx y hy ↦ hM x (hAB hx) y (hAB hy)⟩

/-- Every singleton in a dislocated metric space is $\delta$-bounded. -/
theorem IsDislocatedMetric.isBoundedSet_singleton {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (x : X) : IsBoundedSet δ ({x} : Set X) := by
  refine ⟨δ x x, hd.nonneg x x, fun a ha b hb ↦ ?_⟩
  rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]

/-- The union of two $\delta$-bounded subsets of a dislocated metric space is
$\delta$-bounded. -/
theorem IsDislocatedMetric.isBoundedSet_union {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B : Set X} (hA : IsBoundedSet δ A) (hB : IsBoundedSet δ B) :
    IsBoundedSet δ (A ∪ B) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simpa using hB
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simpa using hA
  rcases hA with ⟨M₁, hM₁0, hM₁⟩
  rcases hB with ⟨M₂, hM₂0, hM₂⟩
  refine ⟨M₁ + M₂ + δ a₀ b₀, add_nonneg (add_nonneg hM₁0 hM₂0) (hd.nonneg a₀ b₀), ?_⟩
  intro x hx y hy
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · linarith [hM₁ x hxA y hyA, hd.nonneg a₀ b₀]
  · linarith [hd.triangle x a₀ y, hd.triangle a₀ b₀ y, hM₁ x hxA a₀ ha₀, hM₂ b₀ hb₀ y hyB]
  · rw [hd.symm x y]
    linarith [hd.triangle y a₀ x, hd.triangle a₀ b₀ x, hM₁ y hyA a₀ ha₀, hM₂ b₀ hb₀ x hxB]
  · linarith [hM₂ x hxB y hyB, hd.nonneg a₀ b₀]

/-- A subset $A \subseteq X$ is $\delta$-bounded if and only if it is bounded in the
zero-diagonal induced metric space `zeroDiagMetricSpace`. -/
theorem IsDislocatedMetric.isBoundedSet_iff_isBounded_zeroDiagMetric {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A : Set X} :
    IsBoundedSet δ A ↔
      @Bornology.IsBounded X hd.zeroDiagMetricSpace.toPseudoMetricSpace.toBornology A := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  rw [Metric.isBounded_iff, isBoundedSet_iff]
  constructor
  · rintro ⟨M, _, hM⟩
    refine ⟨M, fun x hx y hy ↦ ?_⟩
    rw [hd.zeroDiagMetricSpace_dist]
    exact (hd.zeroDiagDist_le x y).trans (hM x hx y hy)
  · rintro ⟨C, hC⟩
    rcases A.subsingleton_or_nontrivial with hsub | ⟨a, ha, b, hb, hab⟩
    · rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · exact ⟨0, le_rfl, fun _ hx ↦ False.elim hx⟩
      · refine ⟨δ x₀ x₀, hd.nonneg x₀ x₀, fun x hx y hy ↦ ?_⟩
        rw [hsub hx hx₀, hsub hy hx₀]
    · have hC0 : 0 ≤ C :=
        (hd.zeroDiagDist_nonneg a b).trans (by simpa [hd.zeroDiagMetricSpace_dist] using hC ha hb)
      refine ⟨2 * C, by linarith, fun x hx y hy ↦ ?_⟩
      by_cases hxy : x = y
      · subst hxy
        have hex : ∃ z ∈ A, z ≠ x := by
          by_cases hxa : x = a
          · exact ⟨b, hb, fun h ↦ hab (hxa.symm.trans h.symm)⟩
          · exact ⟨a, ha, fun h ↦ hxa h.symm⟩
        rcases hex with ⟨z, hz, hzx⟩
        have hdist : zeroDiagDist δ x z ≤ C := by
          simpa [hd.zeroDiagMetricSpace_dist] using hC hx hz
        have hself := hd.self_le_two_mul x z
        rw [← zeroDiagDist_of_ne (δ := δ) hzx.symm] at hself
        linarith
      · have hdist : zeroDiagDist δ x y ≤ C := by
          simpa [hd.zeroDiagMetricSpace_dist] using hC hx hy
        rw [zeroDiagDist_of_ne hxy] at hdist
        linarith

/-- On a metric space, `PaperLib.DislocatedMetric.IsBoundedSet dist` agrees with
`Bornology.IsBounded`. -/
theorem isBoundedSet_dist_iff [MetricSpace X] {A : Set X} :
    IsBoundedSet (dist : X → X → ℝ) A ↔ Bornology.IsBounded A := by
  rw [Metric.isBounded_iff, isBoundedSet_iff]
  exact ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩,
    fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right C 0, fun x hx y hy ↦ (hC hx hy).trans (le_max_left C 0)⟩⟩

/-- A subset $A \subseteq X$ is *closed* in $(X, \delta)$ if it is closed in
`PaperLib.DislocatedMetric.hsTopology δ`. -/
@[expose]
def IsClosedSet (δ : X → X → ℝ) (A : Set X) : Prop :=
  @IsClosed X (hsTopology δ) A

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsClosedSet`. -/
lemma isClosedSet_def (δ : X → X → ℝ) (A : Set X) :
    IsClosedSet δ A = @IsClosed X (hsTopology δ) A := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsClosedSet`. -/
@[grind =]
lemma isClosedSet_iff {δ : X → X → ℝ} {A : Set X} :
    IsClosedSet δ A ↔ @IsClosed X (hsTopology δ) A := Iff.rfl

/-- Sequential characterization of `PaperLib.DislocatedMetric.IsClosedSet`: in a dislocated metric
space, a set is closed in $\tau_\delta^{\mathrm{HS}}$ if and only if it is closed under sequential
limits in $\tau_\delta^{\mathrm{HS}}$. -/
theorem IsDislocatedMetric.isClosedSet_iff_seq {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A : Set X} :
    IsClosedSet δ A ↔
      ∀ (x : ℕ → X) (l : X), (∀ n, x n ∈ A) →
        @Tendsto ℕ X x atTop (@nhds X (hsTopology δ) l) → l ∈ A := by
  let _ : TopologicalSpace X := hsTopology δ
  have _ : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace_hsTopology
  rw [isClosedSet_iff, ← isSeqClosed_iff_isClosed]
  exact ⟨fun h _ _ hx hl ↦ h hx hl, fun h _ _ hx hl ↦ h _ _ hx hl⟩

/-- Every singleton in a dislocated metric space is closed in
`PaperLib.DislocatedMetric.hsTopology`. -/
theorem IsDislocatedMetric.isClosedSet_singleton {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (x : X) : IsClosedSet δ ({x} : Set X) := by
  let _ : TopologicalSpace X := hsTopology δ
  have _ : T2Space X := hd.t2Space_hsTopology
  exact isClosed_singleton

/-- The union of two closed subsets in `PaperLib.DislocatedMetric.hsTopology` is closed. -/
theorem IsClosedSet.union {δ : X → X → ℝ} {A B : Set X} (hA : IsClosedSet δ A)
    (hB : IsClosedSet δ B) : IsClosedSet δ (A ∪ B) := by
  let _ : TopologicalSpace X := hsTopology δ
  exact _root_.IsClosed.union hA hB

/-- On a metric space, `PaperLib.DislocatedMetric.IsClosedSet dist` agrees with `IsClosed`. -/
theorem isClosedSet_dist_iff [MetricSpace X] {A : Set X} :
    IsClosedSet (dist : X → X → ℝ) A ↔ IsClosed A := by
  rw [isClosedSet_iff, hsTopology_dist_eq]

/-- A subset $K \subseteq X$ is *compact* in $(X, \delta)$ if it is compact in
`PaperLib.DislocatedMetric.hsTopology δ`. -/
@[expose]
def IsCompactSet (δ : X → X → ℝ) (K : Set X) : Prop :=
  @IsCompact X (hsTopology δ) K

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsCompactSet`. -/
lemma isCompactSet_def (δ : X → X → ℝ) (K : Set X) :
    IsCompactSet δ K = @IsCompact X (hsTopology δ) K := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsCompactSet`. -/
@[grind =]
lemma isCompactSet_iff {δ : X → X → ℝ} {K : Set X} :
    IsCompactSet δ K ↔ @IsCompact X (hsTopology δ) K := Iff.rfl

/-- A subset $K \subseteq X$ is *sequentially compact* in $(X, \delta)$ if it is sequentially
compact in `PaperLib.DislocatedMetric.hsTopology δ`. -/
@[expose]
def IsSeqCompactSet (δ : X → X → ℝ) (K : Set X) : Prop :=
  @IsSeqCompact X (hsTopology δ) K

/-- Definitional unfolding of `PaperLib.DislocatedMetric.IsSeqCompactSet`. -/
lemma isSeqCompactSet_def (δ : X → X → ℝ) (K : Set X) :
    IsSeqCompactSet δ K = @IsSeqCompact X (hsTopology δ) K := rfl

/-- Unfolding characterization of `PaperLib.DislocatedMetric.IsSeqCompactSet`. -/
@[grind =]
lemma isSeqCompactSet_iff {δ : X → X → ℝ} {K : Set X} :
    IsSeqCompactSet δ K ↔ @IsSeqCompact X (hsTopology δ) K := Iff.rfl

/-- Every singleton is compact in `PaperLib.DislocatedMetric.hsTopology`. -/
theorem isCompactSet_singleton (δ : X → X → ℝ) (x : X) : IsCompactSet δ ({x} : Set X) :=
  @isCompact_singleton X (hsTopology δ) x

/-- The union of two compact subsets in `PaperLib.DislocatedMetric.hsTopology` is compact. -/
theorem IsCompactSet.union {δ : X → X → ℝ} {K₁ K₂ : Set X} (hK₁ : IsCompactSet δ K₁)
    (hK₂ : IsCompactSet δ K₂) : IsCompactSet δ (K₁ ∪ K₂) := by
  let _ : TopologicalSpace X := hsTopology δ
  exact _root_.IsCompact.union hK₁ hK₂

/-- Every compact subset of a dislocated metric space is closed in
`PaperLib.DislocatedMetric.hsTopology`. -/
theorem IsDislocatedMetric.isClosedSet_of_isCompactSet {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {K : Set X} (hK : IsCompactSet δ K) : IsClosedSet δ K := by
  let _ : TopologicalSpace X := hsTopology δ
  have _ : T2Space X := hd.t2Space_hsTopology
  exact hK.isClosed

/-- Every compact subset of a dislocated metric space is $\delta$-bounded. -/
theorem IsDislocatedMetric.isBoundedSet_of_isCompactSet {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {K : Set X} (hK : IsCompactSet δ K) : IsBoundedSet δ K := by
  rw [hd.isBoundedSet_iff_isBounded_zeroDiagMetric]
  rw [isCompactSet_iff, hd.hsTopology_eq_zeroDiagMetric] at hK
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  exact hK.isBounded

/-- Bolzano–Weierstrass equivalence: in a dislocated metric space, a subset is compact in
`PaperLib.DislocatedMetric.hsTopology` if and only if it is sequentially compact. -/
theorem IsDislocatedMetric.isCompactSet_iff_isSeqCompactSet {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {K : Set X} :
    IsCompactSet δ K ↔ IsSeqCompactSet δ K := by
  rw [isCompactSet_iff, isSeqCompactSet_iff, hd.hsTopology_eq_zeroDiagMetric]
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  exact isCompact_iff_isSeqCompact

/-- The image of a compact subset under a continuous mapping between Hitzler–Seda topologies is
compact. -/
theorem IsCompactSet.image {δ : X → X → ℝ} {δ' : Y → Y → ℝ} {f : X → Y}
    (hf : @Continuous X Y (hsTopology δ) (hsTopology δ') f) {K : Set X}
    (hK : IsCompactSet δ K) : IsCompactSet δ' (f '' K) := by
  let _ : TopologicalSpace X := hsTopology δ
  let _ : TopologicalSpace Y := hsTopology δ'
  exact _root_.IsCompact.image hK hf

/-- For a dislocated metric $\delta$ on $X$ and any function $\delta' : Y \times Y \to \mathbb{R}$,
the image of a compact subset under a sequentially continuous mapping $f : X \to Y$ is compact in
$\tau_{\delta'}^{\mathrm{HS}}$. -/
theorem IsDislocatedMetric.isCompactSet_image_of_isSeqContinuous {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {δ' : Y → Y → ℝ} {f : X → Y} (hf : IsSeqContinuous δ δ' f)
    {K : Set X} (hK : IsCompactSet δ K) : IsCompactSet δ' (f '' K) :=
  hK.image (hd.continuous_hsTopology_iff_isSeqContinuous.mpr hf)

/-- On a metric space, `PaperLib.DislocatedMetric.IsCompactSet dist` agrees with `IsCompact`. -/
theorem isCompactSet_dist_iff [MetricSpace X] {K : Set X} :
    IsCompactSet (dist : X → X → ℝ) K ↔ IsCompact K := by
  rw [isCompactSet_iff, hsTopology_dist_eq]

/-- On a metric space, `PaperLib.DislocatedMetric.IsSeqCompactSet dist` agrees with
`IsSeqCompact`. -/
theorem isSeqCompactSet_dist_iff [MetricSpace X] {K : Set X} :
    IsSeqCompactSet (dist : X → X → ℝ) K ↔ IsSeqCompact K := by
  rw [isSeqCompactSet_iff, hsTopology_dist_eq]

end BoundednessClosednessCompactness

/-! ### Concrete Topological Witnesses on $(\mathbb{R}, \delta_{3/2})$ -/

/-- The singleton $\{1\}$ is open in `PaperLib.DislocatedMetric.hsTopology skewThreeHalvesDist`
since $\delta_{3/2}(1, 1) = 3/2 > 0$. -/
theorem isOpen_singleton_one_skewThreeHalvesDist :
    @IsOpen ℝ (hsTopology skewThreeHalvesDist) {1} :=
  isDislocatedMetric_skewThreeHalvesDist.isOpen_singleton_of_self_pos (by
    norm_num [skewThreeHalvesDist_self])

/-- The singleton $\{0\}$ is not open in
`PaperLib.DislocatedMetric.hsTopology skewThreeHalvesDist` since $\delta_{3/2}(0, 0) = 0$. -/
theorem not_isOpen_singleton_zero_skewThreeHalvesDist :
    ¬ @IsOpen ℝ (hsTopology skewThreeHalvesDist) {0} := by
  rw [isOpen_hsTopology_iff]
  intro h
  rcases h 0 rfl with ⟨r, hr, hsub⟩
  let y : ℝ := min (r / 2) 1
  have hy_pos : 0 < y := lt_min (half_pos hr) zero_lt_one
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hy_ball : y ∈ hsBall skewThreeHalvesDist 0 r := by
    refine Or.inr ?_
    rw [skewThreeHalvesDist_of_ne hy_ne.symm, abs_zero, zero_add, abs_of_pos hy_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  exact hy_ne (mem_singleton_iff.mp (hsub hy_ball))

end PaperLib.DislocatedMetric
