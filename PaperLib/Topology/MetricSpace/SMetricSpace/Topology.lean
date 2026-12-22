module

public import PaperLib.Topology.MetricSpace.SMetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Tactic

/-!
# Open Balls, Induced Topology, Convergence, and Completeness in $S$-Metric Spaces

Building on `PaperLib.Topology.MetricSpace.SMetricSpace.Basic`, this module develops the
ball-generated topology $\tau_S$, boundedness, sequential convergence, Cauchyness, completeness,
limit points, and diameters for Sedghi–Shobe–Aliouche $S$-metric spaces $(X, S)$:

1. **Open/closed $S$-balls and induced topology**: `PaperLib.SMetric.sBall`,
   `PaperLib.SMetric.sClosedBall`, `PaperLib.SMetric.IsOpenSet`,
   `PaperLib.SMetric.inducedTopology`, `PaperLib.SMetric.inducedTopology_eq_bMetric`, openness of
   $S$-balls (`PaperLib.SMetric.IsSMetric.isOpen_sBall`), Hausdorff separation
   (`PaperLib.SMetric.IsSMetric.t2Space_inducedTopology`), and first-countability
   (`PaperLib.SMetric.IsSMetric.hasBasis_nhds_sBall`,
   `PaperLib.SMetric.IsSMetric.firstCountableTopology_inducedTopology`).
2. **Boundedness, diameters, convergence, Cauchyness, and completeness**:
   `PaperLib.SMetric.IsSBounded`, `PaperLib.SMetric.sEDiam`, `PaperLib.SMetric.sDiam`,
   `PaperLib.SMetric.ConvergesTo`, `PaperLib.SMetric.IsCauchySeq`,
   `PaperLib.SMetric.IsBoundedSeq`, `PaperLib.SMetric.IsComplete`,
   `PaperLib.SMetric.IsLimitPoint`, bridges to `BMetric` and topological convergence, limit
   uniqueness, Cauchy and boundedness properties, and limit-point, closure, and closedness
   characterizations.
3. **Metric-sum bridges and real examples**: agreement of balls, topology, boundedness,
   diameters, convergence, Cauchyness, and completeness for
   `PaperLib.SMetric.fromMetricSum dist` with the base metric space, completeness of
   $(\mathbb{R}, S_{\mathbb{R}})$, non-Cauchyness of $x_n = n$, and incompleteness of
   $(0, \infty)$.

## Main definitions

- `PaperLib.SMetric.sBall`, `PaperLib.SMetric.sClosedBall`: open and closed $S$-balls.
- `PaperLib.SMetric.IsOpenSet`, `PaperLib.SMetric.inducedTopology`: ball-generated openness and
  induced topology $\tau_S$.
- `PaperLib.SMetric.IsSBounded`, `PaperLib.SMetric.sEDiam`, `PaperLib.SMetric.sDiam`:
  $S$-boundedness and extended and real $S$-diameters.
- `PaperLib.SMetric.ConvergesTo`, `PaperLib.SMetric.IsCauchySeq`,
  `PaperLib.SMetric.IsBoundedSeq`, `PaperLib.SMetric.IsComplete`: sequential convergence,
  Cauchyness, boundedness, and completeness.
- `PaperLib.SMetric.IsLimitPoint`: limit points with respect to $S$.

## Main results

- `PaperLib.SMetric.inducedTopology_eq_bMetric`, `PaperLib.SMetric.IsSMetric.isOpen_sBall`,
  `PaperLib.SMetric.IsSMetric.t2Space_inducedTopology`,
  `PaperLib.SMetric.IsSMetric.hasBasis_nhds_sBall`,
  `PaperLib.SMetric.IsSMetric.firstCountableTopology_inducedTopology`.
- `PaperLib.SMetric.IsSMetric.convergesTo_iff_tendsto`,
  `PaperLib.SMetric.IsSMetric.convergesTo_unique`,
  `PaperLib.SMetric.IsSMetric.isCauchySeq_of_convergesTo`,
  `PaperLib.SMetric.IsSMetric.isBoundedSeq_of_isCauchySeq`,
  `PaperLib.SMetric.IsSMetric.isLimitPoint_iff_accPt`,
  `PaperLib.SMetric.IsSMetric.mem_closure_iff_sBall`,
  `PaperLib.SMetric.IsSMetric.isClosed_iff_contains_limitPoints`,
  `PaperLib.SMetric.IsSMetric.isClosed_iff_seq`,
  `PaperLib.SMetric.IsSMetric.isClosed_iff_exists_limit`.
- `PaperLib.SMetric.sBall_fromMetricSum_dist_eq`,
  `PaperLib.SMetric.sClosedBall_fromMetricSum_dist_eq`,
  `PaperLib.SMetric.inducedTopology_fromMetricSum_dist_eq`,
  `PaperLib.SMetric.isSBounded_fromMetricSum_dist_iff`,
  `PaperLib.SMetric.sEDiam_fromMetricSum_dist`, `PaperLib.SMetric.sDiam_fromMetricSum_dist`,
  `PaperLib.SMetric.convergesTo_fromMetricSum_dist_iff`,
  `PaperLib.SMetric.isCauchySeq_fromMetricSum_dist_iff`,
  `PaperLib.SMetric.isBoundedSeq_fromMetricSum_dist_iff`,
  `PaperLib.SMetric.isComplete_fromMetricSum_dist_iff`,
  `PaperLib.SMetric.isComplete_fromMetricSum_real`,
  `PaperLib.SMetric.not_isCauchySeq_natCast_fromMetricSum_real`,
  `PaperLib.SMetric.not_isComplete_fromMetricSum_posReal`.

## References

- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN 3-88538-006-4.
- J. R. Munkres, *Topology*, Prentice Hall, 2000, ISBN 0-13-181629-2.
- K. Prudhvi, *Fixed Point Theorems in $S$-Metric Spaces*, Universal Journal of Computational
  Mathematics (2015), DOI: 10.13189/ujcmj.2015.030201.
- S. Sedghi and N. V. Dung, *Fixed point theorems on $S$-metric spaces*, Matematički Vesnik
  (2014), no. 255, 113–124.
- S. Sedghi, N. Shobe, and A. Aliouche, *A generalization of fixed point theorems in $S$-metric
  spaces*, Matematički Vesnik 64 (2012), no. 249, 258–266.
- N. Souayah and N. Mlaiki, *A fixed point theorem in $S_b$-metric spaces*, Journal of
  Mathematics and Computer Science (2016), DOI: 10.22436/jmcs.016.02.01.
* Rahul Mondal, Sukila Khatun, *Rough convergence of sequences in a S-metric space*,
  arXiv:2204.04696 (2022) (source licensed under CC BY 4.0).

## Tags

S-metric space, induced topology, S-ball, convergence, Cauchy sequence, completeness, S-diameter
-/

public section

namespace PaperLib.SMetric

open Filter Set
open scoped Topology ENNReal

/-! ### Balls, Induced Topology, Boundedness, Sequences, Limit Points, and Diameter -/

section Definitions

variable {X : Type*}

/-- The open $S$-ball $B_S(x, r) = \{y \in X \mid S(x, x, y) < r\}$. -/
@[expose]
def sBall (S : X → X → X → ℝ) (x : X) (r : ℝ) : Set X := {y | S x x y < r}

/-- Definitional unfolding of `PaperLib.SMetric.sBall`. -/
lemma sBall_def (S : X → X → X → ℝ) (x : X) (r : ℝ) : sBall S x r = {y | S x x y < r} := rfl

/-- Membership criterion for `PaperLib.SMetric.sBall`. -/
@[simp, grind =]
lemma mem_sBall_iff {S : X → X → X → ℝ} {x y : X} {r : ℝ} : y ∈ sBall S x r ↔ S x x y < r :=
  Iff.rfl

/-- Two-point symmetric membership criterion for `PaperLib.SMetric.sBall` placing $y$ on the
left. -/
lemma IsSMetric.mem_sBall_iff_left {S : X → X → X → ℝ} (hS : IsSMetric S) {x y : X} {r : ℝ} :
    y ∈ sBall S x r ↔ S y y x < r := by
  rw [mem_sBall_iff, hS.symm_self x y]

/-- Every center lies in its open $S$-ball of strictly positive radius. -/
lemma IsSMetric.mem_sBall_self {S : X → X → X → ℝ} (hS : IsSMetric S) (x : X) {r : ℝ}
    (hr : 0 < r) : x ∈ sBall S x r := by
  simpa [hS.self x] using hr

/-- Monotonicity of open $S$-balls with respect to the radius. -/
lemma sBall_subset_sBall {S : X → X → X → ℝ} {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    sBall S x r₁ ⊆ sBall S x r₂ :=
  fun _ hy ↦ mem_sBall_iff.mpr (lt_of_lt_of_le (mem_sBall_iff.mp hy) hr)

/-- The closed $S$-ball $B_S[x, r] = \{y \in X \mid S(x, x, y) \le r\}$. -/
@[expose]
def sClosedBall (S : X → X → X → ℝ) (x : X) (r : ℝ) : Set X := {y | S x x y ≤ r}

/-- Definitional unfolding of `PaperLib.SMetric.sClosedBall`. -/
lemma sClosedBall_def (S : X → X → X → ℝ) (x : X) (r : ℝ) :
    sClosedBall S x r = {y | S x x y ≤ r} := rfl

/-- Membership criterion for `PaperLib.SMetric.sClosedBall`. -/
@[simp, grind =]
lemma mem_sClosedBall_iff {S : X → X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ sClosedBall S x r ↔ S x x y ≤ r := Iff.rfl

/-- Two-point symmetric membership criterion for `PaperLib.SMetric.sClosedBall` placing $y$ on
the left. -/
lemma IsSMetric.mem_sClosedBall_iff_left {S : X → X → X → ℝ} (hS : IsSMetric S) {x y : X} {r : ℝ} :
    y ∈ sClosedBall S x r ↔ S y y x ≤ r := by
  rw [mem_sClosedBall_iff, hS.symm_self x y]

/-- Every center lies in its closed $S$-ball of nonnegative radius. -/
lemma IsSMetric.mem_sClosedBall_self {S : X → X → X → ℝ} (hS : IsSMetric S) (x : X) {r : ℝ}
    (hr : 0 ≤ r) : x ∈ sClosedBall S x r := by
  simpa [hS.self x] using hr

/-- Every open $S$-ball is contained in the closed $S$-ball of the same center and radius. -/
lemma sBall_subset_sClosedBall {S : X → X → X → ℝ} {x : X} {r : ℝ} :
    sBall S x r ⊆ sClosedBall S x r :=
  fun _ hy ↦ mem_sClosedBall_iff.mpr (le_of_lt (mem_sBall_iff.mp hy))

/-- Monotonicity of closed $S$-balls with respect to the radius. -/
lemma sClosedBall_subset_sClosedBall {S : X → X → X → ℝ} {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    sClosedBall S x r₁ ⊆ sClosedBall S x r₂ :=
  fun _ hy ↦ mem_sClosedBall_iff.mpr (le_trans (mem_sClosedBall_iff.mp hy) hr)

/-- Openness predicate in the ball-generated $S$-topology: every $x \in U$ admits $r > 0$ such
that $B_S(x, r) \subseteq U$. -/
@[expose]
def IsOpenSet (S : X → X → X → ℝ) (U : Set X) : Prop := ∀ x ∈ U, ∃ r > 0, sBall S x r ⊆ U

/-- Definitional unfolding of `PaperLib.SMetric.IsOpenSet`. -/
lemma isOpenSet_def (S : X → X → X → ℝ) (U : Set X) :
    IsOpenSet S U = (∀ x ∈ U, ∃ r > 0, sBall S x r ⊆ U) := rfl

/-- Unfolding characterization of `PaperLib.SMetric.IsOpenSet`. -/
lemma isOpenSet_iff {S : X → X → X → ℝ} {U : Set X} :
    IsOpenSet S U ↔ ∀ x ∈ U, ∃ r > 0, sBall S x r ⊆ U := Iff.rfl

/-- The topology $\tau_S$ on $X$ induced by $S$: a subset $U \subseteq X$ is open if and only if
every $x \in U$ admits some $r > 0$ such that $B_S(x, r) \subseteq U$. -/
@[expose, instance_reducible]
def inducedTopology (S : X → X → X → ℝ) : TopologicalSpace X where
  IsOpen := IsOpenSet S
  isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x ⟨hxU, hxV⟩
    rcases hU x hxU with ⟨r₁, hr₁, hsub₁⟩
    rcases hV x hxV with ⟨r₂, hr₂, hsub₂⟩
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, subset_inter
      ((sBall_subset_sBall (min_le_left _ _)).trans hsub₁)
      ((sBall_subset_sBall (min_le_right _ _)).trans hsub₂)⟩
  isOpen_sUnion := by
    intro C hC x ⟨U, hUC, hxU⟩
    rcases hC U hUC x hxU with ⟨r, hr, hsub⟩
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hUC)⟩

/-- Openness criterion in `PaperLib.SMetric.inducedTopology`. -/
lemma isOpen_inducedTopology_iff {S : X → X → X → ℝ} {U : Set X} :
    @IsOpen X (inducedTopology S) U ↔ ∀ x ∈ U, ∃ r > 0, sBall S x r ⊆ U := Iff.rfl

/-- `PaperLib.SMetric.inducedTopology S` coincides with the $b$-metric topology induced by
$(x, y) \mapsto S(x, x, y)$. -/
theorem inducedTopology_eq_bMetric (S : X → X → X → ℝ) :
    inducedTopology S = BMetric.inducedTopology (fun x y ↦ S x x y) := by
  ext U
  rw [isOpen_inducedTopology_iff, BMetric.isOpen_inducedTopology_iff]
  have hball (x : X) (r : ℝ) : sBall S x r = BMetric.bBall (fun a b ↦ S a a b) x r := by
    ext y
    rw [mem_sBall_iff, BMetric.mem_bBall_iff]
  simp_rw [hball]

/-- A subset $A \subseteq X$ is *$S$-bounded* if there exists $r > 0$ such that $S(x, x, y) < r$
for all $x, y \in A$. -/
@[expose]
def IsSBounded (S : X → X → X → ℝ) (A : Set X) : Prop :=
  ∃ r > 0, ∀ x ∈ A, ∀ y ∈ A, S x x y < r

/-- Definitional unfolding of `PaperLib.SMetric.IsSBounded`. -/
lemma isSBounded_def (S : X → X → X → ℝ) (A : Set X) :
    IsSBounded S A = (∃ r > 0, ∀ x ∈ A, ∀ y ∈ A, S x x y < r) := rfl

/-- Unfolding characterization of `PaperLib.SMetric.IsSBounded`. -/
lemma isSBounded_iff {S : X → X → X → ℝ} {A : Set X} :
    IsSBounded S A ↔ ∃ r > 0, ∀ x ∈ A, ∀ y ∈ A, S x x y < r := Iff.rfl

/-- Equivalent nonstrict formulation of `PaperLib.SMetric.IsSBounded` using a nonnegative
bound $M \ge 0$. -/
theorem isSBounded_iff_nonneg_le {S : X → X → X → ℝ} {A : Set X} :
    IsSBounded S A ↔ ∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, S x x y ≤ M := by
  rw [isSBounded_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr.le, fun x hx y hy ↦ (h x hx y hy).le⟩
  · rintro ⟨M, hM, h⟩
    exact ⟨M + 1, by linarith, fun x hx y hy ↦ (h x hx y hy).trans_lt (lt_add_one M)⟩

/-- Equivalence between `PaperLib.SMetric.IsSBounded S A` and
`BMetric.IsBoundedSet (fun x y ↦ S x x y) A`. -/
theorem isSBounded_iff_bMetric {S : X → X → X → ℝ} {A : Set X} :
    IsSBounded S A ↔ BMetric.IsBoundedSet (fun x y ↦ S x x y) A :=
  isSBounded_iff_nonneg_le.trans BMetric.isBoundedSet_iff.symm

/-- Equivalence between `PaperLib.SMetric.IsSBounded S A` and
`BMetric.IsBoundedSet (fun x y ↦ S x x y) A` (compatibility alias for
`PaperLib.SMetric.isSBounded_iff_bMetric`). -/
theorem IsSMetric.isSBounded_iff_bMetric {S : X → X → X → ℝ} {A : Set X} :
    IsSBounded S A ↔ BMetric.IsBoundedSet (fun x y ↦ S x x y) A :=
  isSBounded_iff_nonneg_le.trans BMetric.isBoundedSet_iff.symm

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $X$ *converges* to $l \in X$ with respect to $S$ if
for every $\varepsilon > 0$ there exists $k \in \mathbb{N}$ such that $S(x_n, x_n, l) < \varepsilon$
for all $n \ge k$. -/
@[expose]
def ConvergesTo (S : X → X → X → ℝ) (xseq : ℕ → X) (l : X) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, S (xseq n) (xseq n) l < ε

/-- Definitional unfolding of `PaperLib.SMetric.ConvergesTo`. -/
lemma convergesTo_def (S : X → X → X → ℝ) (xseq : ℕ → X) (l : X) :
    ConvergesTo S xseq l = (∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, S (xseq n) (xseq n) l < ε) := rfl

/-- Unfolding characterization of `PaperLib.SMetric.ConvergesTo`. -/
lemma convergesTo_iff {S : X → X → X → ℝ} {xseq : ℕ → X} {l : X} :
    ConvergesTo S xseq l ↔ ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, S (xseq n) (xseq n) l < ε := Iff.rfl

/-- In an $S$-metric space, `PaperLib.SMetric.ConvergesTo S xseq l` is equivalent to
`S (xseq n) (xseq n) l → 0` in $\mathbb{R}$. -/
theorem IsSMetric.convergesTo_iff_tendsto_zero {S : X → X → X → ℝ} (hS : IsSMetric S)
    {xseq : ℕ → X} {l : X} :
    ConvergesTo S xseq l ↔ Tendsto (fun n ↦ S (xseq n) (xseq n) l) atTop (𝓝 0) := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ (h ε hε).imp fun k hk n hn ↦ ?_,
    fun h ε hε ↦ (h ε hε).imp fun k hk n hn ↦ ?_⟩ <;>
    simpa [Real.dist_eq, abs_of_nonneg (hS.nonneg _ _ _)] using hk n hn

/-- In an $S$-metric space, `PaperLib.SMetric.ConvergesTo S xseq l` is equivalent to
`BMetric.ConvergesTo (fun x y ↦ S x x y) xseq l`. -/
theorem IsSMetric.convergesTo_iff_bMetric {S : X → X → X → ℝ} (hS : IsSMetric S)
    {xseq : ℕ → X} {l : X} :
    ConvergesTo S xseq l ↔ BMetric.ConvergesTo (fun x y ↦ S x x y) xseq l := by
  rw [hS.convergesTo_iff_tendsto_zero, BMetric.convergesTo_iff]

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $X$ is *$S$-Cauchy* if for every $\varepsilon > 0$
there exists $k \in \mathbb{N}$ such that $S(x_m, x_m, x_n) < \varepsilon$ for all $m, n \ge k$.
-/
@[expose]
def IsCauchySeq (S : X → X → X → ℝ) (xseq : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, S (xseq m) (xseq m) (xseq n) < ε

/-- Definitional unfolding of `PaperLib.SMetric.IsCauchySeq`. -/
lemma isCauchySeq_def (S : X → X → X → ℝ) (xseq : ℕ → X) :
    IsCauchySeq S xseq =
      (∀ ε > 0, ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, S (xseq m) (xseq m) (xseq n) < ε) := rfl

/-- Unfolding characterization of `PaperLib.SMetric.IsCauchySeq`. -/
lemma isCauchySeq_iff {S : X → X → X → ℝ} {xseq : ℕ → X} :
    IsCauchySeq S xseq ↔
      ∀ ε > 0, ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, S (xseq m) (xseq m) (xseq n) < ε := Iff.rfl

/-- Equivalence between `PaperLib.SMetric.IsCauchySeq S xseq` and
`BMetric.IsCauchySeq (fun x y ↦ S x x y) xseq`. -/
theorem isCauchySeq_iff_bMetric {S : X → X → X → ℝ} {xseq : ℕ → X} :
    IsCauchySeq S xseq ↔ BMetric.IsCauchySeq (fun x y ↦ S x x y) xseq := by
  rw [isCauchySeq_iff, BMetric.isCauchySeq_iff]

/-- Equivalence between `PaperLib.SMetric.IsCauchySeq S xseq` and
`BMetric.IsCauchySeq (fun x y ↦ S x x y) xseq` (compatibility alias for
`PaperLib.SMetric.isCauchySeq_iff_bMetric`). -/
theorem IsSMetric.isCauchySeq_iff_bMetric {S : X → X → X → ℝ} {xseq : ℕ → X} :
    IsCauchySeq S xseq ↔ BMetric.IsCauchySeq (fun x y ↦ S x x y) xseq := by
  rw [isCauchySeq_iff, BMetric.isCauchySeq_iff]

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $X$ is *$S$-bounded* if there exists $B > 0$ such
that $S(x_m, x_m, x_n) < B$ for all $m, n \in \mathbb{N}$. -/
@[expose]
def IsBoundedSeq (S : X → X → X → ℝ) (xseq : ℕ → X) : Prop :=
  ∃ B > 0, ∀ m n : ℕ, S (xseq m) (xseq m) (xseq n) < B

/-- Definitional unfolding of `PaperLib.SMetric.IsBoundedSeq`. -/
lemma isBoundedSeq_def (S : X → X → X → ℝ) (xseq : ℕ → X) :
    IsBoundedSeq S xseq = (∃ B > 0, ∀ m n : ℕ, S (xseq m) (xseq m) (xseq n) < B) := rfl

/-- Unfolding characterization of `PaperLib.SMetric.IsBoundedSeq`. -/
lemma isBoundedSeq_iff {S : X → X → X → ℝ} {xseq : ℕ → X} :
    IsBoundedSeq S xseq ↔ ∃ B > 0, ∀ m n : ℕ, S (xseq m) (xseq m) (xseq n) < B := Iff.rfl

/-- A sequence is $S$-bounded if and only if its range is an $S$-bounded subset. -/
theorem isBoundedSeq_iff_isSBounded_range {S : X → X → X → ℝ} {xseq : ℕ → X} :
    IsBoundedSeq S xseq ↔ IsSBounded S (range xseq) := by
  rw [isBoundedSeq_iff, isSBounded_iff]
  simp only [forall_mem_range]

/-- $(X, S)$ is *complete* if every $S$-Cauchy sequence converges with respect to $S$ to some limit
in $X$. -/
@[expose]
def IsComplete (S : X → X → X → ℝ) : Prop :=
  ∀ xseq : ℕ → X, IsCauchySeq S xseq → ∃ l : X, ConvergesTo S xseq l

/-- Definitional unfolding of `PaperLib.SMetric.IsComplete`. -/
lemma isComplete_def (S : X → X → X → ℝ) :
    IsComplete S = (∀ xseq : ℕ → X, IsCauchySeq S xseq → ∃ l : X, ConvergesTo S xseq l) := rfl

/-- Unfolding characterization of `PaperLib.SMetric.IsComplete`. -/
lemma isComplete_iff {S : X → X → X → ℝ} :
    IsComplete S ↔ ∀ xseq : ℕ → X, IsCauchySeq S xseq → ∃ l : X, ConvergesTo S xseq l := Iff.rfl

/-- An $S$-metric space is complete if and only if its induced $b$-metric space is complete. -/
theorem IsSMetric.isComplete_iff_bMetric {S : X → X → X → ℝ} (hS : IsSMetric S) :
    IsComplete S ↔ BMetric.IsComplete (fun x y ↦ S x x y) := by
  rw [isComplete_iff, BMetric.isComplete_iff]
  simp_rw [isCauchySeq_iff_bMetric, hS.convergesTo_iff_bMetric]

/-- A point $x \in X$ is a *limit point* of $A \subseteq X$ with respect to $S$ if every
punctured open $S$-ball $B_S(x, r) \setminus \{x\}$ ($r > 0$) meets $A$. -/
@[expose]
def IsLimitPoint (S : X → X → X → ℝ) (A : Set X) (x : X) : Prop :=
  ∀ r > 0, ((sBall S x r \ {x}) ∩ A).Nonempty

/-- Definitional unfolding of `PaperLib.SMetric.IsLimitPoint`. -/
lemma isLimitPoint_def (S : X → X → X → ℝ) (A : Set X) (x : X) :
    IsLimitPoint S A x = (∀ r > 0, ((sBall S x r \ {x}) ∩ A).Nonempty) := rfl

/-- Unfolding characterization of `PaperLib.SMetric.IsLimitPoint`. -/
lemma isLimitPoint_iff {S : X → X → X → ℝ} {A : Set X} {x : X} :
    IsLimitPoint S A x ↔ ∀ r > 0, ((sBall S x r \ {x}) ∩ A).Nonempty := Iff.rfl

/-- Extended $S$-diameter $\mathrm{ediam}_S(A) \in [0, \infty]$ of a subset $A \subseteq X$,
defined as the supremum of `ENNReal.ofReal (S x x y)` over $x, y \in A$. -/
@[expose]
noncomputable def sEDiam (S : X → X → X → ℝ) (A : Set X) : ℝ≥0∞ :=
  sSup {u : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A, u = ENNReal.ofReal (S x x y)}

/-- Definitional unfolding of `PaperLib.SMetric.sEDiam`. -/
lemma sEDiam_def (S : X → X → X → ℝ) (A : Set X) :
    sEDiam S A = sSup {u : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A, u = ENNReal.ofReal (S x x y)} := rfl

/-- Real $S$-diameter $\mathrm{diam}_S(A) \in [0, \infty)$ of a subset $A \subseteq X$, obtained
via `ENNReal.toReal` from `PaperLib.SMetric.sEDiam S A` (returning $0$ when infinite). -/
@[expose]
noncomputable def sDiam (S : X → X → X → ℝ) (A : Set X) : ℝ := ENNReal.toReal (sEDiam S A)

/-- Definitional unfolding of `PaperLib.SMetric.sDiam`. -/
lemma sDiam_def (S : X → X → X → ℝ) (A : Set X) : sDiam S A = ENNReal.toReal (sEDiam S A) := rfl

/-- The extended $S$-diameter of the empty set is $0$. -/
@[simp]
theorem sEDiam_empty (S : X → X → X → ℝ) : sEDiam S ∅ = 0 := by
  rw [sEDiam_def, show {u : ℝ≥0∞ | ∃ x ∈ (∅ : Set X), ∃ y ∈ (∅ : Set X),
    u = ENNReal.ofReal (S x x y)} = ∅ by ext; simp, sSup_empty, bot_eq_zero]

/-- For any two points $x, y \in A$, `ENNReal.ofReal (S x x y)` is bounded by
`PaperLib.SMetric.sEDiam S A`. -/
theorem le_sEDiam {S : X → X → X → ℝ} {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    ENNReal.ofReal (S x x y) ≤ sEDiam S A :=
  sEDiam_def S A ▸ le_sSup ⟨x, hx, y, hy, rfl⟩

/-- Upper-bound introduction rule for `PaperLib.SMetric.sEDiam`. -/
theorem sEDiam_le {S : X → X → X → ℝ} {A : Set X} {u : ℝ≥0∞}
    (h : ∀ x ∈ A, ∀ y ∈ A, ENNReal.ofReal (S x x y) ≤ u) : sEDiam S A ≤ u :=
  sEDiam_def S A ▸ sSup_le fun _ ⟨x, hx, y, hy, hv⟩ ↦ hv ▸ h x hx y hy

/-- If $S(x, x, y) \le M$ for all $x, y \in A$, then $\mathrm{ediam}_S(A) \le \mathrm{ofReal}(M)$.
-/
theorem sEDiam_le_of_forall_le {S : X → X → X → ℝ} {A : Set X} {M : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, S x x y ≤ M) : sEDiam S A ≤ ENNReal.ofReal M :=
  sEDiam_le fun x hx y hy ↦ ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- The real $S$-diameter is always nonnegative. -/
theorem sDiam_nonneg {S : X → X → X → ℝ} {A : Set X} : 0 ≤ sDiam S A := ENNReal.toReal_nonneg

/-- The real $S$-diameter of the empty set is $0$. -/
@[simp]
theorem sDiam_empty (S : X → X → X → ℝ) : sDiam S ∅ = 0 := by
  rw [sDiam_def, sEDiam_empty, ENNReal.toReal_zero]

/-- In an $S$-metric space, a subset $A \subseteq X$ has finite extended $S$-diameter if and only if
it is $S$-bounded. -/
theorem IsSMetric.sEDiam_ne_top_iff_isSBounded {S : X → X → X → ℝ} (hS : IsSMetric S)
    {A : Set X} : sEDiam S A ≠ ⊤ ↔ IsSBounded S A := by
  rw [isSBounded_iff_nonneg_le]
  constructor
  · intro hfin
    refine ⟨sDiam S A, sDiam_nonneg, fun x hx y hy ↦ ?_⟩
    rw [← ENNReal.toReal_ofReal (hS.nonneg x x y), sDiam_def]
    exact ENNReal.toReal_mono hfin (le_sEDiam hx hy)
  · rintro ⟨M, _, hM⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sEDiam_le_of_forall_le hM)

/-- When $\mathrm{ediam}_S(A) \ne \infty$, every pair $x, y \in A$ satisfies
$S(x, x, y) \le \mathrm{diam}_S(A)$. -/
theorem le_sDiam {S : X → X → X → ℝ} {A : Set X} (hfin : sEDiam S A ≠ ⊤)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) : S x x y ≤ sDiam S A := by
  by_cases h0 : 0 ≤ S x x y
  · rw [sDiam_def, ← ENNReal.toReal_ofReal h0]
    exact ENNReal.toReal_mono hfin (le_sEDiam hx hy)
  · exact le_trans (le_of_not_ge h0) sDiam_nonneg

/-- If $M \ge 0$ and $S(x, x, y) \le M$ for all $x, y \in A$, then $\mathrm{diam}_S(A) \le M$. -/
theorem sDiam_le {S : X → X → X → ℝ} {A : Set X} {M : ℝ} (hM0 : 0 ≤ M)
    (h : ∀ x ∈ A, ∀ y ∈ A, S x x y ≤ M) : sDiam S A ≤ M :=
  sDiam_def S A ▸ ENNReal.toReal_le_of_le_ofReal hM0 (sEDiam_le_of_forall_le h)

end Definitions

/-! ### Topological Separation, First-Countability, Convergence, and Closedness -/

section TopologyAndSequences

variable {X : Type*}

/-- Every open $S$-ball $B_S(x, r)$ in an $S$-metric space is open in
`PaperLib.SMetric.inducedTopology S`. -/
theorem IsSMetric.isOpen_sBall {S : X → X → X → ℝ} (hS : IsSMetric S) (x : X) (r : ℝ) :
    @IsOpen X (inducedTopology S) (sBall S x r) := by
  rw [isOpen_inducedTopology_iff]
  intro y hy
  rw [mem_sBall_iff] at hy
  refine ⟨(r - S x x y) / 2, by linarith, fun z hz ↦ ?_⟩
  rw [mem_sBall_iff] at hz ⊢
  have htri := hS.pair_triangle_le' x y z
  linarith

/-- The induced topology $\tau_S$ of an $S$-metric space is Hausdorff ($T_2$). -/
theorem IsSMetric.t2Space_inducedTopology {S : X → X → X → ℝ} (hS : IsSMetric S) :
    @T2Space X (inducedTopology S) := by
  let _ : TopologicalSpace X := inducedTopology S
  refine ⟨fun {x y} hxy ↦ ?_⟩
  have hpos : 0 < S x x y := hS.pos_of_pair_ne hxy
  have hr : 0 < S x x y / 3 := by linarith
  refine ⟨sBall S x (S x x y / 3), sBall S y (S x x y / 3), hS.isOpen_sBall x _,
    hS.isOpen_sBall y _, hS.mem_sBall_self x hr, hS.mem_sBall_self y hr,
    disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  rw [mem_sBall_iff] at hzx hzy
  have htri := hS.triangle x x y z
  linarith

/-- At any $x \in X$ in an $S$-metric space, the countable family $\{B_S(x, 1 / (n + 1))\}$ is a
neighborhood basis in `PaperLib.SMetric.inducedTopology S`. -/
theorem IsSMetric.hasBasis_nhds_sBall {S : X → X → X → ℝ} (hS : IsSMetric S) (x : X) :
    (@nhds X (inducedTopology S) x).HasBasis (fun _ ↦ True)
      (fun n : ℕ ↦ sBall S x (1 / ((n : ℝ) + 1))) := by
  let _ : TopologicalSpace X := inducedTopology S
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hsub⟩ ↦ ?_⟩⟩
  · rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
    rcases isOpen_inducedTopology_iff.mp hVopen x hxV with ⟨r, hr, hball⟩
    rcases exists_nat_one_div_lt hr with ⟨n, hn⟩
    exact ⟨n, trivial, (sBall_subset_sBall hn.le).trans (hball.trans hVU)⟩
  · exact mem_nhds_iff.mpr ⟨sBall S x (1 / ((n : ℝ) + 1)), hsub, hS.isOpen_sBall x _,
      hS.mem_sBall_self x (by positivity)⟩

/-- The induced topology $\tau_S$ of an $S$-metric space is first-countable. -/
theorem IsSMetric.firstCountableTopology_inducedTopology {S : X → X → X → ℝ}
    (hS : IsSMetric S) : @FirstCountableTopology X (inducedTopology S) :=
  @FirstCountableTopology.mk X (inducedTopology S)
    fun x ↦ (hS.hasBasis_nhds_sBall x).isCountablyGenerated

/-- In an $S$-metric space, $S$-convergence `PaperLib.SMetric.ConvergesTo S xseq l` coincides
with topological convergence in `PaperLib.SMetric.inducedTopology S`. -/
theorem IsSMetric.convergesTo_iff_tendsto {S : X → X → X → ℝ} (hS : IsSMetric S)
    {xseq : ℕ → X} {l : X} :
    ConvergesTo S xseq l ↔ @Tendsto ℕ X xseq atTop (@nhds X (inducedTopology S) l) := by
  let _ : TopologicalSpace X := inducedTopology S
  rw [convergesTo_iff]
  constructor
  · intro h U hU
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hlV⟩
    rcases isOpen_inducedTopology_iff.mp hVopen l hlV with ⟨r, hr, hball⟩
    rcases h r hr with ⟨k, hk⟩
    exact mem_atTop_sets.mpr ⟨k, fun n hn ↦ hVU (hball ((hS.mem_sBall_iff_left).mpr (hk n hn)))⟩
  · intro h ε hε
    have hball_nhds : sBall S l ε ∈ 𝓝 l :=
      (hS.isOpen_sBall l ε).mem_nhds (hS.mem_sBall_self l hε)
    rcases mem_atTop_sets.mp (h hball_nhds) with ⟨k, hk⟩
    exact ⟨k, fun n hn ↦ (hS.mem_sBall_iff_left).mp (hk n hn)⟩

/-- Every constant sequence converges to its constant value in an $S$-metric space. -/
theorem IsSMetric.convergesTo_const {S : X → X → X → ℝ} (hS : IsSMetric S) (c : X) :
    ConvergesTo S (fun _ ↦ c) c :=
  fun _ hε ↦ ⟨0, fun _ _ ↦ by simpa [hS.self c] using hε⟩

/-- Reindexing a convergent sequence along any `φ : ℕ → ℕ` tending to `Filter.atTop` preserves
`PaperLib.SMetric.ConvergesTo`. -/
theorem ConvergesTo.comp_tendsto {S : X → X → X → ℝ} {xseq : ℕ → X} {l : X}
    (hx : ConvergesTo S xseq l) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ConvergesTo S (xseq ∘ φ) l := by
  intro ε hε
  rcases hx ε hε with ⟨k, hk⟩
  rcases eventually_atTop.mp (hφ.eventually (eventually_ge_atTop k)) with ⟨m, hm⟩
  exact ⟨m, fun n hn ↦ hk (φ n) (hm n hn)⟩

/-- Shifting a sequence by $k$ steps preserves `PaperLib.SMetric.ConvergesTo`. -/
theorem ConvergesTo.shift {S : X → X → X → ℝ} {xseq : ℕ → X} {l : X}
    (hx : ConvergesTo S xseq l) (k : ℕ) :
    ConvergesTo S (fun n ↦ xseq (n + k)) l :=
  hx.comp_tendsto (tendsto_add_atTop_nat k)

/-- Every strictly monotone subsequence of a convergent sequence converges to the same limit. -/
theorem ConvergesTo.subseq {S : X → X → X → ℝ} {xseq : ℕ → X} {l : X}
    (hx : ConvergesTo S xseq l) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConvergesTo S (xseq ∘ φ) l :=
  hx.comp_tendsto hφ.tendsto_atTop

/-- Limits of convergent sequences are unique in every $S$-metric space. -/
theorem IsSMetric.convergesTo_unique {S : X → X → X → ℝ} (hS : IsSMetric S)
    {xseq : ℕ → X} {l₁ l₂ : X} (hl₁ : ConvergesTo S xseq l₁) (hl₂ : ConvergesTo S xseq l₂) :
    l₁ = l₂ := by
  let _ : TopologicalSpace X := inducedTopology S
  have ht2 : T2Space X := hS.t2Space_inducedTopology
  exact tendsto_nhds_unique (hS.convergesTo_iff_tendsto.mp hl₁)
    (hS.convergesTo_iff_tendsto.mp hl₂)

/-- Every constant sequence in an $S$-metric space is $S$-Cauchy. -/
theorem IsSMetric.isCauchySeq_const {S : X → X → X → ℝ} (hS : IsSMetric S) (c : X) :
    IsCauchySeq S (fun _ ↦ c) :=
  fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa [hS.self c] using hε⟩

/-- Every $S$-convergent sequence in an $S$-metric space is $S$-Cauchy. -/
theorem IsSMetric.isCauchySeq_of_convergesTo {S : X → X → X → ℝ} (hS : IsSMetric S)
    {xseq : ℕ → X} {l : X} (hx : ConvergesTo S xseq l) : IsCauchySeq S xseq := by
  intro ε hε
  rcases hx (ε / 3) (by positivity) with ⟨k, hk⟩
  refine ⟨k, fun m hm n hn ↦ ?_⟩
  linarith [hk m hm, hk n hn, hS.pair_triangle_le (xseq m) l (xseq n), hS.symm_self l (xseq n)]

/-- Every $S$-Cauchy sequence in an $S$-metric space is $S$-bounded. -/
theorem IsSMetric.isBoundedSeq_of_isCauchySeq {S : X → X → X → ℝ} (hS : IsSMetric S)
    {xseq : ℕ → X} (hx : IsCauchySeq S xseq) : IsBoundedSeq S xseq := by
  rcases hx 1 zero_lt_one with ⟨k, hk⟩
  let M : ℝ := 1 + ∑ i ∈ Finset.range k, S (xseq i) (xseq i) (xseq k)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, S (xseq i) (xseq i) (xseq k) :=
    Finset.sum_nonneg fun i _ ↦ hS.nonneg _ _ _
  have hM_ge (n : ℕ) : S (xseq n) (xseq n) (xseq k) ≤ M := by
    by_cases hn : n < k
    · linarith [Finset.single_le_sum (fun i _ ↦ hS.nonneg (xseq i) (xseq i) (xseq k))
        (Finset.mem_range.mpr hn)]
    · linarith [hk n (Nat.le_of_not_lt hn) k le_rfl]
  refine ⟨3 * M + 1, by linarith, fun m n ↦ ?_⟩
  linarith [hS.pair_triangle_le' (xseq m) (xseq k) (xseq n),
    hS.symm_self (xseq k) (xseq n), hM_ge m, hM_ge n]

/-- Every $S$-convergent sequence in an $S$-metric space is $S$-bounded. -/
theorem IsSMetric.isBoundedSeq_of_convergesTo {S : X → X → X → ℝ} (hS : IsSMetric S)
    {xseq : ℕ → X} {l : X} (hx : ConvergesTo S xseq l) : IsBoundedSeq S xseq :=
  hS.isBoundedSeq_of_isCauchySeq (hS.isCauchySeq_of_convergesTo hx)

/-- Along any $S$-Cauchy sequence $(x_n)$, $S(x_n, x_n, x_{n+1}) \to 0$. -/
theorem IsSMetric.tendsto_succ_of_isCauchySeq {S : X → X → X → ℝ} (hS : IsSMetric S)
    {xseq : ℕ → X} (hx : IsCauchySeq S xseq) :
    Tendsto (fun n ↦ S (xseq n) (xseq n) (xseq (n + 1))) atTop (𝓝 0) :=
  hS.isBMetric_two.tendsto_succ_of_isCauchySeq (isCauchySeq_iff_bMetric.mp hx)

/-- A point $x \in X$ is a limit point of $A \subseteq X$ with respect to $S$ if and only if $x$
is an accumulation point of `𝓟 A` in `PaperLib.SMetric.inducedTopology S`. -/
theorem IsSMetric.isLimitPoint_iff_accPt {S : X → X → X → ℝ} (hS : IsSMetric S)
    {A : Set X} {x : X} :
    IsLimitPoint S A x ↔ @AccPt X (inducedTopology S) x (𝓟 A) := by
  let _ : TopologicalSpace X := inducedTopology S
  rw [isLimitPoint_iff, accPt_iff_nhds]
  constructor
  · intro h U hU
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
    rcases isOpen_inducedTopology_iff.mp hVopen x hxV with ⟨r, hr, hball⟩
    rcases h r hr with ⟨y, ⟨hyB, hyne⟩, hyA⟩
    exact ⟨y, ⟨hVU (hball hyB), hyA⟩, hyne⟩
  · intro h r hr
    have hball_nhds : sBall S x r ∈ 𝓝 x :=
      (hS.isOpen_sBall x r).mem_nhds (hS.mem_sBall_self x hr)
    rcases h (sBall S x r) hball_nhds with ⟨y, ⟨hyB, hyA⟩, hyne⟩
    exact ⟨y, ⟨hyB, hyne⟩, hyA⟩

/-- A point $x \in X$ is a limit point of $A \subseteq X$ with respect to $S$ if and only if there
exists a sequence in $A \setminus \{x\}$ converging to $x$ with respect to $S$. -/
theorem IsSMetric.isLimitPoint_iff_exists_seq {S : X → X → X → ℝ} (hS : IsSMetric S)
    {A : Set X} {x : X} :
    IsLimitPoint S A x ↔
      ∃ xseq : ℕ → X, (∀ n, xseq n ∈ A \ {x}) ∧ ConvergesTo S xseq x := by
  rw [isLimitPoint_iff]
  constructor
  · intro h
    have hex : ∀ n : ℕ, ∃ y ∈ A \ {x}, y ∈ sBall S x (1 / ((n : ℝ) + 1)) := fun n ↦
      let ⟨y, ⟨hyB, hyne⟩, hyA⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      ⟨y, ⟨hyA, hyne⟩, hyB⟩
    choose xseq hxA hxB using hex
    refine ⟨xseq, hxA, fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))
    exact ⟨k, fun n hn ↦ lt_trans ((hS.mem_sBall_iff_left).mp (hxB n)) (hk n hn)⟩
  · rintro ⟨xseq, hxA, hconv⟩ r hr
    rcases hconv r hr with ⟨k, hk⟩
    exact ⟨xseq k, ⟨(hS.mem_sBall_iff_left).mpr (hk k le_rfl), (hxA k).2⟩, (hxA k).1⟩

/-- A point $x \in X$ belongs to the $\tau_S$-closure of $A$ if and only if every open $S$-ball
$B_S(x, r)$ ($r > 0$) meets $A$. -/
theorem IsSMetric.mem_closure_iff_sBall {S : X → X → X → ℝ} (hS : IsSMetric S)
    {A : Set X} {x : X} :
    x ∈ @closure X (inducedTopology S) A ↔ ∀ r > 0, (sBall S x r ∩ A).Nonempty := by
  let _ : TopologicalSpace X := inducedTopology S
  rw [mem_closure_iff_nhds]
  constructor
  · intro h r hr
    exact h (sBall S x r) ((hS.isOpen_sBall x r).mem_nhds (hS.mem_sBall_self x hr))
  · intro h U hU
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
    rcases isOpen_inducedTopology_iff.mp hVopen x hxV with ⟨r, hr, hball⟩
    rcases h r hr with ⟨y, hyB, hyA⟩
    exact ⟨y, hVU (hball hyB), hyA⟩

/-- A point $x \in X$ belongs to the $\tau_S$-closure of $A$ if and only if $x \in A$ or $x$ is
a limit point of $A$. -/
theorem IsSMetric.mem_closure_iff_isLimitPoint {S : X → X → X → ℝ} (hS : IsSMetric S)
    {A : Set X} {x : X} :
    x ∈ @closure X (inducedTopology S) A ↔ x ∈ A ∨ IsLimitPoint S A x := by
  let _ : TopologicalSpace X := inducedTopology S
  rw [mem_closure_iff_clusterPt, clusterPt_principal, hS.isLimitPoint_iff_accPt]

/-- A point $x \in X$ belongs to the $\tau_S$-closure of $A$ if and only if there exists a
sequence in $A$ converging to $x$ with respect to $S$. -/
theorem IsSMetric.mem_closure_iff_exists_seq {S : X → X → X → ℝ} (hS : IsSMetric S)
    {A : Set X} {x : X} :
    x ∈ @closure X (inducedTopology S) A ↔
      ∃ xseq : ℕ → X, (∀ n, xseq n ∈ A) ∧ ConvergesTo S xseq x := by
  rw [hS.mem_closure_iff_isLimitPoint]
  constructor
  · rintro (hxA | hlim)
    · exact ⟨fun _ ↦ x, fun _ ↦ hxA, hS.convergesTo_const x⟩
    · rcases hS.isLimitPoint_iff_exists_seq.mp hlim with ⟨xseq, hxA, hconv⟩
      exact ⟨xseq, fun n ↦ (hxA n).1, hconv⟩
  · rintro ⟨xseq, hxA, hconv⟩
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (hS.isLimitPoint_iff_exists_seq.mpr
        ⟨xseq, fun n ↦ ⟨hxA n, fun heq ↦ hx (heq ▸ hxA n)⟩, hconv⟩)

/-- A subset $A \subseteq X$ is closed in `PaperLib.SMetric.inducedTopology S` if and only if it
contains all of its limit points. -/
theorem IsSMetric.isClosed_iff_contains_limitPoints {S : X → X → X → ℝ} (hS : IsSMetric S)
    {A : Set X} :
    @IsClosed X (inducedTopology S) A ↔ ∀ x, IsLimitPoint S A x → x ∈ A := by
  let _ : TopologicalSpace X := inducedTopology S
  rw [← closure_subset_iff_isClosed]
  refine ⟨fun hsub x hlim ↦ hsub (hS.mem_closure_iff_isLimitPoint.mpr (Or.inr hlim)),
    fun hlim x hx ↦ (hS.mem_closure_iff_isLimitPoint.mp hx).elim id (hlim x)⟩

/-- A subset $A \subseteq X$ is closed in `PaperLib.SMetric.inducedTopology S` if and only if
it is sequentially closed under `PaperLib.SMetric.ConvergesTo S`. -/
theorem IsSMetric.isClosed_iff_seq {S : X → X → X → ℝ} (hS : IsSMetric S) {A : Set X} :
    @IsClosed X (inducedTopology S) A ↔
      ∀ (xseq : ℕ → X) (l : X), (∀ n, xseq n ∈ A) → ConvergesTo S xseq l → l ∈ A := by
  let _ : TopologicalSpace X := inducedTopology S
  rw [← closure_subset_iff_isClosed]
  refine ⟨fun hsub xseq l hxA hconv ↦ hsub (hS.mem_closure_iff_exists_seq.mpr ⟨xseq, hxA, hconv⟩),
    fun hseq l hl ↦ ?_⟩
  rcases hS.mem_closure_iff_exists_seq.mp hl with ⟨xseq, hxA, hconv⟩
  exact hseq xseq l hxA hconv

/-- A subset $A \subseteq X$ is closed in `PaperLib.SMetric.inducedTopology S` if and only if
every sequence in $A$ that converges in $X$ has a limit belonging to $A$. -/
theorem IsSMetric.isClosed_iff_exists_limit {S : X → X → X → ℝ} (hS : IsSMetric S)
    {A : Set X} :
    @IsClosed X (inducedTopology S) A ↔
      ∀ xseq : ℕ → X, (∀ n, xseq n ∈ A) → (∃ l : X, ConvergesTo S xseq l) →
        ∃ l ∈ A, ConvergesTo S xseq l := by
  rw [hS.isClosed_iff_seq]
  refine ⟨fun hseq xseq hxA ⟨l, hconv⟩ ↦ ⟨l, hseq xseq l hxA hconv, hconv⟩,
    fun hex xseq l hxA hconv ↦ ?_⟩
  rcases hex xseq hxA ⟨l, hconv⟩ with ⟨l', hl'A, hconv'⟩
  rwa [hS.convergesTo_unique hconv hconv']

end TopologyAndSequences

/-! ### Metric-Sum Equivalence and Completeness Examples -/

section MetricSumCompleteness

/-- Open $S$-balls of `PaperLib.SMetric.fromMetricSum dist` equal open metric balls of half the
radius. -/
theorem sBall_fromMetricSum_dist_eq {X : Type*} [MetricSpace X] (x : X) (r : ℝ) :
    sBall (fromMetricSum (dist : X → X → ℝ)) x r = Metric.ball x (r / 2) := by
  ext y
  rw [mem_sBall_iff, Metric.mem_ball, fromMetricSum_self_eq, dist_comm]
  constructor <;> intro h <;> linarith

/-- Closed $S$-balls of `PaperLib.SMetric.fromMetricSum dist` equal closed metric balls of half
the radius. -/
theorem sClosedBall_fromMetricSum_dist_eq {X : Type*} [MetricSpace X] (x : X) (r : ℝ) :
    sClosedBall (fromMetricSum (dist : X → X → ℝ)) x r = Metric.closedBall x (r / 2) := by
  ext y
  rw [mem_sClosedBall_iff, Metric.mem_closedBall, fromMetricSum_self_eq, dist_comm]
  constructor <;> intro h <;> linarith

/-- On any metric space,
`PaperLib.SMetric.inducedTopology (PaperLib.SMetric.fromMetricSum dist)` coincides identically
with the underlying metric topology. -/
theorem inducedTopology_fromMetricSum_dist_eq {X : Type*} [MetricSpace X] :
    inducedTopology (fromMetricSum (dist : X → X → ℝ)) =
      (inferInstance : TopologicalSpace X) := by
  ext U
  rw [isOpen_inducedTopology_iff, Metric.isOpen_iff]
  constructor
  · intro h x hx
    rcases h x hx with ⟨r, hr, hsub⟩
    refine ⟨r / 2, half_pos hr, ?_⟩
    rwa [← sBall_fromMetricSum_dist_eq]
  · intro h x hx
    rcases h x hx with ⟨ε, hε, hsub⟩
    refine ⟨2 * ε, by positivity, ?_⟩
    rw [sBall_fromMetricSum_dist_eq]
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsub

/-- On any metric space, `PaperLib.SMetric.IsSBounded (PaperLib.SMetric.fromMetricSum dist) A`
agrees with `Bornology.IsBounded A`. -/
theorem isSBounded_fromMetricSum_dist_iff {X : Type*} [MetricSpace X] {A : Set X} :
    IsSBounded (fromMetricSum (dist : X → X → ℝ)) A ↔ Bornology.IsBounded A := by
  rw [isSBounded_iff_nonneg_le, Metric.isBounded_iff]
  simp_rw [fromMetricSum_self_eq]
  constructor
  · rintro ⟨M, _, hM⟩
    exact ⟨M / 2, fun x hx y hy ↦ by linarith [hM x hx y hy]⟩
  · rintro ⟨C, hC⟩
    exact ⟨max (2 * C) 0, le_max_right _ _,
      fun x hx y hy ↦ (show 2 * dist x y ≤ 2 * C by linarith [hC hx hy]).trans (le_max_left _ _)⟩

/-- On any metric space,
`PaperLib.SMetric.sEDiam (PaperLib.SMetric.fromMetricSum dist) A = 2 * Metric.ediam A`. -/
theorem sEDiam_fromMetricSum_dist {X : Type*} [MetricSpace X] (A : Set X) :
    sEDiam (fromMetricSum (dist : X → X → ℝ)) A = 2 * Metric.ediam A := by
  have hpair (x y : X) :
      ENNReal.ofReal (fromMetricSum (dist : X → X → ℝ) x x y) = 2 * edist x y := by
    rw [fromMetricSum_self_eq, ENNReal.ofReal_mul (by norm_num),
      show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, edist_dist]
  refine le_antisymm ?_ ?_
  · refine sEDiam_le fun x hx y hy ↦ ?_
    rw [hpair]
    exact mul_le_mul_right (Metric.edist_le_ediam_of_mem hx hy) 2
  · have hdiv : Metric.ediam A ≤ sEDiam (fromMetricSum (dist : X → X → ℝ)) A / 2 := by
      refine Metric.ediam_le fun x hx y hy ↦ ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm,
        ← hpair]
      exact le_sEDiam hx hy
    simpa [mul_comm] using
      (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp hdiv

/-- On any metric space,
`PaperLib.SMetric.sDiam (PaperLib.SMetric.fromMetricSum dist) A = 2 * Metric.diam A`. -/
theorem sDiam_fromMetricSum_dist {X : Type*} [MetricSpace X] (A : Set X) :
    sDiam (fromMetricSum (dist : X → X → ℝ)) A = 2 * Metric.diam A := by
  rw [sDiam_def, sEDiam_fromMetricSum_dist, Metric.diam, ENNReal.toReal_mul,
    show ENNReal.toReal (2 : ℝ≥0∞) = 2 by simp]

/-- On any metric space, `PaperLib.SMetric.ConvergesTo (PaperLib.SMetric.fromMetricSum dist)`
coincides with topological convergence `Filter.Tendsto xseq Filter.atTop (𝓝 l)`. -/
theorem convergesTo_fromMetricSum_dist_iff {X : Type*} [MetricSpace X]
    {xseq : ℕ → X} {l : X} :
    ConvergesTo (fromMetricSum (dist : X → X → ℝ)) xseq l ↔ Tendsto xseq atTop (𝓝 l) := by
  rw [isSMetric_fromMetricSum.convergesTo_iff_tendsto, inducedTopology_fromMetricSum_dist_eq]

/-- On any metric space, `PaperLib.SMetric.IsCauchySeq (PaperLib.SMetric.fromMetricSum dist)`
coincides with `CauchySeq`. -/
theorem isCauchySeq_fromMetricSum_dist_iff {X : Type*} [MetricSpace X] {xseq : ℕ → X} :
    IsCauchySeq (fromMetricSum (dist : X → X → ℝ)) xseq ↔ CauchySeq xseq := by
  rw [isCauchySeq_iff, Metric.cauchySeq_iff]
  simp_rw [fromMetricSum_self_eq]
  constructor
  · intro h ε hε
    rcases h (2 * ε) (by positivity) with ⟨k, hk⟩
    exact ⟨k, fun m hm n hn ↦ by linarith [hk m hm n hn]⟩
  · intro h ε hε
    rcases h (ε / 2) (by positivity) with ⟨k, hk⟩
    exact ⟨k, fun m hm n hn ↦ by linarith [hk m hm n hn]⟩

/-- On any metric space,
`PaperLib.SMetric.IsBoundedSeq (PaperLib.SMetric.fromMetricSum dist) xseq` coincides with
`Bornology.IsBounded (Set.range xseq)`. -/
theorem isBoundedSeq_fromMetricSum_dist_iff {X : Type*} [MetricSpace X] {xseq : ℕ → X} :
    IsBoundedSeq (fromMetricSum (dist : X → X → ℝ)) xseq ↔ Bornology.IsBounded (range xseq) :=
  isBoundedSeq_iff_isSBounded_range.trans isSBounded_fromMetricSum_dist_iff

/-- On any metric space, `PaperLib.SMetric.IsComplete (PaperLib.SMetric.fromMetricSum dist)`
coincides with `CompleteSpace X`. -/
theorem isComplete_fromMetricSum_dist_iff {X : Type*} [MetricSpace X] :
    IsComplete (fromMetricSum (dist : X → X → ℝ)) ↔ CompleteSpace X := by
  rw [isComplete_iff]
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun xseq hx ↦ ?_
    rcases h xseq (isCauchySeq_fromMetricSum_dist_iff.mpr hx) with ⟨l, hl⟩
    exact ⟨l, convergesTo_fromMetricSum_dist_iff.mp hl⟩
  · intro h xseq hx
    have hcomp : CompleteSpace X := h
    rcases cauchySeq_tendsto_of_complete (isCauchySeq_fromMetricSum_dist_iff.mp hx) with ⟨l, hl⟩
    exact ⟨l, convergesTo_fromMetricSum_dist_iff.mpr hl⟩

/-- $\mathbb{R}$ equipped with `PaperLib.SMetric.fromMetricSum dist` is complete. -/
theorem isComplete_fromMetricSum_real :
    IsComplete (fromMetricSum (dist : ℝ → ℝ → ℝ)) :=
  isComplete_fromMetricSum_dist_iff.mpr inferInstance

/-- The sequence $x_n = n$ in $\mathbb{R}$ is not $S$-Cauchy with respect to
`PaperLib.SMetric.fromMetricSum dist`. -/
theorem not_isCauchySeq_natCast_fromMetricSum_real :
    ¬ IsCauchySeq (fromMetricSum (dist : ℝ → ℝ → ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  intro hx
  have ht := isSMetric_fromMetricSum.tendsto_succ_of_isCauchySeq hx
  have hconst :
      (fun n : ℕ ↦ fromMetricSum (dist : ℝ → ℝ → ℝ) (n : ℝ) (n : ℝ) ((n + 1 : ℕ) : ℝ)) =
        fun _ ↦ (2 : ℝ) := by
    ext n
    rw [fromMetricSum_self_eq, Real.dist_eq]
    push_cast
    norm_num
  have ht' : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) := by
    simpa only [← hconst, Nat.cast_add, Nat.cast_one] using ht
  have heq : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht'
  norm_num at heq

/-- The open positive half-line `(0, ∞)` equipped with the restricted Euclidean metric-sum
$S$-metric is not complete. -/
theorem not_isComplete_fromMetricSum_posReal :
    ¬ IsComplete (fromMetricSum (dist : {r : ℝ // 0 < r} → {r : ℝ // 0 < r} → ℝ)) := by
  intro hcomp
  let xseq : ℕ → {r : ℝ // 0 < r} := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hval_tendsto : Tendsto (fun n : ℕ ↦ (xseq n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy : CauchySeq xseq := Metric.cauchySeq_iff.mpr fun ε hε ↦
    (Metric.cauchySeq_iff.mp hval_tendsto.cauchySeq ε hε).imp fun N hN m hm n hn ↦ by
      simpa [Subtype.dist_eq] using hN m hm n hn
  rcases hcomp xseq (isCauchySeq_fromMetricSum_dist_iff.mpr hcauchy) with ⟨a, ha⟩
  have ha_val : Tendsto (fun n ↦ (xseq n : ℝ)) atTop (𝓝 (a : ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp (convergesTo_fromMetricSum_dist_iff.mp ha)
  exact a.property.ne' (tendsto_nhds_unique ha_val hval_tendsto)

end MetricSumCompleteness

end PaperLib.SMetric
