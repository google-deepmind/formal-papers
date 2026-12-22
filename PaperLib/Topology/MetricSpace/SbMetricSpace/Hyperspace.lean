module

public import PaperLib.Topology.BMetricSpace.Hyperspace
public import PaperLib.Topology.MetricSpace.SbMetricSpace.Basic

import Mathlib.Tactic

/-!
# Balls, Completeness, Closed-Bounded Hyperspace, and Generalized Hausdorff $S_b$-Metric

Building on `PaperLib.Topology.MetricSpace.SbMetricSpace.Basic` and
`PaperLib.Topology.BMetricSpace.Hyperspace`, this module develops the metric-topological and
hyperspace foundations for symmetric $S_b$-metric spaces $(X, S)$ with constant $b \ge 1$:

1. **Balls, sequential convergence, Cauchy sequences, and completeness**: open and closed
   $S_b$-balls (`PaperLib.SbMetric.openBall`, `PaperLib.SbMetric.closedBall`), sequential
   convergence (`PaperLib.SbMetric.ConvergesTo`), Cauchy sequences
   (`PaperLib.SbMetric.IsCauchySeq`), completeness (`PaperLib.SbMetric.IsComplete`), exact
   equivalences with `BMetric` notions on `PaperLib.SbMetric.inducedBMetric S`, and the
   unconditional geometric-ratio Cauchy criterion
   `PaperLib.SbMetric.IsSbMetric.isCauchySeq_of_ratio_lt_one`.
2. **Diameter, boundedness, sequential closedness, and hyperspace $\mathcal{CB}(X)$**:
   subset diameter (`PaperLib.SbMetric.diam`), bounded subsets (`PaperLib.SbMetric.IsBoundedSet`),
   limit points (`PaperLib.SbMetric.IsLimitPoint`), sequentially closed subsets
   (`PaperLib.SbMetric.IsClosedSet`), closed-bounded subsets
   (`PaperLib.SbMetric.IsClosedBoundedSet`), and the bundled hyperspace
   `PaperLib.SbMetric.ClosedBoundedSubsets S`.
3. **Point-to-set distance and generalized Hausdorff $S_b$-metric**: point-to-set distance
   `PaperLib.SbMetric.ptSetDist`, closed common neighborhood `PaperLib.SbMetric.commonClosedNhd`,
   admissible radius set `PaperLib.SbMetric.hausdorffRadii`, and the generalized Hausdorff
   $S_b$-metric `PaperLib.SbMetric.hausdorffSbDist` on $\mathcal{CB}(X)$, proving that
   $(\mathcal{CB}(X), H_b)$ is a symmetric $S_b$-metric space with constants $3 b$ and $4 b$,
   establishing the infimal characterization $H_b(P, R, Q) = \inf \mathcal{M}(P, R, Q)$, and
   providing concrete positive and negative witnesses on
   $(\mathbb{R}, \mathrm{absLinearSMetric})$.

## Main definitions

- `PaperLib.SbMetric.openBall`, `PaperLib.SbMetric.closedBall`, `PaperLib.SbMetric.ConvergesTo`,
  `PaperLib.SbMetric.IsCauchySeq`, `PaperLib.SbMetric.IsComplete`.
- `PaperLib.SbMetric.diam`, `PaperLib.SbMetric.IsBoundedSet`, `PaperLib.SbMetric.IsLimitPoint`,
  `PaperLib.SbMetric.IsClosedSet`, `PaperLib.SbMetric.IsClosedBoundedSet`,
  `PaperLib.SbMetric.ClosedBoundedSubsets`, `PaperLib.SbMetric.ClosedBoundedSubsets.toBMetric`,
  `PaperLib.SbMetric.ClosedBoundedSubsets.singleton`.
- `PaperLib.SbMetric.ptSetDist`, `PaperLib.SbMetric.commonClosedNhd`,
  `PaperLib.SbMetric.hausdorffRadii`, `PaperLib.SbMetric.hausdorffSbDist`.

## Main results

- `PaperLib.SbMetric.openBall_eq_bBall`, `PaperLib.SbMetric.convergesTo_iff_bMetric`,
  `PaperLib.SbMetric.isCauchySeq_iff_bMetric`, `PaperLib.SbMetric.isComplete_iff_bMetric`,
  `PaperLib.SbMetric.IsSbMetric.convergesTo_unique`,
  `PaperLib.SbMetric.IsSbMetric.isCauchySeq_of_ratio_lt_one`.
- `PaperLib.SbMetric.IsSbMetric.isBoundedSet_iff_bMetric`,
  `PaperLib.SbMetric.IsSbMetric.isClosedSet_iff_bMetric`,
  `PaperLib.SbMetric.IsSbMetric.isClosedBoundedSet_iff_bMetric`,
  `PaperLib.SbMetric.IsSbMetric.isClosedBoundedSet_singleton`.
- `PaperLib.SbMetric.IsClosedBoundedSet.mem_iff_ptSetDist_eq_zero`,
  `PaperLib.SbMetric.hausdorffSbDist_eq_max_hausdorffPompeiuDist`,
  `PaperLib.SbMetric.IsSbMetric.hausdorffSbDist_eq_zero_iff`,
  `PaperLib.SbMetric.IsSbMetric.isSbMetric_three_mul_hausdorffSbDist`,
  `PaperLib.SbMetric.IsSbMetric.isSbMetric_four_mul_hausdorffSbDist`,
  `PaperLib.SbMetric.IsSbMetric.isSymmetric_hausdorffSbDist`,
  `PaperLib.SbMetric.IsSbMetric.hausdorffSbDist_eq_sInf_hausdorffRadii`,
  `PaperLib.SbMetric.IsSbMetric.exists_mem_lt_of_hausdorffSbDist_lt`.
- `PaperLib.SbMetric.isClosedBoundedSet_singleton_absLinearSMetric`,
  `PaperLib.SbMetric.not_isClosedBoundedSet_univ_absLinearSMetric`,
  `PaperLib.SbMetric.hausdorffSbDist_singletons_absLinearSMetric`.

## References

- R. Engelking, *General Topology*, Heldermann Verlag, Berlin, 1989, ISBN:3-88538-006-4.
- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  ISBN:0-13-181629-2.
- E. Michael, *Topologies on spaces of subsets*, Trans. Amer. Math. Soc. 71 (1951), 152–182,
  doi:10.1090/S0002-9947-1951-0042109-4.
- S. Czerwik, *Nonlinear set-valued contraction mappings in $b$-metric spaces*, Atti Semin. Mat.
  Fis. Univ. Modena 46 (1998), no. 2, 263–276.
- N. Souayah and N. Mlaiki, *A fixed point theorem in $S_b$-metric spaces*, J. Math. Comput. Sci.
  16 (2016), no. 2, 131–139, doi:10.22436/jmcs.016.02.01.
- J. Sarkar, M. Pandey, T. Som, and B. S. Choudhury, *Generalized Hausdorff metric on $S_b$-metric
  space and some fixed point results*, J. Anal. (2024), doi:10.1007/s41478-024-00842-0.
* Jayanta Sarkar, Megha Pandey, Tanmoy Som, B. S. Choudhury, *Generalized Hausdorff metric on
  $S_{b}$-metric space and some fixed point results*, arXiv:2303.02619 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.SbMetric

/-! ### Balls, Sequential Convergence, Cauchy Sequences, and Completeness -/

section SequencesAndBalls

variable {X : Type*}

/-- The open $S_b$-ball $B_{S}(h, r) = \{u \in X \mid S(h, h, u) < r\}$ centered at $h$ of
radius $r$. -/
@[expose]
def openBall (S : X → X → X → ℝ) (h : X) (r : ℝ) : Set X :=
  {u | S h h u < r}

/-- Definitional unfolding of `PaperLib.SbMetric.openBall`. -/
lemma openBall_def (S : X → X → X → ℝ) (h : X) (r : ℝ) :
    openBall S h r = {u | S h h u < r} := rfl

/-- Membership criterion for `PaperLib.SbMetric.openBall`. -/
@[simp, grind =]
lemma mem_openBall_iff {S : X → X → X → ℝ} {h u : X} {r : ℝ} :
    u ∈ openBall S h r ↔ S h h u < r := Iff.rfl

/-- Open $S_b$-balls coincide with open $b$-balls of `PaperLib.SbMetric.inducedBMetric S`. -/
lemma openBall_eq_bBall (S : X → X → X → ℝ) (h : X) (r : ℝ) :
    openBall S h r = BMetric.bBall (inducedBMetric S) h r := by
  ext u
  simp [inducedBMetric_apply]

/-- The closed $S_b$-ball $B_{S}[h, r] = \{t \in X \mid S(h, h, t) \le r\}$ centered at $h$ of
radius $r$. -/
@[expose]
def closedBall (S : X → X → X → ℝ) (h : X) (r : ℝ) : Set X :=
  {t | S h h t ≤ r}

/-- Definitional unfolding of `PaperLib.SbMetric.closedBall`. -/
lemma closedBall_def (S : X → X → X → ℝ) (h : X) (r : ℝ) :
    closedBall S h r = {t | S h h t ≤ r} := rfl

/-- Membership criterion for `PaperLib.SbMetric.closedBall`. -/
@[simp, grind =]
lemma mem_closedBall_iff {S : X → X → X → ℝ} {h t : X} {r : ℝ} :
    t ∈ closedBall S h r ↔ S h h t ≤ r := Iff.rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, S)$ *converges* to $l \in X$ if
$\lim_{n \to \infty} S(x_n, x_n, l) = 0$. -/
@[expose]
def ConvergesTo (S : X → X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ S (x n) (x n) l) atTop (nhds 0)

/-- Definitional unfolding of `PaperLib.SbMetric.ConvergesTo`. -/
lemma convergesTo_def (S : X → X → X → ℝ) (x : ℕ → X) (l : X) :
    ConvergesTo S x l = Tendsto (fun n ↦ S (x n) (x n) l) atTop (nhds 0) := rfl

/-- Unfolding characterization of `PaperLib.SbMetric.ConvergesTo`. -/
@[grind =]
lemma convergesTo_iff {S : X → X → X → ℝ} {x : ℕ → X} {l : X} :
    ConvergesTo S x l ↔ Tendsto (fun n ↦ S (x n) (x n) l) atTop (nhds 0) := Iff.rfl

/-- Sequential convergence in $(X, S)$ agrees with `BMetric.ConvergesTo (inducedBMetric S)`. -/
lemma convergesTo_iff_bMetric {S : X → X → X → ℝ} {x : ℕ → X} {l : X} :
    ConvergesTo S x l ↔ BMetric.ConvergesTo (inducedBMetric S) x l := by
  simp [convergesTo_def, BMetric.convergesTo_def, inducedBMetric_apply]

/-- $\varepsilon$-$N$ characterization of sequential convergence in an $S_b$-metric space. -/
theorem IsSbMetric.convergesTo_iff_eps {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {x : ℕ → X} {l : X} :
    ConvergesTo S x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S (x n) (x n) l < ε := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS.nonneg (x n) (x n) l)] at hdist
    exact hdist
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS.nonneg (x n) (x n) l)]
    exact hN n hn

/-- Limits of convergent sequences in a symmetric $S_b$-metric space are unique. -/
theorem IsSbMetric.convergesTo_unique {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) {x : ℕ → X} {l₁ l₂ : X}
    (hl₁ : ConvergesTo S x l₁) (hl₂ : ConvergesTo S x l₂) : l₁ = l₂ :=
  (hS.isBMetric_two_mul hSymm).convergesTo_unique
    (convergesTo_iff_bMetric.mp hl₁) (convergesTo_iff_bMetric.mp hl₂)

/-- Shifting a sequence by $k$ steps preserves convergence in $(X, S)$. -/
theorem ConvergesTo.shift {S : X → X → X → ℝ} {x : ℕ → X} {l : X}
    (hx : ConvergesTo S x l) (k : ℕ) : ConvergesTo S (fun n ↦ x (n + k)) l :=
  hx.comp (tendsto_add_atTop_nat k)

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, S)$ is *Cauchy* if for every $\varepsilon > 0$
there exists $N \in \mathbb{N}$ such that $S(x_m, x_m, x_n) < \varepsilon$ for all $m, n \ge N$. -/
@[expose]
def IsCauchySeq (S : X → X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, S (x m) (x m) (x n) < ε

/-- Definitional unfolding of `PaperLib.SbMetric.IsCauchySeq`. -/
lemma isCauchySeq_def (S : X → X → X → ℝ) (x : ℕ → X) :
    IsCauchySeq S x = (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, S (x m) (x m) (x n) < ε) := rfl

/-- Unfolding characterization of `PaperLib.SbMetric.IsCauchySeq`. -/
@[grind =]
lemma isCauchySeq_iff {S : X → X → X → ℝ} {x : ℕ → X} :
    IsCauchySeq S x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, S (x m) (x m) (x n) < ε := Iff.rfl

/-- Cauchy sequences in $(X, S)$ agree with `BMetric.IsCauchySeq (inducedBMetric S)`. -/
lemma isCauchySeq_iff_bMetric {S : X → X → X → ℝ} {x : ℕ → X} :
    IsCauchySeq S x ↔ BMetric.IsCauchySeq (inducedBMetric S) x := by
  simp [isCauchySeq_def, BMetric.isCauchySeq_def, inducedBMetric_apply]

/-- Unconditional geometric-ratio Cauchy criterion in a symmetric $S_b$-metric space: if
$0 \le \gamma < 1$ and $S(x_{n+2}, x_{n+2}, x_{n+1}) \le \gamma S(x_{n+1}, x_{n+1}, x_n)$ for
all $n \in \mathbb{N}$, then $(x_n)_{n \in \mathbb{N}}$ is Cauchy (even when $b \gamma \ge 1$). -/
theorem IsSbMetric.isCauchySeq_of_ratio_lt_one {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → X}
    (hratio : ∀ n : ℕ, S (x (n + 2)) (x (n + 2)) (x (n + 1)) ≤
      γ * S (x (n + 1)) (x (n + 1)) (x n)) :
    IsCauchySeq S x := by
  rw [isCauchySeq_iff_bMetric]
  exact (hS.isBMetric_two_mul hSymm).isCauchySeq_of_ratio_lt_one hγ0 hγ1 (by
    simpa [inducedBMetric_apply] using hratio)

/-- A symmetric $S_b$-metric space $(X, S)$ is *complete* if every Cauchy sequence in $(X, S)$
converges to some point in $X$. -/
@[expose]
def IsComplete (S : X → X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, IsCauchySeq S x → ∃ l : X, ConvergesTo S x l

/-- Definitional unfolding of `PaperLib.SbMetric.IsComplete`. -/
lemma isComplete_def (S : X → X → X → ℝ) :
    IsComplete S = (∀ x : ℕ → X, IsCauchySeq S x → ∃ l : X, ConvergesTo S x l) := rfl

/-- Unfolding characterization of `PaperLib.SbMetric.IsComplete`. -/
@[grind =]
lemma isComplete_iff {S : X → X → X → ℝ} :
    IsComplete S ↔ ∀ x : ℕ → X, IsCauchySeq S x → ∃ l : X, ConvergesTo S x l := Iff.rfl

/-- Completeness of $(X, S)$ agrees with `BMetric.IsComplete (inducedBMetric S)`. -/
lemma isComplete_iff_bMetric {S : X → X → X → ℝ} :
    IsComplete S ↔ BMetric.IsComplete (inducedBMetric S) := by
  simp [isComplete_def, BMetric.isComplete_def, isCauchySeq_iff_bMetric, convergesTo_iff_bMetric]

end SequencesAndBalls

/-! ### Diameter, Boundedness, Limit Points, and Closed-Bounded Hyperspace $\mathcal{CB}(X)$ -/

section SubsetsAndHyperspace

variable {X : Type*}

/-- The $S_b$-diameter $D_m(K) = \sup \{S(h, u, v) \mid h, u, v \in K\}$ of a subset
$K \subseteq X$. -/
@[expose]
noncomputable def diam (S : X → X → X → ℝ) (K : Set X) : ℝ :=
  sSup {r : ℝ | ∃ h ∈ K, ∃ u ∈ K, ∃ v ∈ K, S h u v = r}

/-- Definitional unfolding of `PaperLib.SbMetric.diam`. -/
lemma diam_def (S : X → X → X → ℝ) (K : Set X) :
    diam S K = sSup {r : ℝ | ∃ h ∈ K, ∃ u ∈ K, ∃ v ∈ K, S h u v = r} := rfl

/-- A subset $K \subseteq X$ is *$S_b$-bounded* (`IsBoundedSet S K`) if $\{S(h, u, v) \mid
h, u, v \in K\}$ is bounded above in $\mathbb{R}$. -/
@[expose]
def IsBoundedSet (S : X → X → X → ℝ) (K : Set X) : Prop :=
  BddAbove {r : ℝ | ∃ h ∈ K, ∃ u ∈ K, ∃ v ∈ K, S h u v = r}

/-- Definitional unfolding of `PaperLib.SbMetric.IsBoundedSet`. -/
lemma isBoundedSet_def (S : X → X → X → ℝ) (K : Set X) :
    IsBoundedSet S K = BddAbove {r : ℝ | ∃ h ∈ K, ∃ u ∈ K, ∃ v ∈ K, S h u v = r} := rfl

/-- Unfolding characterization of `PaperLib.SbMetric.IsBoundedSet`. -/
@[grind =]
lemma isBoundedSet_iff {S : X → X → X → ℝ} {K : Set X} :
    IsBoundedSet S K ↔ BddAbove {r : ℝ | ∃ h ∈ K, ∃ u ∈ K, ∃ v ∈ K, S h u v = r} := Iff.rfl

/-- For nonempty subsets of a symmetric $S_b$-metric space, $S_b$-boundedness agrees with
`BMetric.IsBoundedSet (inducedBMetric S)`. -/
theorem IsSbMetric.isBoundedSet_iff_bMetric {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    {K : Set X} (hKne : K.Nonempty) :
    IsBoundedSet S K ↔ BMetric.IsBoundedSet (inducedBMetric S) K := by
  rw [isBoundedSet_iff, BMetric.isBoundedSet_iff]
  constructor
  · rintro ⟨M, hM⟩
    rcases hKne with ⟨x₀, hx₀⟩
    have hM0 : 0 ≤ M := (hS.self x₀).symm ▸ hM ⟨x₀, hx₀, x₀, hx₀, x₀, hx₀, rfl⟩
    refine ⟨M, hM0, fun x hx y hy ↦ ?_⟩
    rw [inducedBMetric_apply]
    exact hM ⟨x, hx, x, hx, y, hy, rfl⟩
  · rintro ⟨M, _, hM⟩
    rcases hKne with ⟨t, ht⟩
    refine ⟨b * (3 * M), ?_⟩
    rintro _ ⟨h, hh, u, hu, v, hv, rfl⟩
    have hht : S h h t ≤ M := by simpa [inducedBMetric_apply] using hM h hh t ht
    have hut : S u u t ≤ M := by simpa [inducedBMetric_apply] using hM u hu t ht
    have hvt : S v v t ≤ M := by simpa [inducedBMetric_apply] using hM v hv t ht
    calc
      S h u v ≤ b * (S h h t + S u u t + S v v t) := hS.triangle h u v t
      _ ≤ b * (3 * M) := mul_le_mul_of_nonneg_left (by linarith) hS.b_nonneg

/-- A point $x \in X$ is a *sequential limit point* of $K \subseteq X$ in $(X, S)$ if some
sequence in $K$ converges to $x$. -/
@[expose]
def IsLimitPoint (S : X → X → X → ℝ) (K : Set X) (x : X) : Prop :=
  ∃ seq : ℕ → X, (∀ n, seq n ∈ K) ∧ ConvergesTo S seq x

/-- Definitional unfolding of `PaperLib.SbMetric.IsLimitPoint`. -/
lemma isLimitPoint_def (S : X → X → X → ℝ) (K : Set X) (x : X) :
    IsLimitPoint S K x = ∃ seq : ℕ → X, (∀ n, seq n ∈ K) ∧ ConvergesTo S seq x := rfl

/-- Unfolding characterization of `PaperLib.SbMetric.IsLimitPoint`. -/
@[grind =]
lemma isLimitPoint_iff {S : X → X → X → ℝ} {K : Set X} {x : X} :
    IsLimitPoint S K x ↔ ∃ seq : ℕ → X, (∀ n, seq n ∈ K) ∧ ConvergesTo S seq x := Iff.rfl

/-- A subset $K \subseteq X$ is *closed* in $(X, S)$ if it contains all its sequential limit
points. -/
@[expose]
def IsClosedSet (S : X → X → X → ℝ) (K : Set X) : Prop :=
  ∀ x, IsLimitPoint S K x → x ∈ K

/-- Definitional unfolding of `PaperLib.SbMetric.IsClosedSet`. -/
lemma isClosedSet_def (S : X → X → X → ℝ) (K : Set X) :
    IsClosedSet S K = ∀ x, IsLimitPoint S K x → x ∈ K := rfl

/-- Unfolding characterization of `PaperLib.SbMetric.IsClosedSet`. -/
@[grind =]
lemma isClosedSet_iff {S : X → X → X → ℝ} {K : Set X} :
    IsClosedSet S K ↔ ∀ x, IsLimitPoint S K x → x ∈ K := Iff.rfl

/-- In a symmetric $S_b$-metric space, sequential closedness
`PaperLib.SbMetric.IsClosedSet S K` agrees with `BMetric.IsClosedSet (inducedBMetric S) K`. -/
theorem IsSbMetric.isClosedSet_iff_bMetric {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) {K : Set X} :
    IsClosedSet S K ↔ BMetric.IsClosedSet (inducedBMetric S) K := by
  rw [isClosedSet_iff, BMetric.isClosedSet_iff,
    (hS.isBMetric_two_mul hSymm).isClosed_inducedTopology_iff_seq]
  constructor
  · intro h seq l hmem hconv
    exact h l ⟨seq, hmem, convergesTo_iff_bMetric.mpr hconv⟩
  · rintro h l ⟨seq, hmem, hconv⟩
    exact h seq l hmem (convergesTo_iff_bMetric.mp hconv)

/-- A subset $K \subseteq X$ belongs to the hyperspace $\mathcal{CB}(X)$ (`IsClosedBoundedSet S K`)
if it is nonempty, closed in $(X, S)$, and $S_b$-bounded. -/
@[expose]
def IsClosedBoundedSet (S : X → X → X → ℝ) (K : Set X) : Prop :=
  K.Nonempty ∧ IsClosedSet S K ∧ IsBoundedSet S K

/-- Definitional unfolding of `PaperLib.SbMetric.IsClosedBoundedSet`. -/
lemma isClosedBoundedSet_def (S : X → X → X → ℝ) (K : Set X) :
    IsClosedBoundedSet S K = (K.Nonempty ∧ IsClosedSet S K ∧ IsBoundedSet S K) := rfl

/-- Unfolding characterization of `PaperLib.SbMetric.IsClosedBoundedSet`. -/
@[grind =]
lemma isClosedBoundedSet_iff {S : X → X → X → ℝ} {K : Set X} :
    IsClosedBoundedSet S K ↔ K.Nonempty ∧ IsClosedSet S K ∧ IsBoundedSet S K := Iff.rfl

/-- Every set in $\mathcal{CB}(X)$ is nonempty. -/
lemma IsClosedBoundedSet.nonempty {S : X → X → X → ℝ} {K : Set X} (hK : IsClosedBoundedSet S K) :
    K.Nonempty := hK.1

/-- Every set in $\mathcal{CB}(X)$ is closed in $(X, S)$. -/
lemma IsClosedBoundedSet.isClosedSet {S : X → X → X → ℝ} {K : Set X}
    (hK : IsClosedBoundedSet S K) : IsClosedSet S K := hK.2.1

/-- Every set in $\mathcal{CB}(X)$ is $S_b$-bounded. -/
lemma IsClosedBoundedSet.isBoundedSet {S : X → X → X → ℝ} {K : Set X}
    (hK : IsClosedBoundedSet S K) : IsBoundedSet S K := hK.2.2

/-- In a symmetric $S_b$-metric space, `PaperLib.SbMetric.IsClosedBoundedSet S K` agrees with
`BMetric.IsClosedBoundedSet (inducedBMetric S) K`. -/
theorem IsSbMetric.isClosedBoundedSet_iff_bMetric {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) {K : Set X} :
    IsClosedBoundedSet S K ↔ BMetric.IsClosedBoundedSet (inducedBMetric S) K := by
  rw [isClosedBoundedSet_iff, BMetric.isClosedBoundedSet_iff]
  refine ⟨fun ⟨hne, hcl, hbd⟩ ↦ ?_, fun ⟨hne, hcl, hbd⟩ ↦ ?_⟩
  · exact ⟨hne, (hS.isClosedSet_iff_bMetric hSymm).mp hcl,
      (hS.isBoundedSet_iff_bMetric hne).mp hbd⟩
  · exact ⟨hne, (hS.isClosedSet_iff_bMetric hSymm).mpr hcl,
      (hS.isBoundedSet_iff_bMetric hne).mpr hbd⟩

/-- Every singleton $\{x\}$ in a symmetric $S_b$-metric space belongs to $\mathcal{CB}(X)$. -/
theorem IsSbMetric.isClosedBoundedSet_singleton {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) (x : X) :
    IsClosedBoundedSet S ({x} : Set X) :=
  (hS.isClosedBoundedSet_iff_bMetric hSymm).mpr
    ((hS.isBMetric_two_mul hSymm).isClosedBoundedSet_singleton x)

/-- The bundled hyperspace $\mathcal{CB}(X)$ of nonempty closed bounded subsets of $(X, S)$. -/
@[ext]
structure ClosedBoundedSubsets {X : Type*} (S : X → X → X → ℝ) where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- Proof that `carrier` is nonempty, closed in $(X, S)$, and $S_b$-bounded. -/
  isClosedBoundedSet' : IsClosedBoundedSet S carrier

namespace ClosedBoundedSubsets

/-- `ClosedBoundedSubsets S` embeds into `Set X` via its underlying carrier. -/
instance instSetLike (S : X → X → X → ℝ) : SetLike (ClosedBoundedSubsets S) X where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Coercing a constructed `ClosedBoundedSubsets` recovers its underlying carrier set. -/
@[simp, norm_cast]
lemma coe_mk {S : X → X → X → ℝ} (A : Set X) (hA : IsClosedBoundedSet S A) :
    ((mk A hA : ClosedBoundedSubsets S) : Set X) = A := rfl

/-- The underlying set of a member of `ClosedBoundedSubsets S` satisfies `IsClosedBoundedSet S`. -/
lemma isClosedBoundedSet {S : X → X → X → ℝ} (A : ClosedBoundedSubsets S) :
    IsClosedBoundedSet S (A : Set X) := A.isClosedBoundedSet'

/-- Every member of `ClosedBoundedSubsets S` is nonempty. -/
lemma nonempty {S : X → X → X → ℝ} (A : ClosedBoundedSubsets S) : (A : Set X).Nonempty :=
  A.isClosedBoundedSet'.nonempty

/-- Every member of `ClosedBoundedSubsets S` is closed. -/
lemma isClosedSet {S : X → X → X → ℝ} (A : ClosedBoundedSubsets S) : IsClosedSet S (A : Set X) :=
  A.isClosedBoundedSet'.isClosedSet

/-- Every member of `ClosedBoundedSubsets S` is bounded. -/
lemma isBoundedSet {S : X → X → X → ℝ} (A : ClosedBoundedSubsets S) : IsBoundedSet S (A : Set X) :=
  A.isClosedBoundedSet'.isBoundedSet

/-- Coercion to `BMetric.ClosedBoundedSubsets (inducedBMetric S)` in a symmetric $S_b$-metric
space. -/
@[expose]
def toBMetric {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (hSymm : IsSymmetric S)
    (A : ClosedBoundedSubsets S) : BMetric.ClosedBoundedSubsets (inducedBMetric S) :=
  ⟨A, (hS.isClosedBoundedSet_iff_bMetric hSymm).mp A.isClosedBoundedSet⟩

/-- Coercing `toBMetric` back to `Set X` leaves the underlying subset unchanged. -/
@[simp]
lemma coe_toBMetric {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (hSymm : IsSymmetric S)
    (A : ClosedBoundedSubsets S) :
    ((toBMetric hS hSymm A : BMetric.ClosedBoundedSubsets _) : Set X) = (A : Set X) := rfl

/-- The singleton $\{x\}$ as an element of `ClosedBoundedSubsets S`. -/
@[expose]
def singleton {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (hSymm : IsSymmetric S)
    (x : X) : ClosedBoundedSubsets S :=
  ⟨{x}, hS.isClosedBoundedSet_singleton hSymm x⟩

/-- Definitional unfolding of `ClosedBoundedSubsets.singleton`. -/
lemma singleton_def {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (hSymm : IsSymmetric S)
    (x : X) : singleton hS hSymm x = ⟨{x}, hS.isClosedBoundedSet_singleton hSymm x⟩ := rfl

/-- Carrier set of `ClosedBoundedSubsets.singleton`. -/
@[simp, grind =]
lemma coe_singleton {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S) (hSymm : IsSymmetric S)
    (x : X) : ((singleton hS hSymm x : ClosedBoundedSubsets S) : Set X) = {x} := rfl

end ClosedBoundedSubsets

end SubsetsAndHyperspace

/-! ### Point-to-Set Distance $D_b(h, R)$ and Generalized Hausdorff $S_b$-Metric $H_b(P, Q, R)$ -/

section HausdorffSbMetric

variable {X : Type*}

/-- Point-to-set distance $D_b(h, R) = \inf \{S(h, h, r) \mid r \in R\}$ in $(X, S)$. -/
@[expose]
noncomputable def ptSetDist (S : X → X → X → ℝ) (h : X) (R : Set X) : ℝ :=
  sInf ((fun r ↦ S h h r) '' R)

/-- Definitional unfolding of `PaperLib.SbMetric.ptSetDist`. -/
lemma ptSetDist_def (S : X → X → X → ℝ) (h : X) (R : Set X) :
    ptSetDist S h R = sInf ((fun r ↦ S h h r) '' R) := rfl

/-- Point-to-set distance $D_b(h, R)$ agrees with `BMetric.ptSetDist (inducedBMetric S) h R`. -/
lemma ptSetDist_eq_bMetric (S : X → X → X → ℝ) (h : X) (R : Set X) :
    ptSetDist S h R = BMetric.ptSetDist (inducedBMetric S) h R := by
  simp [ptSetDist_def, BMetric.ptSetDist_def, inducedBMetric_apply]

/-- Point-to-set distance $D_b(h, R)$ is nonnegative for every nonempty $R \subseteq X$. -/
theorem IsSbMetric.ptSetDist_nonneg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) (h : X) {R : Set X} (hR : R.Nonempty) :
    0 ≤ ptSetDist S h R := by
  rw [ptSetDist_eq_bMetric]
  exact (hS.isBMetric_two_mul hSymm).ptSetDist_nonneg h hR

/-- For every $r \in R$, $D_b(h, R) \le S(h, h, r)$. -/
theorem IsSbMetric.ptSetDist_le_of_mem {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) (h : X) {R : Set X} {r : X} (hr : r ∈ R) :
    ptSetDist S h R ≤ S h h r := by
  rw [ptSetDist_eq_bMetric]
  exact (hS.isBMetric_two_mul hSymm).ptSetDist_le_of_mem h hr

/-- If $R$ is nonempty and $D_b(h, R) < c$, then there exists $r \in R$ with $S(h, h, r) < c$. -/
theorem IsSbMetric.exists_lt_of_ptSetDist_lt {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) {h : X} {R : Set X} (hR : R.Nonempty) {c : ℝ}
    (hc : ptSetDist S h R < c) : ∃ r ∈ R, S h h r < c := by
  rw [ptSetDist_eq_bMetric] at hc
  simpa [inducedBMetric_apply] using
    (hS.isBMetric_two_mul hSymm).exists_dist_lt_of_ptSetDist_lt hR hc

/-- Zero-distance membership criterion for closed-bounded subsets of a symmetric $S_b$-metric
space: for $R \in \mathcal{CB}(X)$, $h \in R \iff D_b(h, R) = 0$. -/
theorem IsClosedBoundedSet.mem_iff_ptSetDist_eq_zero {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) {R : Set X}
    (hR : IsClosedBoundedSet S R) {h : X} :
    h ∈ R ↔ ptSetDist S h R = 0 := by
  rw [ptSetDist_eq_bMetric]
  exact ((hS.isClosedBoundedSet_iff_bMetric hSymm).mp hR).mem_iff_ptSetDist_eq_zero
    (hS.isBMetric_two_mul hSymm)

/-- Distance to a singleton satisfies $D_b(h, \{y\}) = S(h, h, y)$. -/
@[simp]
lemma ptSetDist_singleton (S : X → X → X → ℝ) (h y : X) :
    ptSetDist S h ({y} : Set X) = S h h y := by
  simp [ptSetDist_def]

/-- Closed common $\varepsilon$-neighborhood $N(\varepsilon, P, R) =
\{h \in X \mid D_b(h, P) \le \varepsilon \wedge D_b(h, R) \le \varepsilon\}$. -/
@[expose]
def commonClosedNhd (S : X → X → X → ℝ) (ε : ℝ) (P R : Set X) : Set X :=
  {h | ptSetDist S h P ≤ ε ∧ ptSetDist S h R ≤ ε}

/-- Definitional unfolding of `PaperLib.SbMetric.commonClosedNhd`. -/
lemma commonClosedNhd_def (S : X → X → X → ℝ) (ε : ℝ) (P R : Set X) :
    commonClosedNhd S ε P R = {h | ptSetDist S h P ≤ ε ∧ ptSetDist S h R ≤ ε} := rfl

/-- Membership criterion for `PaperLib.SbMetric.commonClosedNhd`. -/
@[simp, grind =]
lemma mem_commonClosedNhd_iff {S : X → X → X → ℝ} {ε : ℝ} {P R : Set X} {h : X} :
    h ∈ commonClosedNhd S ε P R ↔ ptSetDist S h P ≤ ε ∧ ptSetDist S h R ≤ ε := Iff.rfl

/-- Admissible positive radius set
$\mathcal{M}(P, R, Q) = \{\varepsilon > 0 \mid P \subseteq N(\varepsilon, R, Q) \wedge
R \subseteq N(\varepsilon, P, Q) \wedge Q \subseteq N(\varepsilon, P, R)\}$. -/
@[expose]
def hausdorffRadii (S : X → X → X → ℝ) (P R Q : Set X) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ P ⊆ commonClosedNhd S ε R Q ∧
    R ⊆ commonClosedNhd S ε P Q ∧ Q ⊆ commonClosedNhd S ε P R}

/-- Definitional unfolding of `PaperLib.SbMetric.hausdorffRadii`. -/
lemma hausdorffRadii_def (S : X → X → X → ℝ) (P R Q : Set X) :
    hausdorffRadii S P R Q = {ε : ℝ | 0 < ε ∧ P ⊆ commonClosedNhd S ε R Q ∧
      R ⊆ commonClosedNhd S ε P Q ∧ Q ⊆ commonClosedNhd S ε P R} := rfl

/-- Membership criterion for `PaperLib.SbMetric.hausdorffRadii`. -/
@[grind =]
lemma mem_hausdorffRadii_iff {S : X → X → X → ℝ} {P R Q : Set X} {ε : ℝ} :
    ε ∈ hausdorffRadii S P R Q ↔ 0 < ε ∧ P ⊆ commonClosedNhd S ε R Q ∧
      R ⊆ commonClosedNhd S ε P Q ∧ Q ⊆ commonClosedNhd S ε P R := Iff.rfl

/-- The generalized Hausdorff $S_b$-metric $H_b(P, Q, R)$ on subsets of $(X, S)$, defined by the
six-supremum minimax formula
$\max\{\max(\sup_{p \in P} D_b(p, R), \sup_{p \in P} D_b(p, Q)),
\max(\sup_{r \in R} D_b(r, P), \sup_{r \in R} D_b(r, Q)),
\max(\sup_{q \in Q} D_b(q, P), \sup_{q \in Q} D_b(q, R))\}$. -/
@[expose]
noncomputable def hausdorffSbDist (S : X → X → X → ℝ) (P Q R : Set X) : ℝ :=
  max
    (max (sSup ((fun p ↦ ptSetDist S p R) '' P)) (sSup ((fun p ↦ ptSetDist S p Q) '' P)))
    (max
      (max (sSup ((fun r ↦ ptSetDist S r P) '' R)) (sSup ((fun r ↦ ptSetDist S r Q) '' R)))
      (max (sSup ((fun q ↦ ptSetDist S q P) '' Q)) (sSup ((fun q ↦ ptSetDist S q R) '' Q))))

/-- Definitional unfolding of `PaperLib.SbMetric.hausdorffSbDist`. -/
lemma hausdorffSbDist_def (S : X → X → X → ℝ) (P Q R : Set X) :
    hausdorffSbDist S P Q R =
      max
        (max (sSup ((fun p ↦ ptSetDist S p R) '' P)) (sSup ((fun p ↦ ptSetDist S p Q) '' P)))
        (max
          (max (sSup ((fun r ↦ ptSetDist S r P) '' R)) (sSup ((fun r ↦ ptSetDist S r Q) '' R)))
          (max (sSup ((fun q ↦ ptSetDist S q P) '' Q)) (sSup ((fun q ↦ ptSetDist S q R) '' Q)))) :=
  rfl

/-- $H_b(P, Q, R)$ equals the maximum of the three pairwise Hausdorff–Pompeiu distances
$h_d(P, Q)$, $h_d(Q, R)$, and $h_d(P, R)$ with respect to $d = \mathrm{inducedBMetric}\ S$. -/
theorem hausdorffSbDist_eq_max_hausdorffPompeiuDist (S : X → X → X → ℝ) (P Q R : Set X) :
    hausdorffSbDist S P Q R =
      max (BMetric.hausdorffPompeiuDist (inducedBMetric S) P Q)
        (max (BMetric.hausdorffPompeiuDist (inducedBMetric S) Q R)
          (BMetric.hausdorffPompeiuDist (inducedBMetric S) P R)) := by
  have hconv : ∀ A B : Set X,
      sSup ((fun a ↦ ptSetDist S a B) '' A) =
        sSup ((fun a ↦ BMetric.ptSetDist (inducedBMetric S) a B) '' A) := by
    intro A B
    congr 1
  rw [hausdorffSbDist_def, BMetric.hausdorffPompeiuDist_def, BMetric.hausdorffPompeiuDist_def,
    BMetric.hausdorffPompeiuDist_def, hconv P R, hconv P Q, hconv R P, hconv R Q, hconv Q P,
    hconv Q R]
  ac_rfl

/-- Diagonal specialization: for closed-bounded sets $P, R \in \mathcal{CB}(X)$,
$H_b(P, P, R) = h_d(P, R)$. -/
theorem IsSbMetric.hausdorffSbDist_diag_left {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) {P R : Set X}
    (hP : IsClosedBoundedSet S P) (hR : IsClosedBoundedSet S R) :
    hausdorffSbDist S P P R = BMetric.hausdorffPompeiuDist (inducedBMetric S) P R := by
  have hd := hS.isBMetric_two_mul hSymm
  have hPb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hP
  have hRb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hR
  rw [hausdorffSbDist_eq_max_hausdorffPompeiuDist,
    hd.hausdorffPompeiuDist_self hPb.nonempty hPb.isBoundedSet,
    max_self,
    max_eq_right (hd.hausdorffPompeiuDist_nonneg hPb.nonempty hPb.isBoundedSet hRb.nonempty)]

/-- Upper-bound characterization of $H_b(P, Q, R)$ on closed-bounded subsets. -/
theorem IsSbMetric.hausdorffSbDist_le_iff {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) {P Q R : Set X}
    (hP : IsClosedBoundedSet S P) (hQ : IsClosedBoundedSet S Q) (hR : IsClosedBoundedSet S R)
    {c : ℝ} :
    hausdorffSbDist S P Q R ≤ c ↔
      (∀ p ∈ P, ptSetDist S p R ≤ c) ∧ (∀ p ∈ P, ptSetDist S p Q ≤ c) ∧
      (∀ r ∈ R, ptSetDist S r P ≤ c) ∧ (∀ r ∈ R, ptSetDist S r Q ≤ c) ∧
      (∀ q ∈ Q, ptSetDist S q P ≤ c) ∧ (∀ q ∈ Q, ptSetDist S q R ≤ c) := by
  have hd := hS.isBMetric_two_mul hSymm
  have hPb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hP
  have hQb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hQ
  have hRb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hR
  rw [hausdorffSbDist_eq_max_hausdorffPompeiuDist, max_le_iff, max_le_iff,
    hd.hausdorffPompeiuDist_le_iff hPb.nonempty hPb.isBoundedSet hQb.nonempty hQb.isBoundedSet,
    hd.hausdorffPompeiuDist_le_iff hQb.nonempty hQb.isBoundedSet hRb.nonempty hRb.isBoundedSet,
    hd.hausdorffPompeiuDist_le_iff hPb.nonempty hPb.isBoundedSet hRb.nonempty hRb.isBoundedSet]
  simp only [ptSetDist_eq_bMetric]
  tauto

/-- Nonnegativity of $H_b(P, Q, R)$ on $\mathcal{CB}(X)$. -/
theorem IsSbMetric.hausdorffSbDist_nonneg {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) {P Q : Set X} (R : Set X)
    (hP : IsClosedBoundedSet S P) (hQ : IsClosedBoundedSet S Q) :
    0 ≤ hausdorffSbDist S P Q R := by
  have hd := hS.isBMetric_two_mul hSymm
  have hPb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hP
  have hQb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hQ
  rw [hausdorffSbDist_eq_max_hausdorffPompeiuDist]
  exact (hd.hausdorffPompeiuDist_nonneg hPb.nonempty hPb.isBoundedSet hQb.nonempty).trans
    (le_max_left _ _)

/-- $H_b(P, Q, R) = 0$ if and only if $P = Q = R$ for $P, Q, R \in \mathcal{CB}(X)$. -/
theorem IsSbMetric.hausdorffSbDist_eq_zero_iff {b : ℝ} {S : X → X → X → ℝ} (hS : IsSbMetric b S)
    (hSymm : IsSymmetric S) {P Q R : Set X}
    (hP : IsClosedBoundedSet S P) (hQ : IsClosedBoundedSet S Q) (hR : IsClosedBoundedSet S R) :
    hausdorffSbDist S P Q R = 0 ↔ P = Q ∧ Q = R := by
  have hd := hS.isBMetric_two_mul hSymm
  have hPb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hP
  have hQb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hQ
  have hRb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hR
  constructor
  · intro h0
    have hle : hausdorffSbDist S P Q R ≤ 0 := h0.le
    rw [hausdorffSbDist_eq_max_hausdorffPompeiuDist, max_le_iff, max_le_iff] at hle
    have hPQ0 : BMetric.hausdorffPompeiuDist (inducedBMetric S) P Q = 0 :=
      le_antisymm hle.1 (hd.hausdorffPompeiuDist_nonneg hPb.nonempty hPb.isBoundedSet hQb.nonempty)
    have hQR0 : BMetric.hausdorffPompeiuDist (inducedBMetric S) Q R = 0 :=
      le_antisymm hle.2.1
        (hd.hausdorffPompeiuDist_nonneg hQb.nonempty hQb.isBoundedSet hRb.nonempty)
    exact ⟨(hd.hausdorffPompeiuDist_eq_zero_iff hPb hQb).mp hPQ0,
      (hd.hausdorffPompeiuDist_eq_zero_iff hQb hRb).mp hQR0⟩
  · rintro ⟨rfl, rfl⟩
    rw [hS.hausdorffSbDist_diag_left hSymm hP hP]
    exact hd.hausdorffPompeiuDist_self hPb.nonempty hPb.isBoundedSet

/-- Sharp relaxed $S_b$-triangle inequality for $H_b$ with constant $3 b$:
$H_b(P, Q, R) \le 3 b (H_b(P, P, M) + H_b(Q, Q, M) + H_b(R, R, M))$. -/
theorem IsSbMetric.hausdorffSbDist_triangle_three_mul {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) {P Q R M : Set X}
    (hP : IsClosedBoundedSet S P) (hQ : IsClosedBoundedSet S Q)
    (hR : IsClosedBoundedSet S R) (hM : IsClosedBoundedSet S M) :
    hausdorffSbDist S P Q R ≤
      (3 * b) * (hausdorffSbDist S P P M + hausdorffSbDist S Q Q M + hausdorffSbDist S R R M) := by
  have hd := hS.isBMetric_three_halves_mul hSymm
  have hPb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hP
  have hQb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hQ
  have hRb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hR
  have hMb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hM
  rw [hausdorffSbDist_eq_max_hausdorffPompeiuDist,
    hS.hausdorffSbDist_diag_left hSymm hP hM,
    hS.hausdorffSbDist_diag_left hSymm hQ hM,
    hS.hausdorffSbDist_diag_left hSymm hR hM]
  have hPQ : BMetric.hausdorffPompeiuDist (inducedBMetric S) P Q ≤
      (3 / 2 * b) * (BMetric.hausdorffPompeiuDist (inducedBMetric S) P M +
        BMetric.hausdorffPompeiuDist (inducedBMetric S) Q M) := by
    rw [BMetric.hausdorffPompeiuDist_symm (inducedBMetric S) Q M]
    exact hd.hausdorffPompeiuDist_triangle hPb.nonempty hPb.isBoundedSet
      hQb.nonempty hQb.isBoundedSet hMb.nonempty hMb.isBoundedSet
  have hQR : BMetric.hausdorffPompeiuDist (inducedBMetric S) Q R ≤
      (3 / 2 * b) * (BMetric.hausdorffPompeiuDist (inducedBMetric S) Q M +
        BMetric.hausdorffPompeiuDist (inducedBMetric S) R M) := by
    rw [BMetric.hausdorffPompeiuDist_symm (inducedBMetric S) R M]
    exact hd.hausdorffPompeiuDist_triangle hQb.nonempty hQb.isBoundedSet
      hRb.nonempty hRb.isBoundedSet hMb.nonempty hMb.isBoundedSet
  have hPR : BMetric.hausdorffPompeiuDist (inducedBMetric S) P R ≤
      (3 / 2 * b) * (BMetric.hausdorffPompeiuDist (inducedBMetric S) P M +
        BMetric.hausdorffPompeiuDist (inducedBMetric S) R M) := by
    rw [BMetric.hausdorffPompeiuDist_symm (inducedBMetric S) R M]
    exact hd.hausdorffPompeiuDist_triangle hPb.nonempty hPb.isBoundedSet
      hRb.nonempty hRb.isBoundedSet hMb.nonempty hMb.isBoundedSet
  set dPM := BMetric.hausdorffPompeiuDist (inducedBMetric S) P M
  set dQM := BMetric.hausdorffPompeiuDist (inducedBMetric S) Q M
  set dRM := BMetric.hausdorffPompeiuDist (inducedBMetric S) R M
  have hdPM : 0 ≤ dPM := hd.hausdorffPompeiuDist_nonneg hPb.nonempty hPb.isBoundedSet hMb.nonempty
  have hdQM : 0 ≤ dQM := hd.hausdorffPompeiuDist_nonneg hQb.nonempty hQb.isBoundedSet hMb.nonempty
  have hdRM : 0 ≤ dRM := hd.hausdorffPompeiuDist_nonneg hRb.nonempty hRb.isBoundedSet hMb.nonempty
  have hb0 : 0 ≤ b := hS.b_nonneg
  refine max_le ?_ (max_le ?_ ?_) <;> nlinarith

/-- Relaxed $S_b$-triangle inequality for $H_b$ with constant $4 b$:
$H_b(P, Q, R) \le 4 b (H_b(P, P, M) + H_b(Q, Q, M) + H_b(R, R, M))$. -/
theorem IsSbMetric.hausdorffSbDist_triangle_four_mul {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) {P Q R M : Set X}
    (hP : IsClosedBoundedSet S P) (hQ : IsClosedBoundedSet S Q)
    (hR : IsClosedBoundedSet S R) (hM : IsClosedBoundedSet S M) :
    hausdorffSbDist S P Q R ≤
      (4 * b) * (hausdorffSbDist S P P M + hausdorffSbDist S Q Q M + hausdorffSbDist S R R M) := by
  have h3 := hS.hausdorffSbDist_triangle_three_mul hSymm hP hQ hR hM
  have hsum : 0 ≤ hausdorffSbDist S P P M + hausdorffSbDist S Q Q M + hausdorffSbDist S R R M :=
    add_nonneg (add_nonneg (hS.hausdorffSbDist_nonneg hSymm M hP hP)
      (hS.hausdorffSbDist_nonneg hSymm M hQ hQ)) (hS.hausdorffSbDist_nonneg hSymm M hR hR)
  have hb0 : 0 ≤ b := hS.b_nonneg
  nlinarith

/-- On $\mathcal{CB}(X)$, the generalized Hausdorff function $H_b$ is an $S_b$-metric with
constant $3 b$. -/
theorem IsSbMetric.isSbMetric_three_mul_hausdorffSbDist {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) :
    IsSbMetric (3 * b)
      (fun P Q R : ClosedBoundedSubsets S ↦ hausdorffSbDist S P Q R) := by
  refine ⟨by linarith [hS.one_le],
    fun P Q R ↦ hS.hausdorffSbDist_nonneg hSymm R P.isClosedBoundedSet Q.isClosedBoundedSet,
    fun P Q R ↦ ?_,
    fun P Q R M ↦ hS.hausdorffSbDist_triangle_three_mul hSymm P.isClosedBoundedSet
      Q.isClosedBoundedSet R.isClosedBoundedSet M.isClosedBoundedSet⟩
  rw [hS.hausdorffSbDist_eq_zero_iff hSymm P.isClosedBoundedSet Q.isClosedBoundedSet
    R.isClosedBoundedSet, SetLike.coe_set_eq, SetLike.coe_set_eq]

/-- On $\mathcal{CB}(X)$, the generalized Hausdorff function $H_b$ is an $S_b$-metric with
constant $4 b$. -/
theorem IsSbMetric.isSbMetric_four_mul_hausdorffSbDist {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) :
    IsSbMetric (4 * b)
      (fun P Q R : ClosedBoundedSubsets S ↦ hausdorffSbDist S P Q R) :=
  (hS.isSbMetric_three_mul_hausdorffSbDist hSymm).mono_const (by linarith [hS.one_le])

/-- The generalized Hausdorff $S_b$-metric $H_b$ on $\mathcal{CB}(X)$ is diagonally symmetric:
$H_b(P, P, R) = H_b(R, R, P)$. -/
theorem IsSbMetric.isSymmetric_hausdorffSbDist {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) :
    IsSymmetric (fun P Q R : ClosedBoundedSubsets S ↦ hausdorffSbDist S P Q R) := by
  intro P R
  dsimp only
  rw [hS.hausdorffSbDist_diag_left hSymm P.isClosedBoundedSet R.isClosedBoundedSet,
    hS.hausdorffSbDist_diag_left hSymm R.isClosedBoundedSet P.isClosedBoundedSet,
    BMetric.hausdorffPompeiuDist_symm]

/-- Infimal characterization of $H_b$: for all $P, R, Q \in \mathcal{CB}(X)$,
$H_b(P, R, Q) = \inf \mathcal{M}(P, R, Q)$. -/
theorem IsSbMetric.hausdorffSbDist_eq_sInf_hausdorffRadii {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) {P R Q : Set X}
    (hP : IsClosedBoundedSet S P) (hR : IsClosedBoundedSet S R) (hQ : IsClosedBoundedSet S Q) :
    hausdorffSbDist S P R Q = sInf (hausdorffRadii S P R Q) := by
  set H := hausdorffSbDist S P R Q
  have hH0 : 0 ≤ H := hS.hausdorffSbDist_nonneg hSymm Q hP hR
  have hbdd : BddBelow (hausdorffRadii S P R Q) := ⟨0, fun _ hε ↦ hε.1.le⟩
  have hmem_of_gt : ∀ {ε : ℝ}, H < ε → ε ∈ hausdorffRadii S P R Q := by
    intro ε hε
    have hle : H ≤ ε := hε.le
    rw [hS.hausdorffSbDist_le_iff hSymm hP hR hQ] at hle
    rcases hle with ⟨hPQ, hPR, hQP, hQR, hRP, hRQ⟩
    exact ⟨lt_of_le_of_lt hH0 hε,
      fun p hp ↦ ⟨hPR p hp, hPQ p hp⟩,
      fun r hr ↦ ⟨hRP r hr, hRQ r hr⟩,
      fun q hq ↦ ⟨hQP q hq, hQR q hq⟩⟩
  have hne : (hausdorffRadii S P R Q).Nonempty := ⟨H + 1, hmem_of_gt (by linarith)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne fun ε hε ↦ ?_
    rcases hε with ⟨_, hsubP, hsubR, hsubQ⟩
    rw [hS.hausdorffSbDist_le_iff hSymm hP hR hQ]
    refine ⟨fun p hp ↦ (hsubP hp).2, fun p hp ↦ (hsubP hp).1,
      fun q hq ↦ (hsubQ hq).1, fun q hq ↦ (hsubQ hq).2,
      fun r hr ↦ (hsubR hr).1, fun r hr ↦ (hsubR hr).2⟩
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    exact csInf_le hbdd (hmem_of_gt (by linarith))

/-- Nadler-type point selection for $H_b$: for $P, R \in \mathcal{CB}(X)$, $p \in P$, and
$\delta > 0$, there exists $r \in R$ such that $S(p, p, r) < H_b(P, P, R) + \delta$. -/
theorem IsSbMetric.exists_mem_lt_of_hausdorffSbDist_lt {b : ℝ} {S : X → X → X → ℝ}
    (hS : IsSbMetric b S) (hSymm : IsSymmetric S) {P R : Set X}
    (hP : IsClosedBoundedSet S P) (hR : IsClosedBoundedSet S R) {p : X} (hp : p ∈ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ R, S p p r < hausdorffSbDist S P P R + δ := by
  have hd := hS.isBMetric_two_mul hSymm
  have hPb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hP
  have hRb := (hS.isClosedBoundedSet_iff_bMetric hSymm).mp hR
  have hpt : ptSetDist S p R < hausdorffSbDist S P P R + δ := by
    rw [ptSetDist_eq_bMetric, hS.hausdorffSbDist_diag_left hSymm hP hR]
    exact lt_of_le_of_lt (hd.ptSetDist_le_hausdorffPompeiuDist hPb.isBoundedSet hRb.nonempty hp)
      (by linarith)
  exact hS.exists_lt_of_ptSetDist_lt hSymm hR.nonempty hpt

end HausdorffSbMetric

/-! ### Non-Vacuity and Separating Witnesses on $(\mathbb{R}, \mathrm{absLinearSMetric})$ -/

section Witnesses

/-- Positive witness on $(\mathbb{R}, \mathrm{absLinearSMetric})$: singletons $\{x\}$ belong to
$\mathcal{CB}(\mathbb{R})$. -/
theorem isClosedBoundedSet_singleton_absLinearSMetric (x : ℝ) :
    IsClosedBoundedSet absLinearSMetric ({x} : Set ℝ) :=
  isSMetric_absLinearSMetric.isSbMetric.isClosedBoundedSet_singleton
    isSMetric_absLinearSMetric.isSymmetric x

/-- Negative witness on $(\mathbb{R}, \mathrm{absLinearSMetric})$: the whole real line is not
$S_b$-bounded, so $\mathbb{R} \notin \mathcal{CB}(\mathbb{R})$. -/
theorem not_isClosedBoundedSet_univ_absLinearSMetric :
    ¬ IsClosedBoundedSet absLinearSMetric (univ : Set ℝ) := by
  intro h
  rcases h.isBoundedSet with ⟨M, hM⟩
  have hle : absLinearSMetric 0 0 (|M| + 2) ≤ M :=
    hM ⟨0, trivial, 0, trivial, |M| + 2, trivial, rfl⟩
  rw [absLinearSMetric_diag] at hle
  have habs : |0 - (|M| + 2)| = |M| + 2 := by
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
  rw [habs] at hle
  linarith [le_abs_self M, abs_nonneg M]

/-- Concrete evaluation on $(\mathbb{R}, \mathrm{absLinearSMetric})$: the generalized Hausdorff
$S_b$-distance between $\{0\}$, $\{1\}$, and $\{2\}$ equals $4$. -/
theorem hausdorffSbDist_singletons_absLinearSMetric :
    hausdorffSbDist absLinearSMetric ({0} : Set ℝ) ({1} : Set ℝ) ({2} : Set ℝ) = 4 := by
  simp [hausdorffSbDist_def, ptSetDist_singleton]
  norm_num

end Witnesses

end PaperLib.SbMetric
