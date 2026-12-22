module

public import PaperLib.Topology.BMetricSpace.InducedTopology
public import PaperLib.Topology.MetricSpace.SuprametricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Sequential Continuity, Short-Step Chains, and Induced Topology on $b$-Suprametric Spaces

Building on `PaperLib.Topology.MetricSpace.SuprametricSpace.Basic` and
`PaperLib.Topology.BMetricSpace.InducedTopology`, this module develops sequential continuity of
generalized distances, sequential limits and the ball-generated topology $\tau_d$
(`BMetric.inducedTopology`) on $b$-suprametric spaces, and automatic sequential joint continuity
across strong $b$-suprametrics and interpolative metrics:

1. **Sequential separate and joint continuity**: Cobzaș–Czerwik sequential separate continuity
   (`PaperLib.BMetric.IsSeqSeparatelyContinuous`) and sequential joint continuity
   (`PaperLib.BMetric.IsSeqJointlyContinuous`) of distance functions, symmetric left-variable
   convergence, and reduction of separate continuity to joint continuity via constant sequences.
2. **Sequential limits, short-step chains, and induced topology on $b$-suprametrics**: shift
   invariance of convergence, semimetric convergence helpers, uniqueness of sequential limits,
   Cauchyness of convergent sequences, boundedness of Cauchy ranges, the short-step iterated chain
   bound `PaperLib.BMetric.IsBSuprametric.dist_le_sum_pow_succ_mul_of_step_le_one`, open-ball
   neighborhood membership `PaperLib.BMetric.IsBSuprametric.bBall_mem_nhds_inducedTopology`, and
   sequential characterizations of $\tau_d$-convergence, $\tau_d$-closed sets, and
   $\tau_d$-continuous mappings into $X$ and $\mathbb{R}$.
3. **Automatic sequential joint continuity vs. discontinuous $b$-metrics**: automatic sequential
   joint and separate continuity for strong $b$-suprametrics, suprametrics, strong $b$-metrics,
   nonnegative interpolative metrics, and interpolative metrics, contrasted against failure of
   sequential separate continuity for `BMetric.discontBMetric`.

## Main definitions

- `PaperLib.BMetric.IsSeqSeparatelyContinuous`: Cobzaș–Czerwik sequential separate continuity of a
  distance function.
- `PaperLib.BMetric.IsSeqJointlyContinuous`: Cobzaș–Czerwik sequential joint continuity of a
  distance function.

## Main results

- `PaperLib.BMetric.IsSemiMetric.isSeqSeparatelyContinuous_of_isSeqJointlyContinuous`,
  `PaperLib.BMetric.convergesTo_add_iff`, `PaperLib.BMetric.IsBSuprametric.convergesTo_unique`,
  `PaperLib.BMetric.IsBSuprametric.isCauchySeq_of_convergesTo`,
  `PaperLib.BMetric.IsBSuprametric.isBoundedSet_range_of_isCauchySeq`.
- `PaperLib.BMetric.IsBSuprametric.dist_le_sum_pow_succ_mul_of_step_le_one`,
  `PaperLib.BMetric.IsBSuprametric.bBall_mem_nhds_inducedTopology`,
  `PaperLib.BMetric.IsBSuprametric.tendsto_inducedTopology_iff_convergesTo`,
  `PaperLib.BMetric.IsBSuprametric.isClosed_inducedTopology_iff_seq`,
  `PaperLib.BMetric.IsBSuprametric.continuous_inducedTopology_iff_seq`,
  `PaperLib.BMetric.IsBSuprametric.continuous_real_inducedTopology_iff_seq`,
  `PaperLib.BMetric.IsBSuprametric.isSeqSeparatelyContinuous_iff_continuous_inducedTopology`,
  `PaperLib.BMetric.IsBSuprametric.isOpen_bBall_of_isSeqSeparatelyContinuous`.
- `PaperLib.BMetric.IsStrongBSuprametric.isSeqJointlyContinuous`,
  `PaperLib.BMetric.IsSuprametric.isSeqJointlyContinuous`,
  `PaperLib.BMetric.IsStrongBMetric.isSeqJointlyContinuous`,
  `PaperLib.BMetric.IsNonnegInterpolativeMetric.isSeqJointlyContinuous`,
  `PaperLib.BMetric.IsInterpolativeMetric.isSeqJointlyContinuous`,
  `PaperLib.BMetric.not_isSeqSeparatelyContinuous_discontBMetric`.

## References

- M. Berzig, *First Results in Suprametric Spaces with Applications*, Mediterranean Journal of
  Mathematics (2022), DOI: 10.1007/s00009-022-02148-6.
- M. Berzig, *Nonlinear contraction in $b$-suprametric spaces*, The Journal of Analysis (2024),
  DOI: 10.1007/s41478-024-00732-5.
- S. Czerwik, *Nonlinear set-valued contraction mappings in $b$-metric spaces*, Mathematica
  Bohemica (1998).
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin (1989),
  ISBN: 3-88538-006-4.
- W. A. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, Cham (2014),
  DOI: 10.1007/978-3-319-10927-5.
* Hassan Khandani, *Interpolative Metrics Are Not New: A Study of Generalized Contractions in
  b-Suprametric Spaces*, arXiv:2506.11205 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology
open _root_.BMetric

namespace PaperLib.BMetric

/-! ### Sequential Separate and Joint Continuity of Distance -/

section SeqContinuity

variable {X : Type*}

/-- A distance function $d : X \times X \to \mathbb{R}$ is *sequentially separately continuous*
(Cobzaș–Czerwik) if for all $x, y \in X$ and every sequence $(y_n)_{n \in \mathbb{N}}$ converging
to $y$ with respect to $d$, one has $\lim_{n \to \infty} d(x, y_n) = d(x, y)$. -/
@[expose]
def IsSeqSeparatelyContinuous (d : X → X → ℝ) : Prop :=
  ∀ (x y : X) (yn : ℕ → X), ConvergesTo d yn y →
    Tendsto (fun n ↦ d x (yn n)) atTop (nhds (d x y))

/-- Definitional unfolding of `PaperLib.BMetric.IsSeqSeparatelyContinuous`. -/
lemma isSeqSeparatelyContinuous_def (d : X → X → ℝ) :
    IsSeqSeparatelyContinuous d =
      (∀ (x y : X) (yn : ℕ → X), ConvergesTo d yn y →
        Tendsto (fun n ↦ d x (yn n)) atTop (nhds (d x y))) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsSeqSeparatelyContinuous`. -/
@[grind =]
lemma isSeqSeparatelyContinuous_iff {d : X → X → ℝ} :
    IsSeqSeparatelyContinuous d ↔
      ∀ (x y : X) (yn : ℕ → X), ConvergesTo d yn y →
        Tendsto (fun n ↦ d x (yn n)) atTop (nhds (d x y)) := Iff.rfl

/-- Right-variable convergence under `PaperLib.BMetric.IsSeqSeparatelyContinuous`: if $y_n \to y$
with respect to $d$, then $d(x, y_n) \to d(x, y)$. -/
theorem IsSeqSeparatelyContinuous.tendsto_right {d : X → X → ℝ}
    (hc : IsSeqSeparatelyContinuous d) (x : X) {y : X} {yn : ℕ → X}
    (hyn : ConvergesTo d yn y) :
    Tendsto (fun n ↦ d x (yn n)) atTop (nhds (d x y)) :=
  hc x y yn hyn

/-- Left-variable convergence for a sequentially separately continuous semimetric: if $x_n \to x$
with respect to $d$, then $d(x_n, y) \to d(x, y)$ by symmetry of $d$. -/
theorem IsSemiMetric.tendsto_left_of_isSeqSeparatelyContinuous {d : X → X → ℝ}
    (hd : IsSemiMetric d) (hc : IsSeqSeparatelyContinuous d) {x : X} (y : X) {xn : ℕ → X}
    (hxn : ConvergesTo d xn x) :
    Tendsto (fun n ↦ d (xn n) y) atTop (nhds (d x y)) := by
  have heq : (fun n ↦ d (xn n) y) = fun n ↦ d y (xn n) := funext fun n ↦ hd.symm (xn n) y
  rw [heq, hd.symm x y]
  exact hc.tendsto_right y hxn

/-- A distance function $d : X \times X \to \mathbb{R}$ is *sequentially jointly continuous*
(Cobzaș–Czerwik) if whenever $x_n \to x$ and $y_n \to y$ with respect to $d$, one has
$\lim_{n \to \infty} d(x_n, y_n) = d(x, y)$. -/
@[expose]
def IsSeqJointlyContinuous (d : X → X → ℝ) : Prop :=
  ∀ (x y : X) (xn yn : ℕ → X), ConvergesTo d xn x → ConvergesTo d yn y →
    Tendsto (fun n ↦ d (xn n) (yn n)) atTop (nhds (d x y))

/-- Definitional unfolding of `PaperLib.BMetric.IsSeqJointlyContinuous`. -/
lemma isSeqJointlyContinuous_def (d : X → X → ℝ) :
    IsSeqJointlyContinuous d =
      (∀ (x y : X) (xn yn : ℕ → X), ConvergesTo d xn x → ConvergesTo d yn y →
        Tendsto (fun n ↦ d (xn n) (yn n)) atTop (nhds (d x y))) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsSeqJointlyContinuous`. -/
@[grind =]
lemma isSeqJointlyContinuous_iff {d : X → X → ℝ} :
    IsSeqJointlyContinuous d ↔
      ∀ (x y : X) (xn yn : ℕ → X), ConvergesTo d xn x → ConvergesTo d yn y →
        Tendsto (fun n ↦ d (xn n) (yn n)) atTop (nhds (d x y)) := Iff.rfl

/-- Two-variable convergence under `PaperLib.BMetric.IsSeqJointlyContinuous`: if $x_n \to x$ and
$y_n \to y$ with respect to $d$, then $d(x_n, y_n) \to d(x, y)$. -/
theorem IsSeqJointlyContinuous.tendsto {d : X → X → ℝ}
    (hc : IsSeqJointlyContinuous d) {x y : X} {xn yn : ℕ → X}
    (hxn : ConvergesTo d xn x) (hyn : ConvergesTo d yn y) :
    Tendsto (fun n ↦ d (xn n) (yn n)) atTop (nhds (d x y)) :=
  hc x y xn yn hxn hyn

end SeqContinuity

/-! ### Sequential Convergence, Short-Step Chains, and Induced Topology on $b$-Suprametrics -/

section SequencesAndTopology

variable {X : Type*}

/-- Shifting a sequence by $k$ steps neither creates nor destroys convergence in $(X, d)$. -/
@[simp]
theorem convergesTo_add_iff {d : X → X → ℝ} {x : ℕ → X} {l : X} (k : ℕ) :
    ConvergesTo d (fun n ↦ x (n + k)) l ↔ ConvergesTo d x l := by
  rw [convergesTo_iff, convergesTo_iff]
  exact tendsto_add_atTop_iff_nat (f := fun n ↦ d (x n) l) k

/-- $\varepsilon$-$N$ characterization of convergence in a semimetric space. -/
theorem IsSemiMetric.convergesTo_iff_eps {d : X → X → ℝ} (hd : IsSemiMetric d)
    {x : ℕ → X} {l : X} :
    ConvergesTo d x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (x n) l < ε := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (x n) l)] at hdist
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (x n) l)]
    exact hN n hn

/-- Every constant sequence converges to its constant value in a semimetric space. -/
theorem IsSemiMetric.convergesTo_const {d : X → X → ℝ} (hd : IsSemiMetric d) (x : X) :
    ConvergesTo d (fun _ ↦ x) x := by
  rw [convergesTo_iff]
  simp [hd.self x]

/-- Every constant sequence in a semimetric space is Cauchy. -/
theorem IsSemiMetric.isCauchySeq_const {d : X → X → ℝ} (hd : IsSemiMetric d) (x : X) :
    IsCauchySeq d (fun _ ↦ x) := by
  rw [isCauchySeq_iff]
  intro ε hε
  exact ⟨0, fun _ _ _ _ ↦ by simpa [hd.self x] using hε⟩

/-- Adjacent distances $d(x_n, x_{n+1})$ tend to $0$ along any Cauchy sequence in a semimetric
space. -/
theorem IsSemiMetric.tendsto_succ_of_isCauchySeq {d : X → X → ℝ} (hd : IsSemiMetric d)
    {x : ℕ → X} (hx : IsCauchySeq d x) :
    Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases isCauchySeq_iff.mp hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  exact hN n hn (n + 1) (Nat.le_succ_of_le hn)

/-- Every sequentially jointly continuous semimetric is sequentially separately continuous. -/
theorem IsSemiMetric.isSeqSeparatelyContinuous_of_isSeqJointlyContinuous {d : X → X → ℝ}
    (hd : IsSemiMetric d) (hc : IsSeqJointlyContinuous d) :
    IsSeqSeparatelyContinuous d :=
  fun x _ _ hyn ↦ hc.tendsto (hd.convergesTo_const x) hyn

/-- Sequential limits in a $b$-suprametric space are unique. -/
theorem IsBSuprametric.convergesTo_unique {s c : ℝ} {d : X → X → ℝ} (hd : IsBSuprametric s c d)
    {x : ℕ → X} {l₁ l₂ : X} (hl₁ : ConvergesTo d x l₁) (hl₂ : ConvergesTo d x l₂) :
    l₁ = l₂ := by
  rw [convergesTo_iff] at hl₁ hl₂
  have hrhs :
      Tendsto (fun n ↦ s * (d (x n) l₁ + d (x n) l₂) + c * d (x n) l₁ * d (x n) l₂)
        atTop (nhds 0) := by
    have hsum : Tendsto (fun n ↦ s * (d (x n) l₁ + d (x n) l₂)) atTop (nhds 0) := by
      simpa using (hl₁.add hl₂).const_mul s
    have hprod : Tendsto (fun n ↦ c * d (x n) l₁ * d (x n) l₂) atTop (nhds 0) := by
      simpa using (hl₁.const_mul c).mul hl₂
    simpa using hsum.add hprod
  have hconst : Tendsto (fun _ : ℕ ↦ d l₁ l₂) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ hd.nonneg l₁ l₂) fun n ↦ by
        have htri := hd.triangle l₁ l₂ (x n)
        rwa [hd.symm l₁ (x n)] at htri
  exact hd.eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- Every convergent sequence in a $b$-suprametric space is Cauchy. -/
theorem IsBSuprametric.isCauchySeq_of_convergesTo {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) {x : ℕ → X} {l : X} (hx : ConvergesTo d x l) :
    IsCauchySeq d x := by
  rw [isCauchySeq_iff]
  intro ε hε
  have hden : 0 < 2 * s + c := by linarith [hd.one_le, hd.c_nonneg]
  let δ : ℝ := min 1 (ε / (2 * s + c))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_div : δ ≤ ε / (2 * s + c) := min_le_right _ _
  rcases (hd.isSemiMetric.convergesTo_iff_eps.mp hx) δ hδ_pos with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm_lt : d (x m) l < δ := hN m hm
  have hn_lt : d (x n) l < δ := hN n hn
  have htri : d (x m) (x n) ≤ s * (d (x m) l + d l (x n)) + c * d (x m) l * d l (x n) :=
    hd.triangle (x m) (x n) l
  rw [hd.symm l (x n)] at htri
  have hprod : d (x m) l * d (x n) l ≤ δ * δ :=
    mul_le_mul hm_lt.le hn_lt.le (hd.nonneg (x n) l) hδ_pos.le
  have hsq : δ * δ ≤ δ := by nlinarith
  have hmul_eps : (2 * s + c) * δ ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hδ_le_div hden.le
    have hne : 2 * s + c ≠ 0 := hden.ne'
    have heq : (2 * s + c) * (ε / (2 * s + c)) = ε := by field_simp [hne]
    linarith
  have hstrict : s * (d (x m) l + d (x n) l) < 2 * s * δ := by
    have hs_pos := hd.s_pos
    nlinarith
  have hc_term : c * d (x m) l * d (x n) l ≤ c * δ := by
    have hc_nn := hd.c_nonneg
    nlinarith
  linarith

/-- The range of every Cauchy sequence in a $b$-suprametric space is $d$-bounded. -/
theorem IsBSuprametric.isBoundedSet_range_of_isCauchySeq {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) {x : ℕ → X} (hx : IsCauchySeq d x) :
    IsBoundedSet d (Set.range x) := by
  rw [isBoundedSet_iff]
  rcases isCauchySeq_iff.mp hx 1 zero_lt_one with ⟨N, hN⟩
  let P : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have h00_mem : (0, 0) ∈ P := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let K : ℝ := P.sup' ⟨(0, 0), h00_mem⟩ (fun p ↦ d (x p.1) (x p.2)) + 1
  have hK_pair : ∀ i ≤ N, ∀ j ≤ N, d (x i) (x j) ≤ K := by
    intro i hi j hj
    have hmem : (i, j) ∈ P := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
       Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩
    have hle := Finset.le_sup' (f := fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) hmem
    dsimp [K]
    linarith
  have hK_ge_one : 1 ≤ K := by
    have hle := Finset.le_sup' (f := fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) h00_mem
    dsimp [K] at *
    linarith [hd.nonneg (x 0) (x 0)]
  let M : ℝ := (s + c) * K + s
  have hM_nonneg : 0 ≤ M := by
    have hs := hd.s_nonneg
    have hc := hd.c_nonneg
    nlinarith
  have hK_le_M : K ≤ M := by
    have hs1 := hd.one_le
    have hc := hd.c_nonneg
    nlinarith
  have hpair : ∀ m n : ℕ, d (x m) (x n) ≤ M := by
    intro m n
    by_cases hm : m ≤ N
    · by_cases hn : n ≤ N
      · exact (hK_pair m hm n hn).trans hK_le_M
      · have hn_ge : N ≤ n := Nat.le_of_not_le hn
        have hmN : d (x m) (x N) ≤ K := hK_pair m hm N le_rfl
        have hNn : d (x N) (x n) ≤ 1 := (hN N le_rfl n hn_ge).le
        have htri := hd.triangle (x m) (x n) (x N)
        have hprod : d (x m) (x N) * d (x N) (x n) ≤ K * 1 :=
          mul_le_mul hmN hNn (hd.nonneg _ _) (by linarith)
        have hs := hd.s_nonneg
        have hc := hd.c_nonneg
        dsimp [M]
        nlinarith
    · by_cases hn : n ≤ N
      · have hm_ge : N ≤ m := Nat.le_of_not_le hm
        have hnN : d (x n) (x N) ≤ K := hK_pair n hn N le_rfl
        have hNm : d (x N) (x m) ≤ 1 := (hN N le_rfl m hm_ge).le
        have htri := hd.triangle (x n) (x m) (x N)
        rw [hd.symm (x m) (x n)]
        have hprod : d (x n) (x N) * d (x N) (x m) ≤ K * 1 :=
          mul_le_mul hnN hNm (hd.nonneg _ _) (by linarith)
        have hs := hd.s_nonneg
        have hc := hd.c_nonneg
        dsimp [M]
        nlinarith
      · have hm_ge : N ≤ m := Nat.le_of_not_le hm
        have hn_ge : N ≤ n := Nat.le_of_not_le hn
        have hlt : d (x m) (x n) < 1 := hN m hm_ge n hn_ge
        linarith
  refine ⟨M, hM_nonneg, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact hpair m n

/-- Short-step iterated chain bound on a $b$-suprametric space: if every adjacent step along
$z_0, \dots, z_m$ satisfies $d(z_i, z_{i+1}) \le 1$, then
$d(z_0, z_m) \le \sum_{i=0}^{m-1} (s + c)^{i+1} d(z_i, z_{i+1})$. -/
theorem IsBSuprametric.dist_le_sum_pow_succ_mul_of_step_le_one {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) :
    ∀ (m : ℕ) (z : ℕ → X), (∀ i < m, d (z i) (z (i + 1)) ≤ 1) →
      d (z 0) (z m) ≤ ∑ i ∈ Finset.range m, (s + c) ^ (i + 1) * d (z i) (z (i + 1))
  | 0, z, _ => by simp [hd.self (z 0)]
  | m + 1, z, hstep => by
      have ih := hd.dist_le_sum_pow_succ_mul_of_step_le_one m (fun k ↦ z (k + 1))
        (fun i hi ↦ hstep (i + 1) (Nat.add_lt_add_right hi 1))
      have h01_le : d (z 0) (z 1) ≤ 1 := hstep 0 (Nat.zero_lt_succ m)
      have hsc_nonneg : 0 ≤ s + c := add_nonneg hd.s_nonneg hd.c_nonneg
      have hstep_tri : d (z 0) (z (m + 1)) ≤ (s + c) * (d (z 0) (z 1) + d (z 1) (z (m + 1))) := by
        have htri := hd.triangle (z 0) (z (m + 1)) (z 1)
        have hprod : c * d (z 0) (z 1) * d (z 1) (z (m + 1)) ≤ c * d (z 1) (z (m + 1)) := by
          have h1 : d (z 0) (z 1) * d (z 1) (z (m + 1)) ≤ 1 * d (z 1) (z (m + 1)) :=
            mul_le_mul_of_nonneg_right h01_le (hd.nonneg (z 1) (z (m + 1)))
          have hc_nn := hd.c_nonneg
          nlinarith
        have hc_d01 : 0 ≤ c * d (z 0) (z 1) := mul_nonneg hd.c_nonneg (hd.nonneg (z 0) (z 1))
        linarith
      calc
        d (z 0) (z (m + 1))
          ≤ (s + c) * (d (z 0) (z 1) + d (z 1) (z (m + 1))) := hstep_tri
        _ ≤ (s + c) * (d (z 0) (z 1) +
              ∑ j ∈ Finset.range m, (s + c) ^ (j + 1) * d (z (j + 1)) (z (j + 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ hsc_nonneg
            linarith
        _ = (s + c) ^ 1 * d (z 0) (z 1) +
              ∑ j ∈ Finset.range m, (s + c) ^ (j + 2) * d (z (j + 1)) (z (j + 2)) := by
            rw [mul_add, pow_one, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = ∑ i ∈ Finset.range (m + 1), (s + c) ^ (i + 1) * d (z i) (z (i + 1)) := by
            rw [Finset.sum_range_succ']
            ring

/-- Every open ball $B_d(l, r)$ of strictly positive radius $r > 0$ in a $b$-suprametric space
belongs to the neighborhood filter of $l$ in `BMetric.inducedTopology d`. -/
theorem IsBSuprametric.bBall_mem_nhds_inducedTopology {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) (l : X) {r : ℝ} (hr : 0 < r) :
    bBall d l r ∈ @nhds X (inducedTopology d) l := by
  have hsc_one : 1 ≤ s + c := by linarith [hd.one_le, hd.c_nonneg]
  have hsc_pos : 0 < s + c := zero_lt_one.trans_le hsc_one
  let W : Set X :=
    {x | ∃ δ > 0, δ ≤ 1 ∧ ∀ (m : ℕ) (z : ℕ → X),
      z 0 = x → (∑ i ∈ Finset.range m, (s + c) ^ (i + 1) * d (z i) (z (i + 1))) < δ →
        d l (z m) < r}
  refine (@mem_nhds_iff X (inducedTopology d) l (bBall d l r)).mpr ⟨W, ?_, ?_, ?_⟩
  · intro x ⟨δ, hδ, _, hx⟩
    exact hx 0 (fun _ ↦ x) rfl (by simpa using hδ)
  · rw [isOpen_inducedTopology_iff]
    intro x ⟨δ, hδ, hδ1, hx⟩
    let η : ℝ := δ / (2 * (s + c))
    have hη_pos : 0 < η := div_pos hδ (mul_pos (by norm_num) hsc_pos)
    have hη_le_one : η ≤ 1 := by
      have hden : 1 ≤ 2 * (s + c) := by linarith
      have hle : δ / (2 * (s + c)) ≤ δ / 1 :=
        div_le_div_of_nonneg_left hδ.le zero_lt_one hden
      linarith
    refine ⟨η, hη_pos, fun y hy ↦ ⟨η, hη_pos, hη_le_one, fun m w hw0 hsum ↦ ?_⟩⟩
    let z : ℕ → X := Nat.rec x fun k _ ↦ w k
    have hz_sum :
        (∑ i ∈ Finset.range (m + 1), (s + c) ^ (i + 1) * d (z i) (z (i + 1))) < δ := by
      rw [Finset.sum_range_succ']
      have hsc_ne : s + c ≠ 0 := hsc_pos.ne'
      have heq : (s + c) * η = δ / 2 := by
        dsimp [η]
        field_simp [hsc_ne]
      have hfirst : (s + c) ^ (0 + 1) * d (z 0) (z 1) < δ / 2 := by
        have hy' : d x y < η := hy
        have hmul := mul_lt_mul_of_pos_left hy' hsc_pos
        simpa [z, hw0, heq] using hmul
      have htail :
          (∑ k ∈ Finset.range m, (s + c) ^ (k + 1 + 1) * d (z (k + 1)) (z (k + 2))) < δ / 2 := by
        have hrew :
            (∑ k ∈ Finset.range m, (s + c) ^ (k + 1 + 1) * d (z (k + 1)) (z (k + 2))) =
              (s + c) * ∑ k ∈ Finset.range m, (s + c) ^ (k + 1) * d (w k) (w (k + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [z]
          ring
        rw [hrew]
        have hmul := mul_lt_mul_of_pos_left hsum hsc_pos
        linarith
      exact (add_lt_add htail hfirst).trans_eq (add_halves δ)
    exact hx (m + 1) z rfl hz_sum
  · refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right r 1, fun m z hz0 hsum ↦ ?_⟩
    have hstep : ∀ i < m, d (z i) (z (i + 1)) ≤ 1 := by
      intro i hi
      have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
      have hnonneg : ∀ j ∈ Finset.range m, 0 ≤ (s + c) ^ (j + 1) * d (z j) (z (j + 1)) :=
        fun j _ ↦ mul_nonneg (pow_nonneg hsc_pos.le _) (hd.nonneg _ _)
      have hterm_le : (s + c) ^ (i + 1) * d (z i) (z (i + 1)) ≤
          ∑ j ∈ Finset.range m, (s + c) ^ (j + 1) * d (z j) (z (j + 1)) :=
        Finset.single_le_sum hnonneg hmem
      have hpow_one : 1 ≤ (s + c) ^ (i + 1) := one_le_pow₀ hsc_one
      have hd_le_term : d (z i) (z (i + 1)) ≤ (s + c) ^ (i + 1) * d (z i) (z (i + 1)) :=
        le_mul_of_one_le_left (hd.nonneg _ _) hpow_one
      have hmin_one : min r 1 ≤ 1 := min_le_right r 1
      linarith
    have hchain := hd.dist_le_sum_pow_succ_mul_of_step_le_one m z hstep
    rw [hz0] at hchain
    exact lt_of_le_of_lt hchain (lt_of_lt_of_le hsum (min_le_left r 1))

/-- Sequential convergence in `BMetric.inducedTopology d` coincides with `BMetric.ConvergesTo d`
for every $b$-suprametric $d$. -/
theorem IsBSuprametric.tendsto_inducedTopology_iff_convergesTo {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) {x : ℕ → X} {l : X} :
    Tendsto x atTop (@nhds X (inducedTopology d) l) ↔ ConvergesTo d x l := by
  rw [hd.isSemiMetric.convergesTo_iff_eps]
  constructor
  · intro h ε hε
    have hmem : x ⁻¹' bBall d l ε ∈ atTop := h (hd.bBall_mem_nhds_inducedTopology l hε)
    rcases mem_atTop_sets.mp hmem with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : d l (x n) < ε := hN n hn
    rwa [hd.symm (x n) l]
  · intro h U hU
    rcases (@mem_nhds_iff X (inducedTopology d) l U).mp hU with ⟨V, hVU, hVopen, hlV⟩
    rcases hVopen l hlV with ⟨r, hr, hball⟩
    rcases h r hr with ⟨N, hN⟩
    refine mem_atTop_sets.mpr ⟨N, fun n hn ↦ hVU (hball ?_)⟩
    rw [mem_bBall_iff, hd.symm l (x n)]
    exact hN n hn

private lemma convergesTo_of_dist_lt_inv_succ {d : X → X → ℝ} (hd : IsSemiMetric d)
    {x : ℕ → X} {l : X} (hxd : ∀ n : ℕ, d l (x n) < 1 / ((n : ℝ) + 1)) :
    ConvergesTo d x l := by
  rw [hd.convergesTo_iff_eps]
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [hd.symm (x n) l]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : 1 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hN_lt : 1 / ε < (n : ℝ) + 1 := by
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hmul := (div_lt_iff₀ hε).mp hN_lt
    linarith
  exact (hxd n).trans hlt

/-- A subset $A \subseteq X$ is closed in `BMetric.inducedTopology d` on a $b$-suprametric space
if and only if it is sequentially closed under `BMetric.ConvergesTo d`. -/
theorem IsBSuprametric.isClosed_inducedTopology_iff_seq {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) {A : Set X} :
    @IsClosed X (inducedTopology d) A ↔
      ∀ (x : ℕ → X) (l : X), (∀ n, x n ∈ A) → ConvergesTo d x l → l ∈ A := by
  rw [← @isOpen_compl_iff X A (inducedTopology d), isOpen_inducedTopology_iff]
  constructor
  · intro hopen x l hx hl
    by_contra hlA
    rcases hopen l hlA with ⟨r, hr, hsub⟩
    rcases (hd.isSemiMetric.convergesTo_iff_eps.mp hl) r hr with ⟨N, hN⟩
    have hmem : x N ∈ bBall d l r := by
      rw [mem_bBall_iff, hd.symm l (x N)]
      exact hN N le_rfl
    exact hsub hmem (hx N)
  · intro hseq l hlA
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ y ∈ A, d l y < 1 / ((n : ℝ) + 1) := by
      intro n
      rcases Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity)) with ⟨y, hyB, hycompl⟩
      rw [mem_compl_iff, not_not] at hycompl
      exact ⟨y, hycompl, hyB⟩
    choose x hxA hxd using hex
    exact hlA (hseq x l hxA (convergesTo_of_dist_lt_inv_succ hd.isSemiMetric hxd))

/-- Sequential characterization of `BMetric.IsClosedSet` on a $b$-suprametric space. -/
theorem IsBSuprametric.isClosedSet_iff_seq {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) {A : Set X} :
    IsClosedSet d A ↔
      ∀ (x : ℕ → X) (l : X), (∀ n, x n ∈ A) → ConvergesTo d x l → l ∈ A := by
  rw [isClosedSet_iff]
  exact hd.isClosed_inducedTopology_iff_seq

/-- A self-mapping $T : X \to X$ on a $b$-suprametric space is continuous with respect to
`BMetric.inducedTopology d` if and only if it is sequentially continuous under
`BMetric.ConvergesTo d`. -/
theorem IsBSuprametric.continuous_inducedTopology_iff_seq {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) {T : X → X} :
    @Continuous X X (inducedTopology d) (inducedTopology d) T ↔
      ∀ (x : ℕ → X) (l : X), ConvergesTo d x l → ConvergesTo d (fun n ↦ T (x n)) (T l) := by
  constructor
  · intro hcont x l hxl
    rw [← hd.tendsto_inducedTopology_iff_convergesTo] at hxl ⊢
    exact (@Continuous.tendsto X X (inducedTopology d) (inducedTopology d) T hcont l).comp hxl
  · intro hseq
    rw [@continuous_def X X (inducedTopology d) (inducedTopology d)]
    intro U hU
    rw [isOpen_inducedTopology_iff] at hU ⊢
    intro l hlU
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ y : X, d l y < 1 / ((n : ℝ) + 1) ∧ T y ∉ U := by
      intro n
      rcases Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity)) with ⟨y, hyB, hyU⟩
      exact ⟨y, hyB, hyU⟩
    choose x hxd hxU using hex
    have hconv : ConvergesTo d x l := convergesTo_of_dist_lt_inv_succ hd.isSemiMetric hxd
    have hTconv : ConvergesTo d (fun n ↦ T (x n)) (T l) := hseq x l hconv
    rcases hU (T l) hlU with ⟨r, hr, hsub⟩
    rcases (hd.isSemiMetric.convergesTo_iff_eps.mp hTconv) r hr with ⟨N, hN⟩
    have hmem : T (x N) ∈ bBall d (T l) r := by
      rw [mem_bBall_iff, hd.symm (T l) (T (x N))]
      exact hN N le_rfl
    exact hxU N (hsub hmem)

/-- A real-valued function $f : X \to \mathbb{R}$ on a $b$-suprametric space is continuous from
`BMetric.inducedTopology d` to $\mathbb{R}$ if and only if it is sequentially continuous under
`BMetric.ConvergesTo d`. -/
theorem IsBSuprametric.continuous_real_inducedTopology_iff_seq {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) {f : X → ℝ} :
    @Continuous X ℝ (inducedTopology d) inferInstance f ↔
      ∀ (x : ℕ → X) (l : X), ConvergesTo d x l →
        Tendsto (fun n ↦ f (x n)) atTop (nhds (f l)) := by
  constructor
  · intro hcont x l hxl
    rw [← hd.tendsto_inducedTopology_iff_convergesTo] at hxl
    exact (@Continuous.tendsto X ℝ (inducedTopology d) inferInstance f hcont l).comp hxl
  · intro hseq
    rw [@continuous_iff_isClosed X ℝ (inducedTopology d) inferInstance]
    intro F hF
    rw [hd.isClosed_inducedTopology_iff_seq]
    intro x l hx hxl
    exact hF.mem_of_tendsto (hseq x l hxl) (Eventually.of_forall hx)

/-- A $b$-suprametric $d$ is sequentially separately continuous if and only if for every $x \in X$
the distance profile $y \mapsto d(x, y)$ is continuous from `BMetric.inducedTopology d` to
$\mathbb{R}$. -/
theorem IsBSuprametric.isSeqSeparatelyContinuous_iff_continuous_inducedTopology {s c : ℝ}
    {d : X → X → ℝ} (hd : IsBSuprametric s c d) :
    IsSeqSeparatelyContinuous d ↔
      ∀ x : X, @Continuous X ℝ (inducedTopology d) inferInstance (fun y ↦ d x y) := by
  rw [isSeqSeparatelyContinuous_iff]
  refine forall_congr' fun x ↦ ?_
  rw [hd.continuous_real_inducedTopology_iff_seq]
  exact ⟨fun h yn y hyn ↦ h y yn hyn, fun h y yn hyn ↦ h yn y hyn⟩

/-- In any sequentially separately continuous $b$-suprametric space, every open ball $B_d(x, r)$
is open in `BMetric.inducedTopology d`. -/
theorem IsBSuprametric.isOpen_bBall_of_isSeqSeparatelyContinuous {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) (hc : IsSeqSeparatelyContinuous d) (x : X) (r : ℝ) :
    @IsOpen X (inducedTopology d) (bBall d x r) := by
  have hcont := (hd.isSeqSeparatelyContinuous_iff_continuous_inducedTopology.mp hc) x
  exact @IsOpen.preimage X ℝ (inducedTopology d) inferInstance (fun y ↦ d x y) hcont
    (Set.Iio r) isOpen_Iio

end SequencesAndTopology

/-! ### Automatic Continuity of Strong $b$-Suprametrics and Interpolative Metrics -/

section AutomaticContinuity

variable {X : Type*}

/-- Every strong $b$-suprametric is sequentially separately continuous. -/
theorem IsStrongBSuprametric.isSeqSeparatelyContinuous {s c : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBSuprametric s c d) : IsSeqSeparatelyContinuous d := by
  rw [isSeqSeparatelyContinuous_iff]
  intro x y yn hyn
  have hyn0 : Tendsto (fun n ↦ d (yn n) y) atTop (nhds 0) := convergesTo_iff.mp hyn
  have hev_lt_one : ∀ᶠ n in atTop, d (yn n) y < 1 :=
    (hd.isSemiMetric.convergesTo_iff_eps.mp hyn 1 zero_lt_one).elim fun N hN ↦
      eventually_atTop.mpr ⟨N, hN⟩
  let B : ℝ := d x y + s + c * d x y
  have hev_upper_B : ∀ᶠ n in atTop, d x (yn n) ≤ B := by
    refine hev_lt_one.mono fun n hn ↦ ?_
    have htri := hd.triangle_right x (yn n) y
    rw [hd.symm y (yn n)] at htri
    have hcxy : 0 ≤ c * d x y := mul_nonneg hd.c_nonneg (hd.nonneg x y)
    have hprod : c * d x y * d (yn n) y ≤ c * d x y * 1 :=
      mul_le_mul_of_nonneg_left hn.le hcxy
    have hs_term : s * d (yn n) y ≤ s * 1 :=
      mul_le_mul_of_nonneg_left hn.le hd.s_nonneg
    dsimp [B]
    linarith
  have hupper_tendsto :
      Tendsto (fun n ↦ d x y + s * d (yn n) y + c * d x y * d (yn n) y)
        atTop (nhds (d x y)) := by
    have h1 : Tendsto (fun n ↦ s * d (yn n) y) atTop (nhds 0) := by
      simpa using hyn0.const_mul s
    have h2 : Tendsto (fun n ↦ c * d x y * d (yn n) y) atTop (nhds 0) := by
      simpa using hyn0.const_mul (c * d x y)
    simpa using ((tendsto_const_nhds (x := d x y)).add h1).add h2
  have hlower_tendsto :
      Tendsto (fun n ↦ d x y - (s * d (yn n) y + c * B * d (yn n) y))
        atTop (nhds (d x y)) := by
    have h1 : Tendsto (fun n ↦ s * d (yn n) y) atTop (nhds 0) := by
      simpa using hyn0.const_mul s
    have h2 : Tendsto (fun n ↦ c * B * d (yn n) y) atTop (nhds 0) := by
      simpa using hyn0.const_mul (c * B)
    simpa using (tendsto_const_nhds (x := d x y)).sub (h1.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · refine hev_upper_B.mono fun n hnB ↦ ?_
    have htri := hd.triangle_right x y (yn n)
    have hprod : c * d x (yn n) * d (yn n) y ≤ c * B * d (yn n) y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnB hd.c_nonneg)
        (hd.nonneg (yn n) y)
    linarith
  · refine Eventually.of_forall fun n ↦ ?_
    have htri := hd.triangle_right x (yn n) y
    rwa [hd.symm y (yn n)] at htri

/-- Every strong $b$-suprametric is sequentially jointly continuous. -/
theorem IsStrongBSuprametric.isSeqJointlyContinuous {s c : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBSuprametric s c d) : IsSeqJointlyContinuous d := by
  rw [isSeqJointlyContinuous_iff]
  intro x y xn yn hxn hyn
  have hxn0 : Tendsto (fun n ↦ d (xn n) x) atTop (nhds 0) := convergesTo_iff.mp hxn
  have hsep : Tendsto (fun n ↦ d x (yn n)) atTop (nhds (d x y)) :=
    hd.isSeqSeparatelyContinuous.tendsto_right x hyn
  have hev_xn : ∀ᶠ n in atTop, d (xn n) x < 1 :=
    (hd.isSemiMetric.convergesTo_iff_eps.mp hxn 1 zero_lt_one).elim fun N hN ↦
      eventually_atTop.mpr ⟨N, hN⟩
  have hev_yn : ∀ᶠ n in atTop, d x (yn n) < d x y + 1 :=
    (tendsto_order.mp hsep).2 (d x y + 1) (by linarith)
  let M : ℝ := s + (1 + c) * (d x y + 1)
  have hev_bdd : ∀ᶠ n in atTop, d (xn n) (yn n) ≤ M := by
    refine (hev_xn.and hev_yn).mono fun n ⟨h1, h2⟩ ↦ ?_
    have htri := hd.triangle (xn n) (yn n) x
    have hprod : d (xn n) x * d x (yn n) ≤ 1 * (d x y + 1) :=
      mul_le_mul h1.le h2.le (hd.nonneg x (yn n)) zero_le_one
    have hc := hd.c_nonneg
    have hs := hd.s_nonneg
    dsimp [M]
    nlinarith
  have hupper_tendsto :
      Tendsto (fun n ↦ s * d (xn n) x + d x (yn n) + c * d (xn n) x * d x (yn n))
        atTop (nhds (d x y)) := by
    have h1 : Tendsto (fun n ↦ s * d (xn n) x) atTop (nhds 0) := by
      simpa using hxn0.const_mul s
    have h3 : Tendsto (fun n ↦ c * d (xn n) x * d x (yn n)) atTop (nhds 0) := by
      simpa using (hxn0.const_mul c).mul hsep
    simpa using (h1.add hsep).add h3
  have hlower_tendsto :
      Tendsto (fun n ↦ d x (yn n) - (s * d (xn n) x + c * M * d (xn n) x))
        atTop (nhds (d x y)) := by
    have h1 : Tendsto (fun n ↦ s * d (xn n) x) atTop (nhds 0) := by
      simpa using hxn0.const_mul s
    have h2 : Tendsto (fun n ↦ c * M * d (xn n) x) atTop (nhds 0) := by
      simpa using hxn0.const_mul (c * M)
    simpa using hsep.sub (h1.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · refine hev_bdd.mono fun n hnM ↦ ?_
    have htri := hd.triangle x (yn n) (xn n)
    rw [hd.symm x (xn n)] at htri
    have hprod : c * d (xn n) x * d (xn n) (yn n) ≤ c * M * d (xn n) x := by
      have h1 : c * d (xn n) (yn n) ≤ c * M := mul_le_mul_of_nonneg_left hnM hd.c_nonneg
      have h2 := mul_le_mul_of_nonneg_right h1 (hd.nonneg (xn n) x)
      linarith
    linarith
  · exact Eventually.of_forall fun n ↦ hd.triangle (xn n) (yn n) x

/-- Every suprametric is sequentially jointly continuous. -/
theorem IsSuprametric.isSeqJointlyContinuous {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) :
    IsSeqJointlyContinuous d :=
  hd.isStrongBSuprametric_one.isSeqJointlyContinuous

/-- Every suprametric is sequentially separately continuous. -/
theorem IsSuprametric.isSeqSeparatelyContinuous {c : ℝ} {d : X → X → ℝ} (hd : IsSuprametric c d) :
    IsSeqSeparatelyContinuous d :=
  hd.isStrongBSuprametric_one.isSeqSeparatelyContinuous

/-- Every strong $b$-metric is sequentially jointly continuous. -/
theorem IsStrongBMetric.isSeqJointlyContinuous {s : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBMetric s d) : IsSeqJointlyContinuous d :=
  hd.isStrongBSuprametric_zero.isSeqJointlyContinuous

/-- Every strong $b$-metric is sequentially separately continuous. -/
theorem IsStrongBMetric.isSeqSeparatelyContinuous {s : ℝ} {d : X → X → ℝ}
    (hd : IsStrongBMetric s d) : IsSeqSeparatelyContinuous d :=
  hd.isStrongBSuprametric_zero.isSeqSeparatelyContinuous

/-- Every $(\alpha, c)$-interpolative metric ($0 < \alpha < 1$, $c \ge 0$) is sequentially
separately continuous. -/
theorem IsInterpolativeMetric.isSeqSeparatelyContinuous {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) : IsSeqSeparatelyContinuous d := by
  rw [isSeqSeparatelyContinuous_iff]
  intro x y yn hyn
  have hyn0 : Tendsto (fun n ↦ d (yn n) y) atTop (nhds 0) := convergesTo_iff.mp hyn
  have hrpow0 : Tendsto (fun n ↦ d (yn n) y ^ (1 - α)) atTop (nhds 0) :=
    hyn0.rpow_const_nhds_zero hd.one_sub_alpha_pos
  have hev_lt_one : ∀ᶠ n in atTop, d (yn n) y < 1 :=
    (hd.isSemiMetric.convergesTo_iff_eps.mp hyn 1 zero_lt_one).elim fun N hN ↦
      eventually_atTop.mpr ⟨N, hN⟩
  let B : ℝ := d x y + 1 + c * d x y ^ α
  have hev_upper_B : ∀ᶠ n in atTop, d x (yn n) ≤ B := by
    refine hev_lt_one.mono fun n hn ↦ ?_
    have htri := hd.triangle x (yn n) y
    rw [hd.symm y (yn n)] at htri
    have hrpow_le : d (yn n) y ^ (1 - α) ≤ 1 := by
      simpa using Real.rpow_le_rpow (hd.nonneg (yn n) y) hn.le hd.one_sub_alpha_pos.le
    have hmul : c * (d x y ^ α * d (yn n) y ^ (1 - α)) ≤ c * (d x y ^ α * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (hd.nonneg x y) α))
        hd.c_nonneg
    dsimp [B]
    linarith
  have hupper_tendsto :
      Tendsto (fun n ↦ d x y + d (yn n) y + c * (d x y ^ α * d (yn n) y ^ (1 - α)))
        atTop (nhds (d x y)) := by
    have hterm : Tendsto (fun n ↦ c * (d x y ^ α * d (yn n) y ^ (1 - α))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦ d x y ^ α * d (yn n) y ^ (1 - α)) atTop (nhds 0) := by
        simpa using hrpow0.const_mul (d x y ^ α)
      simpa using h1.const_mul c
    simpa using ((tendsto_const_nhds (x := d x y)).add hyn0).add hterm
  have hlower_tendsto :
      Tendsto (fun n ↦ d x y - (d (yn n) y + c * (B ^ α * d (yn n) y ^ (1 - α))))
        atTop (nhds (d x y)) := by
    have hterm : Tendsto (fun n ↦ c * (B ^ α * d (yn n) y ^ (1 - α))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦ B ^ α * d (yn n) y ^ (1 - α)) atTop (nhds 0) := by
        simpa using hrpow0.const_mul (B ^ α)
      simpa using h1.const_mul c
    simpa using (tendsto_const_nhds (x := d x y)).sub (hyn0.add hterm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · refine hev_upper_B.mono fun n hnB ↦ ?_
    have htri := hd.triangle x y (yn n)
    have hrpow_B : d x (yn n) ^ α ≤ B ^ α :=
      Real.rpow_le_rpow (hd.nonneg x (yn n)) hnB hd.alpha_pos.le
    have hmul : c * (d x (yn n) ^ α * d (yn n) y ^ (1 - α)) ≤
        c * (B ^ α * d (yn n) y ^ (1 - α)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrpow_B (Real.rpow_nonneg (hd.nonneg (yn n) y) (1 - α)))
        hd.c_nonneg
    linarith
  · refine Eventually.of_forall fun n ↦ ?_
    have htri := hd.triangle x (yn n) y
    rwa [hd.symm y (yn n)] at htri

/-- Every $(\alpha, c)$-interpolative metric ($0 < \alpha < 1$, $c \ge 0$) is sequentially jointly
continuous. -/
theorem IsInterpolativeMetric.isSeqJointlyContinuous {α c : ℝ} {d : X → X → ℝ}
    (hd : IsInterpolativeMetric α c d) : IsSeqJointlyContinuous d := by
  rw [isSeqJointlyContinuous_iff]
  intro x y xn yn hxn hyn
  have hxn0 : Tendsto (fun n ↦ d (xn n) x) atTop (nhds 0) := convergesTo_iff.mp hxn
  have hxn_alpha : Tendsto (fun n ↦ d (xn n) x ^ α) atTop (nhds 0) :=
    hxn0.rpow_const_nhds_zero hd.alpha_pos
  have hsep : Tendsto (fun n ↦ d x (yn n)) atTop (nhds (d x y)) :=
    hd.isSeqSeparatelyContinuous.tendsto_right x hyn
  have hsep_rpow :
      Tendsto (fun n ↦ d x (yn n) ^ (1 - α)) atTop (nhds (d x y ^ (1 - α))) :=
    hsep.rpow_const (.inr hd.one_sub_alpha_pos.le)
  have hev_xn : ∀ᶠ n in atTop, d (xn n) x < 1 :=
    (hd.isSemiMetric.convergesTo_iff_eps.mp hxn 1 zero_lt_one).elim fun N hN ↦
      eventually_atTop.mpr ⟨N, hN⟩
  have hev_yn : ∀ᶠ n in atTop, d x (yn n) < d x y + 1 :=
    (tendsto_order.mp hsep).2 (d x y + 1) (by linarith)
  let M : ℝ := 1 + (d x y + 1) + c * (d x y + 1) ^ (1 - α)
  have hev_bdd : ∀ᶠ n in atTop, d (xn n) (yn n) ≤ M := by
    refine (hev_xn.and hev_yn).mono fun n ⟨h1, h2⟩ ↦ ?_
    have htri := hd.triangle (xn n) (yn n) x
    have hr1 : d (xn n) x ^ α ≤ 1 := by
      simpa using Real.rpow_le_rpow (hd.nonneg (xn n) x) h1.le hd.alpha_pos.le
    have hr2 : d x (yn n) ^ (1 - α) ≤ (d x y + 1) ^ (1 - α) :=
      Real.rpow_le_rpow (hd.nonneg x (yn n)) h2.le hd.one_sub_alpha_pos.le
    have hprod : d (xn n) x ^ α * d x (yn n) ^ (1 - α) ≤ 1 * (d x y + 1) ^ (1 - α) :=
      mul_le_mul hr1 hr2 (Real.rpow_nonneg (hd.nonneg x (yn n)) _) zero_le_one
    have hcmul : c * (d (xn n) x ^ α * d x (yn n) ^ (1 - α)) ≤ c * (d x y + 1) ^ (1 - α) := by
      have h := mul_le_mul_of_nonneg_left hprod hd.c_nonneg
      linarith
    dsimp [M]
    linarith
  have hupper_tendsto :
      Tendsto (fun n ↦ d (xn n) x + d x (yn n) + c * (d (xn n) x ^ α * d x (yn n) ^ (1 - α)))
        atTop (nhds (d x y)) := by
    have hcross : Tendsto (fun n ↦ c * (d (xn n) x ^ α * d x (yn n) ^ (1 - α))) atTop (nhds 0) := by
      have hprod : Tendsto (fun n ↦ d (xn n) x ^ α * d x (yn n) ^ (1 - α)) atTop (nhds 0) := by
        simpa using hxn_alpha.mul hsep_rpow
      simpa using hprod.const_mul c
    simpa using (hxn0.add hsep).add hcross
  have hlower_tendsto :
      Tendsto (fun n ↦ d x (yn n) - (d (xn n) x + c * (d (xn n) x ^ α * M ^ (1 - α))))
        atTop (nhds (d x y)) := by
    have hcross : Tendsto (fun n ↦ c * (d (xn n) x ^ α * M ^ (1 - α))) atTop (nhds 0) := by
      have hprod : Tendsto (fun n ↦ d (xn n) x ^ α * M ^ (1 - α)) atTop (nhds 0) := by
        simpa using hxn_alpha.mul_const (M ^ (1 - α))
      simpa using hprod.const_mul c
    simpa using hsep.sub (hxn0.add hcross)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · refine hev_bdd.mono fun n hnM ↦ ?_
    have htri := hd.triangle x (yn n) (xn n)
    rw [hd.symm x (xn n)] at htri
    have hrM : d (xn n) (yn n) ^ (1 - α) ≤ M ^ (1 - α) :=
      Real.rpow_le_rpow (hd.nonneg (xn n) (yn n)) hnM hd.one_sub_alpha_pos.le
    have hmul : c * (d (xn n) x ^ α * d (xn n) (yn n) ^ (1 - α)) ≤
        c * (d (xn n) x ^ α * M ^ (1 - α)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrM (Real.rpow_nonneg (hd.nonneg (xn n) x) α))
        hd.c_nonneg
    linarith
  · exact Eventually.of_forall fun n ↦ hd.triangle (xn n) (yn n) x

/-- Every nonnegative $(\alpha, c)$-interpolative metric ($0 \le \alpha < 1$, $c \ge 0$) is
sequentially jointly continuous. -/
theorem IsNonnegInterpolativeMetric.isSeqJointlyContinuous {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) : IsSeqJointlyContinuous d := by
  rcases eq_or_lt_of_le hd.alpha_nonneg with rfl | hα_pos
  · exact (isNonnegInterpolativeMetric_zero_iff.mp hd).isSeqJointlyContinuous
  · exact IsInterpolativeMetric.isSeqJointlyContinuous
      ⟨hα_pos, hd.alpha_lt_one, hd.c_nonneg, hd.isSemiMetric, hd.triangle⟩

/-- Every nonnegative $(\alpha, c)$-interpolative metric ($0 \le \alpha < 1$, $c \ge 0$) is
sequentially separately continuous. -/
theorem IsNonnegInterpolativeMetric.isSeqSeparatelyContinuous {α c : ℝ} {d : X → X → ℝ}
    (hd : IsNonnegInterpolativeMetric α c d) : IsSeqSeparatelyContinuous d :=
  hd.isSemiMetric.isSeqSeparatelyContinuous_of_isSeqJointlyContinuous hd.isSeqJointlyContinuous

/-- Discontinuous $b$-metric witness: `BMetric.discontBMetric` on $\mathbb{N}$ fails sequential
separate continuity, witnessing that general $b$-metrics (and hence general $b$-suprametrics) need
not be sequentially separately continuous. -/
theorem not_isSeqSeparatelyContinuous_discontBMetric :
    ¬ IsSeqSeparatelyContinuous discontBMetric := by
  intro hc
  rcases not_tendsto_discontBMetric_first with ⟨hconv, hnot⟩
  exact hnot
    ((IsBMetric.isSemiMetric
      isBMetric_two_discontBMetric).tendsto_left_of_isSeqSeparatelyContinuous hc 1 hconv)

/-- `BMetric.discontBMetric` on $\mathbb{N}$ also fails sequential joint continuity. -/
theorem not_isSeqJointlyContinuous_discontBMetric :
    ¬ IsSeqJointlyContinuous discontBMetric :=
  fun hc ↦ not_isSeqSeparatelyContinuous_discontBMetric
    ((IsBMetric.isSemiMetric
      isBMetric_two_discontBMetric).isSeqSeparatelyContinuous_of_isSeqJointlyContinuous hc)

end AutomaticContinuity

end PaperLib.BMetric
