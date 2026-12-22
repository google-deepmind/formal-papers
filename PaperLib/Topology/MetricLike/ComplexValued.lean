module

public import PaperLib.Topology.MetricLike.ComplexOrder
public import PaperLib.Topology.MetricLike.PartialMetric
public import PaperLib.Topology.MetricSpace.CStarMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic

/-!
# Complex Valued Metric, Partial Metric, and Metric-Like Spaces

This module develops complex valued metric spaces (`ComplexMetric.IsComplexMetric`,
Azam–Fisher–Khan), complex valued partial metric spaces (`ComplexMetric.IsComplexPartialMetric`),
and complex valued metric-like spaces (`ComplexMetric.IsComplexMetricLike`,
Hosseini–Mohammadzadeh Karizaki) over arbitrary carriers `X : Type*`.

1. **Predicates and five-way generalization**: `ComplexMetric.IsComplexMetric`,
   `ComplexMetric.IsComplexPartialMetric`, `ComplexMetric.IsComplexMetricLike`, and canonical
   embeddings from real `MetricSpace`, `PaperLib.Metric.IsPartialMetric`,
   `PaperLib.Metric.IsMetricLike`, `ComplexMetric.IsComplexMetric`, and
   `ComplexMetric.IsComplexPartialMetric` into `ComplexMetric.IsComplexMetricLike`.
2. **Open balls, convergence, Cauchy sequences, and completeness**: `ComplexMetric.ball`,
   `ComplexMetric.ConvergesTo`, `ComplexMetric.IsCauchySeq`,
   `ComplexMetric.IsComplexMetricLikeComplete` (with compatibility alias
   `ComplexMetric.IsComplete`), `ComplexMetric.IsWeaklyComplete`, the modulus convergence
   equivalence `ComplexMetric.IsComplexMetricLike.convergesTo_iff_tendsto_norm`, comparison of
   completeness vs. weak completeness, and the canonical $C^*$-algebra-valued metric space
   embedding `ComplexMetric.IsComplexMetric.toCStarMetricSpace` with completeness equivalence
   `ComplexMetric.IsComplexMetric.isComplete_toCStarMetricSpace_iff`.
3. **Quasi-equal and completely separate points**: `ComplexMetric.QuasiEqual`,
   `ComplexMetric.CompletelySeparate`, and the obstruction
   `ComplexMetric.IsComplexMetricLike.not_convergesTo_both_of_completelySeparate`.
4. **Cluster points, limit points, closure, and closed sets**: `ComplexMetric.IsClusterPoint`,
   `ComplexMetric.closure`, `ComplexMetric.IsLimitPoint`, `ComplexMetric.derivedSet`,
   `ComplexMetric.IsClosedSet`, sequential closure characterization, and
   $\overline{A} = A \cup A'$.
5. **Complex diameter and boundedness**: `ComplexMetric.ediam`
   (in $[0, \infty] \times [0, \infty]$), `ComplexMetric.IsBoundedSet`, `ComplexMetric.diam`,
   least-upper-bound bridges, and canonical witnesses (`ComplexMetric.phaseNormSumDist`,
   `ComplexMetric.iMaxNormDist`, `ComplexMetric.onePlusIMaxDist`).

## Main declarations

- `ComplexMetric.IsComplexMetric`, `ComplexMetric.IsComplexPartialMetric`,
  `ComplexMetric.IsComplexMetricLike`, `ComplexMetric.IsComplexMetric.isComplexMetricLike`,
  `ComplexMetric.IsComplexPartialMetric.isComplexMetricLike`,
  `ComplexMetric.isComplexMetric_ofReal_dist`,
  `ComplexMetric.isComplexPartialMetric_ofReal`, `ComplexMetric.isComplexMetricLike_ofReal`.
- `ComplexMetric.ball`, `ComplexMetric.ConvergesTo`, `ComplexMetric.IsCauchySeq`,
  `ComplexMetric.IsComplexMetricLikeComplete`, `ComplexMetric.IsComplete`,
  `ComplexMetric.IsWeaklyComplete`,
  `ComplexMetric.IsComplexMetricLike.convergesTo_iff_tendsto_norm`.
- `ComplexMetric.IsComplexMetric.toCStarMetricSpace`,
  `ComplexMetric.IsComplexMetric.toCStarMetricSpace_dist`,
  `ComplexMetric.IsComplexMetric.tendsto_toCStarMetricSpace_iff`,
  `ComplexMetric.IsComplexMetric.cauchySeq_toCStarMetricSpace_iff`,
  `ComplexMetric.IsComplexMetric.isComplete_toCStarMetricSpace_iff`.
- `ComplexMetric.QuasiEqual`, `ComplexMetric.CompletelySeparate`,
  `ComplexMetric.IsComplexMetricLike.not_convergesTo_both_of_completelySeparate`,
  `ComplexMetric.IsComplexMetricLike.not_quasiEqual_of_completelySeparate`.
- `ComplexMetric.IsClusterPoint`, `ComplexMetric.closure`, `ComplexMetric.IsLimitPoint`,
  `ComplexMetric.derivedSet`, `ComplexMetric.IsClosedSet`,
  `ComplexMetric.IsComplexMetricLike.mem_closure_iff_ball_inter_nonempty`,
  `ComplexMetric.subset_closure`,
  `ComplexMetric.IsComplexMetricLike.mem_closure_iff_exists_seq_convergesTo`,
  `ComplexMetric.IsComplexMetricLike.closure_eq_union_derivedSet`,
  `ComplexMetric.IsComplexMetricLike.isClosedSet_iff_closure_eq`.
- `ComplexMetric.ediam`, `ComplexMetric.IsBoundedSet`, `ComplexMetric.diam`,
  `ComplexMetric.isBoundedSet_iff_bddAbove`, `ComplexMetric.diam_eq_of_le_of_forall_lt`,
  `ComplexMetric.phaseNormSumDist`, `ComplexMetric.iMaxNormDist`,
  `ComplexMetric.onePlusIMaxDist`.

## References

* A. Hosseini, M. Mohammadzadeh Karizaki, *On the complex valued metric-like spaces*,
  arXiv:2209.06551 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace ComplexMetric

/-! ### Complex Valued Metrics, Partial Metrics, and Metric-Like Spaces -/

section Definitions

variable {X : Type*}

/-- A mapping $d : X \times X \to \mathbb{C}$ is a *complex valued metric* (Azam–Fisher–Khan)
if $0 \precsim d(x, y)$, $d(x, y) = 0 \iff x = y$, $d(x, y) = d(y, x)$, and
$d(x, y) \precsim d(x, z) + d(z, y)$ for all $x, y, z \in X$. -/
def IsComplexMetric (d : X → X → ℂ) : Prop :=
  (∀ x y, le 0 (d x y)) ∧
    (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    ∀ x y z, le (d x y) (d x z + d z y)

/-- Definitional unfolding of `ComplexMetric.IsComplexMetric`. -/
lemma isComplexMetric_def (d : X → X → ℂ) :
    IsComplexMetric d =
      ((∀ x y, le 0 (d x y)) ∧
        (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y z, le (d x y) (d x z + d z y)) := rfl

/-- Unfolding characterization of `ComplexMetric.IsComplexMetric`. -/
lemma isComplexMetric_iff {d : X → X → ℂ} :
    IsComplexMetric d ↔
      (∀ x y, le 0 (d x y)) ∧
        (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y z, le (d x y) (d x z + d z y) := Iff.rfl

/-- A mapping $p : X \times X \to \mathbb{C}$ is a *complex valued partial metric* on $X$ if
$0 \precsim p(x, y)$, $x = y \iff p(x, x) = p(y, y) = p(x, y)$,
$\max_{\precsim}\{p(x, x), p(y, y)\} \precsim p(x, y)$, $p(x, y) = p(y, x)$, and
$p(x, z) \precsim p(x, y) + p(y, z) - p(y, y)$ for all $x, y, z \in X$. -/
def IsComplexPartialMetric (p : X → X → ℂ) : Prop :=
  (∀ x y, le 0 (p x y)) ∧
    (∀ x y, x = y ↔ p x x = p y y ∧ p y y = p x y) ∧
    (∀ x y, le (sup (p x x) (p y y)) (p x y)) ∧
    (∀ x y, p x y = p y x) ∧
    ∀ x y z, le (p x z) (p x y + p y z - p y y)

/-- Definitional unfolding of `ComplexMetric.IsComplexPartialMetric`. -/
lemma isComplexPartialMetric_def (p : X → X → ℂ) :
    IsComplexPartialMetric p =
      ((∀ x y, le 0 (p x y)) ∧
        (∀ x y, x = y ↔ p x x = p y y ∧ p y y = p x y) ∧
        (∀ x y, le (sup (p x x) (p y y)) (p x y)) ∧
        (∀ x y, p x y = p y x) ∧
        ∀ x y z, le (p x z) (p x y + p y z - p y y)) := rfl

/-- Unfolding characterization of `ComplexMetric.IsComplexPartialMetric`. -/
lemma isComplexPartialMetric_iff {p : X → X → ℂ} :
    IsComplexPartialMetric p ↔
      (∀ x y, le 0 (p x y)) ∧
        (∀ x y, x = y ↔ p x x = p y y ∧ p y y = p x y) ∧
        (∀ x y, le (sup (p x x) (p y y)) (p x y)) ∧
        (∀ x y, p x y = p y x) ∧
        ∀ x y z, le (p x z) (p x y + p y z - p y y) := Iff.rfl

/-- Nonnegativity of a complex valued partial metric. -/
lemma IsComplexPartialMetric.nonneg {p : X → X → ℂ} (hp : IsComplexPartialMetric p) (x y : X) :
    le 0 (p x y) := hp.1 x y

/-- Point separation for a complex valued partial metric. -/
lemma IsComplexPartialMetric.eq_iff {p : X → X → ℂ} (hp : IsComplexPartialMetric p) (x y : X) :
    x = y ↔ p x x = p y y ∧ p y y = p x y := hp.2.1 x y

/-- Lower bound $\max_{\precsim}\{p(x, x), p(y, y)\} \precsim p(x, y)$. -/
lemma IsComplexPartialMetric.sup_self_le {p : X → X → ℂ} (hp : IsComplexPartialMetric p)
    (x y : X) : le (sup (p x x) (p y y)) (p x y) := hp.2.2.1 x y

/-- Small self-distance $p(x, x) \precsim p(x, y)$. -/
lemma IsComplexPartialMetric.self_le {p : X → X → ℂ} (hp : IsComplexPartialMetric p) (x y : X) :
    le (p x x) (p x y) :=
  (sup_le_iff.mp (hp.sup_self_le x y)).1

/-- Symmetry of a complex valued partial metric. -/
lemma IsComplexPartialMetric.symm {p : X → X → ℂ} (hp : IsComplexPartialMetric p) (x y : X) :
    p x y = p y x := hp.2.2.2.1 x y

/-- Modified triangle inequality for a complex valued partial metric. -/
lemma IsComplexPartialMetric.triangle {p : X → X → ℂ} (hp : IsComplexPartialMetric p)
    (x y z : X) : le (p x z) (p x y + p y z - p y y) := hp.2.2.2.2 x y z

/-- A mapping $d : X \times X \to \mathbb{C}$ is a *complex valued metric-like* (CVML) on $X$ if
$0 \precsim d(x, y)$, $d(x, y) = 0 \implies x = y$, $d(x, y) = d(y, x)$, and
$d(x, y) \precsim d(x, z) + d(z, y)$ for all $x, y, z \in X$. -/
def IsComplexMetricLike (d : X → X → ℂ) : Prop :=
  (∀ x y, le 0 (d x y)) ∧
    (∀ x y, d x y = 0 → x = y) ∧
    (∀ x y, d x y = d y x) ∧
    ∀ x y z, le (d x y) (d x z + d z y)

/-- Definitional unfolding of `ComplexMetric.IsComplexMetricLike`. -/
lemma isComplexMetricLike_def (d : X → X → ℂ) :
    IsComplexMetricLike d =
      ((∀ x y, le 0 (d x y)) ∧
        (∀ x y, d x y = 0 → x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y z, le (d x y) (d x z + d z y)) := rfl

/-- Unfolding characterization of `ComplexMetric.IsComplexMetricLike`. -/
lemma isComplexMetricLike_iff {d : X → X → ℂ} :
    IsComplexMetricLike d ↔
      (∀ x y, le 0 (d x y)) ∧
        (∀ x y, d x y = 0 → x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y z, le (d x y) (d x z + d z y) := Iff.rfl

/-- Nonnegativity of a complex valued metric-like function. -/
lemma IsComplexMetricLike.nonneg {d : X → X → ℂ} (hd : IsComplexMetricLike d) (x y : X) :
    le 0 (d x y) := hd.1 x y

/-- Point separation $d(x, y) = 0 \implies x = y$ for a CVML function. -/
lemma IsComplexMetricLike.eq_of_eq_zero {d : X → X → ℂ} (hd : IsComplexMetricLike d) {x y : X}
    (hxy : d x y = 0) : x = y := hd.2.1 x y hxy

/-- Symmetry of a CVML function. -/
lemma IsComplexMetricLike.symm {d : X → X → ℂ} (hd : IsComplexMetricLike d) (x y : X) :
    d x y = d y x := hd.2.2.1 x y

/-- Triangle inequality for a CVML function. -/
lemma IsComplexMetricLike.triangle {d : X → X → ℂ} (hd : IsComplexMetricLike d) (x y z : X) :
    le (d x y) (d x z + d z y) := hd.2.2.2 x y z

end Definitions

/-! ### Five-Way Generalization Hierarchy into CVML Spaces -/

section Hierarchy

variable {X : Type*}

/-- Every complex valued metric is a complex valued metric-like. -/
theorem IsComplexMetric.isComplexMetricLike {d : X → X → ℂ} (hd : IsComplexMetric d) :
    IsComplexMetricLike d :=
  ⟨hd.1, fun x y h ↦ (hd.2.1 x y).mp h, hd.2.2.1, hd.2.2.2⟩

/-- Every complex valued partial metric is a complex valued metric-like. -/
theorem IsComplexPartialMetric.isComplexMetricLike {p : X → X → ℂ}
    (hp : IsComplexPartialMetric p) : IsComplexMetricLike p := by
  refine ⟨hp.nonneg, fun x y hxy ↦ ?_, hp.symm, fun x y z ↦ ?_⟩
  · have hxx : p x x = 0 :=
      le_antisymm (le_trans (hp.self_le x y) (by rw [hxy]; exact le_refl 0)) (hp.nonneg x x)
    have hyy : p y y = 0 := by
      have hle : le (p y y) (p x y) := (sup_le_iff.mp (hp.sup_self_le x y)).2
      exact le_antisymm (le_trans hle (by rw [hxy]; exact le_refl 0)) (hp.nonneg y y)
    exact (hp.eq_iff x y).mpr ⟨hxx.trans hyy.symm, hyy.trans hxy.symm⟩
  · have htri := hp.triangle x z y
    have hsub : le (p x z + p z y - p z z) (p x z + p z y) := by
      rw [le_iff]
      have hzz := hp.nonneg z z
      rw [le_iff] at hzz
      simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at hzz ⊢
      exact ⟨sub_le_self _ hzz.1, sub_le_self _ hzz.2⟩
    exact le_trans htri hsub

/-- Real embedding of a real metric-like function into $\mathbb{C}$ is a CVML. -/
theorem isComplexMetricLike_ofReal {d : X → X → ℝ} (hd : PaperLib.Metric.IsMetricLike d) :
    IsComplexMetricLike (fun x y ↦ (d x y : ℂ)) := by
  refine ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [le_iff]
    simp [hd.nonneg x y]
  · exact hd.eq_of_eq_zero (Complex.ofReal_eq_zero.mp h)
  · exact congrArg ((↑) : ℝ → ℂ) (hd.symm x y)
  · rw [le_iff]
    simpa using hd.triangle x y z

/-- Real embedding of a real partial metric into $\mathbb{C}$ is a complex valued partial
metric. -/
theorem isComplexPartialMetric_ofReal {p : X → X → ℝ} (hp : PaperLib.Metric.IsPartialMetric p) :
    IsComplexPartialMetric (fun x y ↦ (p x y : ℂ)) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [le_iff]
    simp [hp.nonneg x y]
  · simp [hp.eq_iff x y]
  · rw [sup_le_iff]
    simp only [le_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨⟨hp.self_le x y, le_rfl⟩, ⟨hp.self_le_right x y, le_rfl⟩⟩
  · exact congrArg ((↑) : ℝ → ℂ) (hp.symm x y)
  · rw [le_iff]
    simpa using hp.triangle x y z

/-- Real embedding of a standard `MetricSpace` distance into $\mathbb{C}$ is a complex valued
metric. -/
theorem isComplexMetric_ofReal_dist [MetricSpace X] :
    IsComplexMetric (fun x y : X ↦ (dist x y : ℂ)) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [le_iff]
    simp [dist_nonneg]
  · simp [dist_eq_zero]
  · exact congrArg ((↑) : ℝ → ℂ) (dist_comm x y)
  · rw [le_iff]
    simpa using dist_triangle x z y

end Hierarchy

/-! ### Open Balls, Convergence, Cauchy Sequences, Completeness, and Separation -/

section ConvergenceAndSeparation

variable {X : Type*}

/-- Open ball $N(x_0, r) = \{y \in X \mid |d(x_0, y) - d(x_0, x_0)|_c \prec r\}$ in a CVML
space. -/
def ball (d : X → X → ℂ) (x₀ : X) (r : ℂ) : Set X :=
  {y | strictLt (abs (d x₀ y - d x₀ x₀)) r}

/-- Definitional unfolding of `ComplexMetric.ball`. -/
lemma ball_def (d : X → X → ℂ) (x₀ : X) (r : ℂ) :
    ball d x₀ r = {y | strictLt (abs (d x₀ y - d x₀ x₀)) r} := rfl

/-- Membership characterization for `ComplexMetric.ball`. -/
@[simp, grind =]
lemma mem_ball_iff {d : X → X → ℂ} {x₀ y : X} {r : ℂ} :
    y ∈ ball d x₀ r ↔ strictLt (abs (d x₀ y - d x₀ x₀)) r := Iff.rfl

/-- Every center belongs to its open ball of positive radius $0 \prec r$. -/
lemma mem_ball_self (d : X → X → ℂ) (x₀ : X) {r : ℂ} (hr : strictLt 0 r) :
    x₀ ∈ ball d x₀ r := by
  rw [mem_ball_iff, sub_self, abs_zero]
  exact hr

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, d)$ *converges* to $x_0 \in X$ if for every
$0 \prec r \in \mathbb{C}$ there exists $n_0 \in \mathbb{N}$ such that $x_n \in N(x_0, r)$
for all $n > n_0$. -/
def ConvergesTo (d : X → X → ℂ) (x : ℕ → X) (x₀ : X) : Prop :=
  ∀ r : ℂ, strictLt 0 r → ∃ n₀ : ℕ, ∀ n > n₀, x n ∈ ball d x₀ r

/-- Definitional unfolding of `ComplexMetric.ConvergesTo`. -/
lemma convergesTo_def (d : X → X → ℂ) (x : ℕ → X) (x₀ : X) :
    ConvergesTo d x x₀ =
      (∀ r : ℂ, strictLt 0 r → ∃ n₀ : ℕ, ∀ n > n₀, x n ∈ ball d x₀ r) := rfl

/-- Unfolding characterization of `ComplexMetric.ConvergesTo`. -/
@[grind =]
lemma convergesTo_iff {d : X → X → ℂ} {x : ℕ → X} {x₀ : X} :
    ConvergesTo d x x₀ ↔
      ∀ r : ℂ, strictLt 0 r → ∃ n₀ : ℕ, ∀ n > n₀, x n ∈ ball d x₀ r := Iff.rfl

/-- A sequence $(x_n)$ in $(X, d)$ is *Cauchy* if $\lim_{m, n \to \infty} d(x_m, x_n)$ exists in
$\mathbb{C}$. -/
def IsCauchySeq (d : X → X → ℂ) (x : ℕ → X) : Prop :=
  ∃ z₀ : ℂ, Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds z₀)

/-- Definitional unfolding of `ComplexMetric.IsCauchySeq`. -/
lemma isCauchySeq_def (d : X → X → ℂ) (x : ℕ → X) :
    IsCauchySeq d x =
      ∃ z₀ : ℂ, Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds z₀) := rfl

/-- Unfolding characterization of `ComplexMetric.IsCauchySeq`. -/
@[grind =]
lemma isCauchySeq_iff {d : X → X → ℂ} {x : ℕ → X} :
    IsCauchySeq d x ↔
      ∃ z₀ : ℂ, Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds z₀) := Iff.rfl

/-- A CVML space $(X, d)$ is *complete* if every Cauchy sequence $(x_n)$ admits $x \in X$ such that
$\lim_n d(x_n, x) = d(x, x) = \lim_{m, n} d(x_m, x_n)$. -/
def IsComplexMetricLikeComplete (d : X → X → ℂ) : Prop :=
  ∀ x : ℕ → X, IsCauchySeq d x →
    ∃ l : X,
      Tendsto (fun n ↦ d (x n) l) atTop (nhds (d l l)) ∧
        Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds (d l l))

/-- Definitional unfolding of `ComplexMetric.IsComplexMetricLikeComplete`. -/
lemma isComplexMetricLikeComplete_def (d : X → X → ℂ) :
    IsComplexMetricLikeComplete d =
      (∀ x : ℕ → X, IsCauchySeq d x →
        ∃ l : X,
          Tendsto (fun n ↦ d (x n) l) atTop (nhds (d l l)) ∧
            Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds (d l l))) := rfl

/-- Unfolding characterization of `ComplexMetric.IsComplexMetricLikeComplete`. -/
@[grind =]
lemma isComplexMetricLikeComplete_iff {d : X → X → ℂ} :
    IsComplexMetricLikeComplete d ↔
      ∀ x : ℕ → X, IsCauchySeq d x →
        ∃ l : X,
          Tendsto (fun n ↦ d (x n) l) atTop (nhds (d l l)) ∧
            Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds (d l l)) := Iff.rfl

/-- Compatibility alias for `ComplexMetric.IsComplexMetricLikeComplete`. -/
abbrev IsComplete (d : X → X → ℂ) : Prop :=
  IsComplexMetricLikeComplete d

/-- Definitional unfolding of `ComplexMetric.IsComplete`. -/
lemma isComplete_def (d : X → X → ℂ) :
    IsComplete d =
      (∀ x : ℕ → X, IsCauchySeq d x →
        ∃ l : X,
          Tendsto (fun n ↦ d (x n) l) atTop (nhds (d l l)) ∧
            Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds (d l l))) := rfl

/-- Unfolding characterization of `ComplexMetric.IsComplete`. -/
lemma isComplete_iff {d : X → X → ℂ} :
    IsComplete d ↔
      ∀ x : ℕ → X, IsCauchySeq d x →
        ∃ l : X,
          Tendsto (fun n ↦ d (x n) l) atTop (nhds (d l l)) ∧
            Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds (d l l)) := Iff.rfl

/-- A CVML space $(X, d)$ is *weakly complete* if every Cauchy sequence converges to some
$x \in X$. -/
def IsWeaklyComplete (d : X → X → ℂ) : Prop :=
  ∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l

/-- Definitional unfolding of `ComplexMetric.IsWeaklyComplete`. -/
lemma isWeaklyComplete_def (d : X → X → ℂ) :
    IsWeaklyComplete d = (∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l) := rfl

/-- Unfolding characterization of `ComplexMetric.IsWeaklyComplete`. -/
@[grind =]
lemma isWeaklyComplete_iff {d : X → X → ℂ} :
    IsWeaklyComplete d ↔ ∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l := Iff.rfl

/-- Modulus convergence characterization: in a CVML space $(X, d)$, $(x_n)$ converges to $x$ iff
$\lim_{n \to \infty} \|d(x_n, x) - d(x, x)\| = 0$. -/
theorem IsComplexMetricLike.convergesTo_iff_tendsto_norm {d : X → X → ℂ}
    (hd : IsComplexMetricLike d) {x : ℕ → X} {x₀ : X} :
    ConvergesTo d x x₀ ↔ Tendsto (fun n ↦ ‖d (x n) x₀ - d x₀ x₀‖) atTop (nhds 0) := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  constructor
  · intro h α hα
    let r : ℂ := ((α / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)
    have hr_pos : strictLt 0 r := by
      rw [strictLt_iff]
      have hpos : 0 < α / Real.sqrt 2 := div_pos hα (Real.sqrt_pos.mpr zero_lt_two)
      simp only [r, Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.one_re,
        Complex.I_re, add_zero, Complex.ofReal_im, Complex.add_im, Complex.one_im,
        Complex.I_im, zero_add, sub_zero, mul_one, Complex.mul_im,
        Complex.zero_re, Complex.zero_im]
      exact ⟨hpos, hpos⟩
    rcases h r hr_pos with ⟨n₀, hn₀⟩
    refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
    have hmem := hn₀ n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) hn)
    rw [mem_ball_iff, hd.symm x₀ (x n)] at hmem
    have hnorm_lt : ‖abs (d (x n) x₀ - d x₀ x₀)‖ < ‖r‖ :=
      norm_lt_norm_of_nonneg_of_lt (abs_nonneg _) (lt_of_strictLt hmem)
    rw [norm_abs_eq] at hnorm_lt
    have hr_norm : ‖r‖ = α := by
      have h1I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        norm_num
      rw [show r = ((α / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) from rfl,
        norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hα (Real.sqrt_pos.mpr zero_lt_two)), h1I,
        div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
    rw [hr_norm] at hnorm_lt
    simpa [Real.dist_eq] using hnorm_lt
  · intro h r hr
    rcases exists_pos_one_add_I_strictLt hr with ⟨α, hα, hαr⟩
    rcases h α hα with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hdist := hn₀ n (le_of_lt hn)
    rw [Real.dist_eq, sub_zero, abs_norm] at hdist
    rw [mem_ball_iff, hd.symm x₀ (x n)]
    have h1 : le (abs (d (x n) x₀ - d x₀ x₀)) ((1 + Complex.I) * (‖d (x n) x₀ - d x₀ x₀‖ : ℂ)) :=
      abs_le_one_add_I_mul_norm _
    have h2 : strictLt ((1 + Complex.I) * (‖d (x n) x₀ - d x₀ x₀‖ : ℂ))
        ((1 + Complex.I) * (α : ℂ)) := by
      rw [strictLt_iff]
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
        Complex.ofReal_re, one_mul, Complex.add_im, Complex.one_im, Complex.I_im, zero_add,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, add_zero]
      exact ⟨hdist, hdist⟩
    exact strictLt_of_le_of_strictLt h1 (strictLt_trans h2 hαr)

/-- Completeness of a CVML space always implies weak completeness. -/
theorem IsComplexMetricLikeComplete.isWeaklyComplete {d : X → X → ℂ} (hd : IsComplexMetricLike d)
    (hc : IsComplexMetricLikeComplete d) : IsWeaklyComplete d := by
  intro x hx
  rcases hc x hx with ⟨l, hl, _⟩
  refine ⟨l, hd.convergesTo_iff_tendsto_norm.mpr ?_⟩
  have hsub : Tendsto (fun n ↦ d (x n) l - d l l) atTop (nhds 0) := by
    simpa using hl.sub_const (d l l)
  simpa using hsub.norm

/-- Compatibility alias for `ComplexMetric.IsComplexMetricLikeComplete.isWeaklyComplete`. -/
theorem IsComplete.isWeaklyComplete {d : X → X → ℂ} (hd : IsComplexMetricLike d)
    (hc : IsComplete d) : IsWeaklyComplete d :=
  IsComplexMetricLikeComplete.isWeaklyComplete hd hc

/-- When $d(x, x) = 0$ for all $x \in X$ (such as complex valued metrics), weak completeness is
equivalent to completeness. -/
theorem IsComplexMetricLike.isWeaklyComplete_iff_isComplete_of_self_eq_zero {d : X → X → ℂ}
    (hd : IsComplexMetricLike d) (hself : ∀ x : X, d x x = 0) :
    IsWeaklyComplete d ↔ IsComplexMetricLikeComplete d := by
  refine ⟨fun hw x hx ↦ ?_, fun hc ↦ hc.isWeaklyComplete hd⟩
  rcases hw x hx with ⟨l, hl⟩
  have hnorm : Tendsto (fun n ↦ ‖d (x n) l‖) atTop (nhds 0) := by
    simpa [hself l] using hd.convergesTo_iff_tendsto_norm.mp hl
  have hl_tend : Tendsto (fun n ↦ d (x n) l) atTop (nhds (d l l)) := by
    rw [hself l]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  refine ⟨l, hl_tend, ?_⟩
  rcases hx with ⟨z₀, hz₀⟩
  have hprod : Tendsto (fun p : ℕ × ℕ ↦ d (x p.1) (x p.2)) (atTop ×ˢ atTop) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_atTop] at hnorm
    rcases hnorm (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine Filter.mem_prod_iff.mpr ⟨Set.Ici N, Filter.Ici_mem_atTop N,
      Set.Ici N, Filter.Ici_mem_atTop N, fun p hp ↦ ?_⟩
    have htri : le (d (x p.1) (x p.2)) (d (x p.1) l + d l (x p.2)) :=
      hd.triangle (x p.1) (x p.2) l
    have hle : ‖d (x p.1) (x p.2)‖ ≤ ‖d (x p.1) l + d l (x p.2)‖ :=
      norm_le_norm_of_nonneg_of_le (hd.nonneg _ _) htri
    have h1 : ‖d (x p.1) l‖ < ε / 2 := by
      simpa [Real.dist_eq] using hN p.1 hp.1
    have h2 : ‖d l (x p.2)‖ < ε / 2 := by
      rw [hd.symm l (x p.2)]
      simpa [Real.dist_eq] using hN p.2 hp.2
    have hnorm_sum : ‖d (x p.1) (x p.2)‖ < ε :=
      lt_of_le_of_lt (hle.trans (norm_add_le _ _)) (by linarith)
    simpa [Real.dist_eq] using hnorm_sum
  rwa [hself l]

/-- Two points $x, y \in X$ are *quasi-equal* if there exists a sequence $(x_n)$ converging to
both $x$ and $y$. -/
def QuasiEqual (d : X → X → ℂ) (x y : X) : Prop :=
  ∃ seq : ℕ → X, ConvergesTo d seq x ∧ ConvergesTo d seq y

/-- Definitional unfolding of `ComplexMetric.QuasiEqual`. -/
lemma quasiEqual_def (d : X → X → ℂ) (x y : X) :
    QuasiEqual d x y = ∃ seq : ℕ → X, ConvergesTo d seq x ∧ ConvergesTo d seq y := rfl

/-- Unfolding characterization of `ComplexMetric.QuasiEqual`. -/
@[grind =]
lemma quasiEqual_iff {d : X → X → ℂ} {x y : X} :
    QuasiEqual d x y ↔ ∃ seq : ℕ → X, ConvergesTo d seq x ∧ ConvergesTo d seq y := Iff.rfl

/-- Two points $x, y \in X$ are *completely separate* if $d(x, x) + d(y, y) \prec d(x, y)$. -/
def CompletelySeparate (d : X → X → ℂ) (x y : X) : Prop :=
  strictLt (d x x + d y y) (d x y)

/-- Definitional unfolding of `ComplexMetric.CompletelySeparate`. -/
lemma completelySeparate_def (d : X → X → ℂ) (x y : X) :
    CompletelySeparate d x y = strictLt (d x x + d y y) (d x y) := rfl

/-- Unfolding characterization of `ComplexMetric.CompletelySeparate`. -/
@[grind =]
lemma completelySeparate_iff {d : X → X → ℂ} {x y : X} :
    CompletelySeparate d x y ↔ strictLt (d x x + d y y) (d x y) := Iff.rfl

/-- In a CVML space, no sequence can converge simultaneously to two completely separate points. -/
theorem IsComplexMetricLike.not_convergesTo_both_of_completelySeparate {d : X → X → ℂ}
    (hd : IsComplexMetricLike d) {x y : X} (hsep : CompletelySeparate d x y) (seq : ℕ → X) :
    ¬ (ConvergesTo d seq x ∧ ConvergesTo d seq y) := by
  rintro ⟨hx, hy⟩
  rw [completelySeparate_iff, strictLt_iff] at hsep
  let r : ℂ := d x y - d x x - d y y
  have hr_pos : strictLt 0 r := by
    rw [strictLt_iff]
    simp only [r, Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im]
    simp only [Complex.add_re, Complex.add_im] at hsep
    exact ⟨by linarith [hsep.1], by linarith [hsep.2]⟩
  let r₁ : ℂ := ((1 / 3 : ℝ) : ℂ) * r
  have hr₁_pos : strictLt 0 r₁ := by
    simpa [r₁] using mul_strictLt_mul_of_pos_left_ofReal (by norm_num : (0 : ℝ) < 1 / 3) hr_pos
  rcases (convergesTo_iff.mp hx) r₁ hr₁_pos with ⟨N₁, hN₁⟩
  rcases (convergesTo_iff.mp hy) r₁ hr₁_pos with ⟨N₂, hN₂⟩
  let N := max N₁ N₂ + 1
  have hmem₁ := hN₁ N (Nat.lt_succ_of_le (le_max_left N₁ N₂))
  have hmem₂ := hN₂ N (Nat.lt_succ_of_le (le_max_right N₁ N₂))
  rw [mem_ball_iff] at hmem₁ hmem₂
  have htri : le (d x y) (abs (d x (seq N) - d x x) + abs (d (seq N) y - d y y) +
      d x x + d y y) := by
    have h2 : le (d x y) (d x (seq N) + d (seq N) y) := hd.triangle x y (seq N)
    have h3 : le (d x (seq N) + d (seq N) y) (abs (d x (seq N) - d x x) +
        abs (d (seq N) y - d y y) + d x x + d y y) := by
      have hid : d x (seq N) + d (seq N) y =
          (d x (seq N) - d x x) + (d (seq N) y - d y y) + d x x + d y y := by ring
      rw [hid]
      have hsub1 : le (d x (seq N) - d x x) (abs (d x (seq N) - d x x)) := by
        rw [le_iff]
        exact ⟨le_abs_self _, le_abs_self _⟩
      have hsub2 : le (d (seq N) y - d y y) (abs (d (seq N) y - d y y)) := by
        rw [le_iff]
        exact ⟨le_abs_self _, le_abs_self _⟩
      exact add_le_add (add_le_add (add_le_add hsub1 hsub2) (le_refl _)) (le_refl _)
    exact le_trans h2 h3
  have hlt1 : strictLt (abs (d x (seq N) - d x x) + abs (d (seq N) y - d y y))
      (r₁ + r₁) := by
    rw [hd.symm y (seq N)] at hmem₂
    exact add_strictLt_add hmem₁ hmem₂
  have hlt2 : strictLt (d x y) (r₁ + r₁ + d x x + d y y) :=
    strictLt_of_le_of_strictLt htri
      (by
        rw [strictLt_iff]
        rw [strictLt_iff] at hlt1
        simp only [Complex.add_re, Complex.add_im] at hlt1 ⊢
        exact ⟨by linarith [hlt1.1], by linarith [hlt1.2]⟩)
  have hr_eq : r₁ + r₁ + d x x + d y y =
      ((2 / 3 : ℝ) : ℂ) * d x y + ((1 / 3 : ℝ) : ℂ) * (d x x + d y y) := by
    simp only [r₁, r]
    push_cast
    ring
  rw [hr_eq, strictLt_iff] at hlt2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hlt2
  simp only [Complex.add_re, Complex.add_im] at hsep
  linarith [hlt2.1, hsep.1]

/-- Completely separate points in a CVML space are never quasi-equal. -/
theorem IsComplexMetricLike.not_quasiEqual_of_completelySeparate {d : X → X → ℂ}
    (hd : IsComplexMetricLike d) {x y : X} (hsep : CompletelySeparate d x y) :
    ¬ QuasiEqual d x y := by
  rintro ⟨seq, hx, hy⟩
  exact hd.not_convergesTo_both_of_completelySeparate hsep seq ⟨hx, hy⟩

end ConvergenceAndSeparation

/-! ### Cluster Points, Closure, Limit Points, and Closed Sets -/

section ClusterAndLimitPoints

variable {X : Type*}

/-- A point $x_0 \in X$ is a *cluster point* of $A \subseteq X$ in a CVML space $(X, d)$ if for
every $0 \prec r \in \mathbb{C}$ there exists $a \in A$ with
$|d(a, x_0) - d(x_0, x_0)|_c \prec r$. -/
def IsClusterPoint (d : X → X → ℂ) (A : Set X) (x₀ : X) : Prop :=
  ∀ r : ℂ, strictLt 0 r → ∃ a ∈ A, strictLt (abs (d a x₀ - d x₀ x₀)) r

/-- Definitional unfolding of `ComplexMetric.IsClusterPoint`. -/
lemma isClusterPoint_def (d : X → X → ℂ) (A : Set X) (x₀ : X) :
    IsClusterPoint d A x₀ =
      (∀ r : ℂ, strictLt 0 r → ∃ a ∈ A, strictLt (abs (d a x₀ - d x₀ x₀)) r) := rfl

/-- Unfolding characterization of `ComplexMetric.IsClusterPoint`. -/
@[grind =]
lemma isClusterPoint_iff {d : X → X → ℂ} {A : Set X} {x₀ : X} :
    IsClusterPoint d A x₀ ↔
      ∀ r : ℂ, strictLt 0 r → ∃ a ∈ A, strictLt (abs (d a x₀ - d x₀ x₀)) r := Iff.rfl

/-- The closure $\overline{A}$ of $A \subseteq X$, consisting of all cluster points of $A$. -/
def closure (d : X → X → ℂ) (A : Set X) : Set X :=
  {x₀ | IsClusterPoint d A x₀}

/-- Definitional unfolding of `ComplexMetric.closure`. -/
lemma closure_def (d : X → X → ℂ) (A : Set X) :
    closure d A = {x₀ | IsClusterPoint d A x₀} := rfl

/-- Membership characterization for `ComplexMetric.closure`. -/
@[simp, grind =]
lemma mem_closure_iff {d : X → X → ℂ} {A : Set X} {x₀ : X} :
    x₀ ∈ closure d A ↔ IsClusterPoint d A x₀ := Iff.rfl

/-- Open-ball intersection characterization of $\overline{A}$:
$x_0 \in \overline{A} \iff \forall 0 \prec r,\ (N(x_0, r) \cap A).\mathrm{Nonempty}$. -/
theorem IsComplexMetricLike.mem_closure_iff_ball_inter_nonempty {d : X → X → ℂ}
    (hd : IsComplexMetricLike d) {A : Set X} {x₀ : X} :
    x₀ ∈ closure d A ↔ ∀ r : ℂ, strictLt 0 r → (ball d x₀ r ∩ A).Nonempty := by
  rw [mem_closure_iff, isClusterPoint_iff]
  constructor
  · intro h r hr
    rcases h r hr with ⟨a, ha, hlt⟩
    refine ⟨a, ?_, ha⟩
    rwa [mem_ball_iff, hd.symm x₀ a]
  · intro h r hr
    rcases h r hr with ⟨a, ha_ball, ha⟩
    rw [mem_ball_iff, hd.symm x₀ a] at ha_ball
    exact ⟨a, ha, ha_ball⟩

/-- Every subset is contained in its closure: $A \subseteq \overline{A}$. -/
theorem subset_closure (d : X → X → ℂ) (A : Set X) : A ⊆ closure d A := by
  intro x₀ hx₀ r hr
  exact ⟨x₀, hx₀, by simpa [sub_self, abs_zero] using hr⟩

/-- Sequential characterization of closure in a CVML space:
$x_0 \in \overline{A}$ iff there exists a sequence $(a_n)$ in $A$ converging to $x_0$. -/
theorem IsComplexMetricLike.mem_closure_iff_exists_seq_convergesTo {d : X → X → ℂ}
    (hd : IsComplexMetricLike d) {A : Set X} {x₀ : X} :
    x₀ ∈ closure d A ↔ ∃ a : ℕ → X, (∀ n, a n ∈ A) ∧ ConvergesTo d a x₀ := by
  constructor
  · intro hx₀
    rw [mem_closure_iff, isClusterPoint_iff] at hx₀
    have hex : ∀ n : ℕ, ∃ a ∈ A,
        strictLt (abs (d a x₀ - d x₀ x₀)) ((1 + Complex.I) / ((n : ℂ) + 1)) := by
      intro n
      refine hx₀ ((1 + Complex.I) / ((n : ℂ) + 1)) ?_
      rw [strictLt_iff]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv : ((1 + Complex.I) / ((n : ℂ) + 1)) =
          (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * (1 + Complex.I) := by
        push_cast
        ring
      rw [hdiv]
      simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.ofReal_re,
        Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.ofReal_im,
        Complex.add_im, Complex.one_im, Complex.I_im, zero_add, sub_zero,
        mul_one, Complex.mul_im]
      exact ⟨one_div_pos.mpr hn, one_div_pos.mpr hn⟩
    choose a haA ha_lt using hex
    refine ⟨a, haA, hd.convergesTo_iff_tendsto_norm.mpr ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (Real.sqrt 2 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm_lt : ‖abs (d (a n) x₀ - d x₀ x₀)‖ <
        ‖((1 + Complex.I) / ((n : ℂ) + 1))‖ :=
      norm_lt_norm_of_nonneg_of_lt (abs_nonneg _) (lt_of_strictLt (ha_lt n))
    rw [norm_abs_eq] at hnorm_lt
    have hr_norm : ‖((1 + Complex.I) / ((n : ℂ) + 1))‖ = Real.sqrt 2 / ((n : ℝ) + 1) := by
      rw [norm_div, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos,
        Complex.norm_def, Complex.normSq_apply]
      norm_num
    have hbound : Real.sqrt 2 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have hN' : Real.sqrt 2 / ε < (n : ℝ) + 1 := by
        have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hmul := (div_lt_iff₀ hε).mp hN'
      linarith
    have hfin := hnorm_lt.trans (by rw [hr_norm]; exact hbound)
    simpa [Real.dist_eq] using hfin
  · rintro ⟨a, haA, ha_conv⟩
    rw [hd.mem_closure_iff_ball_inter_nonempty]
    intro r hr
    rcases (convergesTo_iff.mp ha_conv) r hr with ⟨n₀, hn₀⟩
    exact ⟨a (n₀ + 1), hn₀ (n₀ + 1) (Nat.lt_succ_self n₀), haA (n₀ + 1)⟩

/-- A point $x_0 \in X$ is a *limit point* of $A \subseteq X$ if
$N(x_0, r) \cap (A \setminus \{x_0\}) \ne \emptyset$ for all $0 \prec r \in \mathbb{C}$. -/
def IsLimitPoint (d : X → X → ℂ) (A : Set X) (x₀ : X) : Prop :=
  ∀ r : ℂ, strictLt 0 r → (ball d x₀ r ∩ (A \ {x₀})).Nonempty

/-- Definitional unfolding of `ComplexMetric.IsLimitPoint`. -/
lemma isLimitPoint_def (d : X → X → ℂ) (A : Set X) (x₀ : X) :
    IsLimitPoint d A x₀ =
      (∀ r : ℂ, strictLt 0 r → (ball d x₀ r ∩ (A \ {x₀})).Nonempty) := rfl

/-- Unfolding characterization of `ComplexMetric.IsLimitPoint`. -/
@[grind =]
lemma isLimitPoint_iff {d : X → X → ℂ} {A : Set X} {x₀ : X} :
    IsLimitPoint d A x₀ ↔ ∀ r : ℂ, strictLt 0 r → (ball d x₀ r ∩ (A \ {x₀})).Nonempty := Iff.rfl

/-- The derived set $A'$ of all limit points of $A$ in $(X, d)$. -/
def derivedSet (d : X → X → ℂ) (A : Set X) : Set X :=
  {x₀ | IsLimitPoint d A x₀}

/-- Definitional unfolding of `ComplexMetric.derivedSet`. -/
lemma derivedSet_def (d : X → X → ℂ) (A : Set X) :
    derivedSet d A = {x₀ | IsLimitPoint d A x₀} := rfl

/-- Membership characterization for `ComplexMetric.derivedSet`. -/
@[simp, grind =]
lemma mem_derivedSet_iff {d : X → X → ℂ} {A : Set X} {x₀ : X} :
    x₀ ∈ derivedSet d A ↔ IsLimitPoint d A x₀ := Iff.rfl

/-- A subset $A \subseteq X$ is *closed* in $(X, d)$ if $A' \subseteq A$. -/
def IsClosedSet (d : X → X → ℂ) (A : Set X) : Prop :=
  derivedSet d A ⊆ A

/-- Definitional unfolding of `ComplexMetric.IsClosedSet`. -/
lemma isClosedSet_def (d : X → X → ℂ) (A : Set X) :
    IsClosedSet d A = (derivedSet d A ⊆ A) := rfl

/-- Unfolding characterization of `ComplexMetric.IsClosedSet`. -/
@[grind =]
lemma isClosedSet_iff {d : X → X → ℂ} {A : Set X} :
    IsClosedSet d A ↔ derivedSet d A ⊆ A := Iff.rfl

/-- In any CVML space, $\overline{A} = A \cup A'$. -/
theorem IsComplexMetricLike.closure_eq_union_derivedSet {d : X → X → ℂ}
    (hd : IsComplexMetricLike d) (A : Set X) :
    closure d A = A ∪ derivedSet d A := by
  ext x₀
  constructor
  · intro hx₀
    by_cases hmem : x₀ ∈ A
    · exact Or.inl hmem
    · refine Or.inr ?_
      rw [mem_derivedSet_iff, isLimitPoint_iff]
      intro r hr
      rcases (hd.mem_closure_iff_ball_inter_nonempty.mp hx₀) r hr with ⟨a, ha_ball, haA⟩
      exact ⟨a, ha_ball, haA, fun hax ↦ hmem (hax ▸ haA)⟩
  · rintro (hmem | hlim)
    · exact subset_closure d A hmem
    · rw [hd.mem_closure_iff_ball_inter_nonempty]
      intro r hr
      rcases (mem_derivedSet_iff.mp hlim) r hr with ⟨a, ha_ball, ha_diff⟩
      exact ⟨a, ha_ball, ha_diff.1⟩

/-- A subset $A \subseteq X$ in a CVML space is closed ($A' \subseteq A$) iff $\overline{A} = A$. -/
theorem IsComplexMetricLike.isClosedSet_iff_closure_eq {d : X → X → ℂ}
    (hd : IsComplexMetricLike d) {A : Set X} :
    IsClosedSet d A ↔ closure d A = A := by
  rw [isClosedSet_iff, hd.closure_eq_union_derivedSet]
  exact ⟨fun h ↦ union_eq_self_of_subset_right h, fun h ↦ by
    calc derivedSet d A ⊆ A ∪ derivedSet d A := Set.subset_union_right
      _ = A := h⟩

end ClusterAndLimitPoints

/-! ### Complex Diameter and Bounded Sets -/

section Diameter

variable {X : Type*}

/-- Extended complex diameter $\mathrm{ediam}_c(A) \in [0, \infty] \times [0, \infty]$ of a subset
$A \subseteq X$, avoiding real-`sSup` totalization defaults on unbounded sets. -/
noncomputable def ediam (d : X → X → ℂ) (A : Set X) : ℝ≥0∞ × ℝ≥0∞ :=
  (sSup {u : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
      u = ENNReal.ofReal |(d x y - d x x).re| ∨ u = ENNReal.ofReal |(d x y - d y y).re|},
    sSup {v : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
      v = ENNReal.ofReal |(d x y - d x x).im| ∨ v = ENNReal.ofReal |(d x y - d y y).im|})

/-- Definitional unfolding of `ComplexMetric.ediam`. -/
lemma ediam_def (d : X → X → ℂ) (A : Set X) :
    ediam d A =
      (sSup {u : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
          u = ENNReal.ofReal |(d x y - d x x).re| ∨ u = ENNReal.ofReal |(d x y - d y y).re|},
        sSup {v : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
          v = ENNReal.ofReal |(d x y - d x x).im| ∨ v = ENNReal.ofReal |(d x y - d y y).im|}) := rfl

/-- The empty set has extended complex diameter `(0, 0)`. -/
@[simp]
lemma ediam_empty (d : X → X → ℂ) : ediam d (∅ : Set X) = (0, 0) := by
  simp [ediam_def]

/-- A subset $A \subseteq X$ is *bounded* if $|\mathrm{diam}_c(A)| < \infty$, formalized without
junk values as both coordinates of `ComplexMetric.ediam d A` being finite (`≠ ⊤`). -/
def IsBoundedSet (d : X → X → ℂ) (A : Set X) : Prop :=
  (ediam d A).1 ≠ ⊤ ∧ (ediam d A).2 ≠ ⊤

/-- Definitional unfolding of `ComplexMetric.IsBoundedSet`. -/
lemma isBoundedSet_def (d : X → X → ℂ) (A : Set X) :
    IsBoundedSet d A = ((ediam d A).1 ≠ ⊤ ∧ (ediam d A).2 ≠ ⊤) := rfl

/-- Unfolding characterization of `ComplexMetric.IsBoundedSet`. -/
@[grind =]
lemma isBoundedSet_iff {d : X → X → ℂ} {A : Set X} :
    IsBoundedSet d A ↔ (ediam d A).1 ≠ ⊤ ∧ (ediam d A).2 ≠ ⊤ := Iff.rfl

/-- Finite complex diameter $\mathrm{diam}_c(A) \in \mathbb{C}_{\succsim 0}$ of a subset
$A \subseteq X$ (intended for use when `ComplexMetric.IsBoundedSet d A` holds). -/
noncomputable def diam (d : X → X → ℂ) (A : Set X) : ℂ :=
  ⟨sSup {r : ℝ | ∃ x ∈ A, ∃ y ∈ A,
      r = |(d x y - d x x).re| ∨ r = |(d x y - d y y).re|},
    sSup {r : ℝ | ∃ x ∈ A, ∃ y ∈ A,
      r = |(d x y - d x x).im| ∨ r = |(d x y - d y y).im|}⟩

/-- Definitional unfolding of `ComplexMetric.diam`. -/
lemma diam_def (d : X → X → ℂ) (A : Set X) :
    diam d A =
      ⟨sSup {r : ℝ | ∃ x ∈ A, ∃ y ∈ A,
          r = |(d x y - d x x).re| ∨ r = |(d x y - d y y).re|},
        sSup {r : ℝ | ∃ x ∈ A, ∃ y ∈ A,
          r = |(d x y - d x x).im| ∨ r = |(d x y - d y y).im|}⟩ := rfl

/-- The empty set has complex diameter `0`. -/
@[simp]
lemma diam_empty (d : X → X → ℂ) : diam d (∅ : Set X) = 0 := by
  apply Complex.ext <;> simp [diam_def]

/-- Order-boundedness equivalence for `ComplexMetric.IsBoundedSet`: $A$ is bounded iff there
exists $0 \precsim M \in \mathbb{C}$ bounding $|d(x, y) - d(x, x)|_c$ and
$|d(x, y) - d(y, y)|_c$ for all $x, y \in A$. -/
theorem isBoundedSet_iff_bddAbove {d : X → X → ℂ} {A : Set X} :
    IsBoundedSet d A ↔
      ∃ M : ℂ, le 0 M ∧ ∀ x ∈ A, ∀ y ∈ A,
        le (abs (d x y - d x x)) M ∧ le (abs (d x y - d y y)) M := by
  rw [isBoundedSet_iff, ediam_def]
  constructor
  · rintro ⟨h1, h2⟩
    let U : Set ℝ≥0∞ := {u : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
      u = ENNReal.ofReal |(d x y - d x x).re| ∨ u = ENNReal.ofReal |(d x y - d y y).re|}
    let V : Set ℝ≥0∞ := {v : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
      v = ENNReal.ofReal |(d x y - d x x).im| ∨ v = ENNReal.ofReal |(d x y - d y y).im|}
    have h1' : sSup U ≠ ⊤ := h1
    have h2' : sSup V ≠ ⊤ := h2
    refine ⟨⟨(sSup U).toReal, (sSup V).toReal⟩, ?_, ?_⟩
    · rw [le_iff]
      exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
    · intro x hx y hy
      have hu1 : ENNReal.ofReal |(d x y - d x x).re| ≤ sSup U :=
        le_sSup ⟨x, hx, y, hy, Or.inl rfl⟩
      have hu2 : ENNReal.ofReal |(d x y - d y y).re| ≤ sSup U :=
        le_sSup ⟨x, hx, y, hy, Or.inr rfl⟩
      have hv1 : ENNReal.ofReal |(d x y - d x x).im| ≤ sSup V :=
        le_sSup ⟨x, hx, y, hy, Or.inl rfl⟩
      have hv2 : ENNReal.ofReal |(d x y - d y y).im| ≤ sSup V :=
        le_sSup ⟨x, hx, y, hy, Or.inr rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa [abs_re] using (ENNReal.ofReal_le_iff_le_toReal h1').mp hu1
      · simpa [abs_im] using (ENNReal.ofReal_le_iff_le_toReal h2').mp hv1
      · simpa [abs_re] using (ENNReal.ofReal_le_iff_le_toReal h1').mp hu2
      · simpa [abs_im] using (ENNReal.ofReal_le_iff_le_toReal h2').mp hv2
  · rintro ⟨M, hM0, hM⟩
    rw [le_iff] at hM0
    have hs1 : sSup {u : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
        u = ENNReal.ofReal |(d x y - d x x).re| ∨ u = ENNReal.ofReal |(d x y - d y y).re|} ≤
        ENNReal.ofReal M.re := by
      refine sSup_le ?_
      rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
      · exact ENNReal.ofReal_le_ofReal (by simpa [abs_re] using (hM x hx y hy).1.1)
      · exact ENNReal.ofReal_le_ofReal (by simpa [abs_re] using (hM x hx y hy).2.1)
    have hs2 : sSup {v : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
        v = ENNReal.ofReal |(d x y - d x x).im| ∨ v = ENNReal.ofReal |(d x y - d y y).im|} ≤
        ENNReal.ofReal M.im := by
      refine sSup_le ?_
      rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
      · exact ENNReal.ofReal_le_ofReal (by simpa [abs_im] using (hM x hx y hy).1.2)
      · exact ENNReal.ofReal_le_ofReal (by simpa [abs_im] using (hM x hx y hy).2.2)
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs1,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs2⟩

/-- For any bounded subset $A \subseteq X$, `ComplexMetric.ediam d A` agrees coordinatewise with
`ENNReal.ofReal` of `ComplexMetric.diam d A`. -/
theorem ediam_eq_ofReal_diam_of_isBoundedSet {d : X → X → ℂ} {A : Set X}
    (hA : IsBoundedSet d A) :
    ediam d A = (ENNReal.ofReal (diam d A).re, ENNReal.ofReal (diam d A).im) := by
  rcases A.eq_empty_or_nonempty with hAe | ⟨x₀, hx₀⟩
  · subst hAe
    simp
  · rcases isBoundedSet_iff_bddAbove.mp hA with ⟨M, _, hM⟩
    let Sre : Set ℝ := {r : ℝ | ∃ x ∈ A, ∃ y ∈ A,
      r = |(d x y - d x x).re| ∨ r = |(d x y - d y y).re|}
    let Sim : Set ℝ := {r : ℝ | ∃ x ∈ A, ∃ y ∈ A,
      r = |(d x y - d x x).im| ∨ r = |(d x y - d y y).im|}
    have hSne_re : Sre.Nonempty := ⟨|(d x₀ x₀ - d x₀ x₀).re|, x₀, hx₀, x₀, hx₀, Or.inl rfl⟩
    have hSne_im : Sim.Nonempty := ⟨|(d x₀ x₀ - d x₀ x₀).im|, x₀, hx₀, x₀, hx₀, Or.inl rfl⟩
    have hBdd_re : BddAbove Sre := ⟨M.re, by
      rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
      · exact (hM x hx y hy).1.1
      · exact (hM x hx y hy).2.1⟩
    have hBdd_im : BddAbove Sim := ⟨M.im, by
      rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
      · exact (hM x hx y hy).1.2
      · exact (hM x hx y hy).2.2⟩
    have h1 : sSup {u : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
        u = ENNReal.ofReal |(d x y - d x x).re| ∨ u = ENNReal.ofReal |(d x y - d y y).re|} ≠ ⊤ :=
      hA.1
    have h2 : sSup {v : ℝ≥0∞ | ∃ x ∈ A, ∃ y ∈ A,
        v = ENNReal.ofReal |(d x y - d x x).im| ∨ v = ENNReal.ofReal |(d x y - d y y).im|} ≠ ⊤ :=
      hA.2
    rw [ediam_def, diam_def]
    ext1
    · dsimp only
      refine _root_.le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
        · exact ENNReal.ofReal_le_ofReal (le_csSup hBdd_re ⟨x, hx, y, hy, Or.inl rfl⟩)
        · exact ENNReal.ofReal_le_ofReal (le_csSup hBdd_re ⟨x, hx, y, hy, Or.inr rfl⟩)
      · rw [ENNReal.ofReal_le_iff_le_toReal h1]
        refine csSup_le hSne_re ?_
        rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
        · exact (ENNReal.ofReal_le_iff_le_toReal h1).mp
            (le_sSup ⟨x, hx, y, hy, Or.inl rfl⟩)
        · exact (ENNReal.ofReal_le_iff_le_toReal h1).mp
            (le_sSup ⟨x, hx, y, hy, Or.inr rfl⟩)
    · dsimp only
      refine _root_.le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
        · exact ENNReal.ofReal_le_ofReal (le_csSup hBdd_im ⟨x, hx, y, hy, Or.inl rfl⟩)
        · exact ENNReal.ofReal_le_ofReal (le_csSup hBdd_im ⟨x, hx, y, hy, Or.inr rfl⟩)
      · rw [ENNReal.ofReal_le_iff_le_toReal h2]
        refine csSup_le hSne_im ?_
        rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
        · exact (ENNReal.ofReal_le_iff_le_toReal h2).mp
            (le_sSup ⟨x, hx, y, hy, Or.inl rfl⟩)
        · exact (ENNReal.ofReal_le_iff_le_toReal h2).mp
            (le_sSup ⟨x, hx, y, hy, Or.inr rfl⟩)

/-- Exact evaluation criterion for `ComplexMetric.diam`: if $A$ is nonempty, $0 \precsim z$, $z$
upper-bounds $|d(x, y) - d(x, x)|_c$ and $|d(x, y) - d(y, y)|_c$ on $A$, and values in $A$
approach both coordinates of $z$, then $A$ is bounded with $\mathrm{diam}_c(A) = z$. -/
theorem diam_eq_of_le_of_forall_lt {d : X → X → ℂ} {A : Set X} (hAne : A.Nonempty) {z : ℂ}
    (hz0 : le 0 z)
    (hupper : ∀ x ∈ A, ∀ y ∈ A, le (abs (d x y - d x x)) z ∧ le (abs (d x y - d y y)) z)
    (happrox : ∀ ε > 0, ∃ x ∈ A, ∃ y ∈ A,
      z.re - ε < |(d x y - d x x).re| ∧ z.im - ε < |(d x y - d x x).im|) :
    IsBoundedSet d A ∧ diam d A = z ∧
      ediam d A = (ENNReal.ofReal z.re, ENNReal.ofReal z.im) := by
  have hBdd : IsBoundedSet d A := isBoundedSet_iff_bddAbove.mpr ⟨z, hz0, hupper⟩
  rcases hAne with ⟨x₀, hx₀⟩
  let Sre : Set ℝ := {r : ℝ | ∃ x ∈ A, ∃ y ∈ A,
    r = |(d x y - d x x).re| ∨ r = |(d x y - d y y).re|}
  let Sim : Set ℝ := {r : ℝ | ∃ x ∈ A, ∃ y ∈ A,
    r = |(d x y - d x x).im| ∨ r = |(d x y - d y y).im|}
  have hSne_re : Sre.Nonempty := ⟨|(d x₀ x₀ - d x₀ x₀).re|, x₀, hx₀, x₀, hx₀, Or.inl rfl⟩
  have hSne_im : Sim.Nonempty := ⟨|(d x₀ x₀ - d x₀ x₀).im|, x₀, hx₀, x₀, hx₀, Or.inl rfl⟩
  have hdiam_eq : diam d A = z := by
    rw [diam_def]
    apply Complex.ext
    · refine _root_.le_antisymm ?_ ?_
      · refine csSup_le hSne_re ?_
        rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
        · exact (hupper x hx y hy).1.1
        · exact (hupper x hx y hy).2.1
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rcases happrox ε hε with ⟨x, hx, y, hy, hre, _⟩
        have hle_sup : |(d x y - d x x).re| ≤ sSup Sre :=
          le_csSup ⟨z.re, by
            rintro _ ⟨a, ha, b, hb, rfl | rfl⟩
            · exact (hupper a ha b hb).1.1
            · exact (hupper a ha b hb).2.1⟩ ⟨x, hx, y, hy, Or.inl rfl⟩
        change sSup Sre ≥ _ at hle_sup
        linarith
    · refine _root_.le_antisymm ?_ ?_
      · refine csSup_le hSne_im ?_
        rintro _ ⟨x, hx, y, hy, rfl | rfl⟩
        · exact (hupper x hx y hy).1.2
        · exact (hupper x hx y hy).2.2
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rcases happrox ε hε with ⟨x, hx, y, hy, _, him⟩
        have hle_sup : |(d x y - d x x).im| ≤ sSup Sim :=
          le_csSup ⟨z.im, by
            rintro _ ⟨a, ha, b, hb, rfl | rfl⟩
            · exact (hupper a ha b hb).1.2
            · exact (hupper a ha b hb).2.2⟩ ⟨x, hx, y, hy, Or.inl rfl⟩
        change sSup Sim ≥ _ at hle_sup
        linarith
  refine ⟨hBdd, hdiam_eq, ?_⟩
  rw [ediam_eq_ofReal_diam_of_isBoundedSet hBdd, hdiam_eq]

end Diameter

/-! ### Canonical Complex Metric-Like Witnesses -/

section Witnesses

/-- The rotated sum-of-moduli distance $d_\theta(z_1, z_2) = e^{i\theta}(|z_1| + |z_2|)$ on
$\mathbb{C}$. -/
noncomputable def phaseNormSumDist (θ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * ((‖z₁‖ + ‖z₂‖ : ℝ) : ℂ)

/-- Definitional unfolding of `ComplexMetric.phaseNormSumDist`. -/
lemma phaseNormSumDist_def (θ : ℝ) (z₁ z₂ : ℂ) :
    phaseNormSumDist θ z₁ z₂ =
      Complex.exp ((θ : ℂ) * Complex.I) * ((‖z₁‖ + ‖z₂‖ : ℝ) : ℂ) := rfl

/-- Pointwise evaluation for `ComplexMetric.phaseNormSumDist`. -/
@[simp, grind =]
lemma phaseNormSumDist_apply (θ : ℝ) (z₁ z₂ : ℂ) :
    phaseNormSumDist θ z₁ z₂ =
      Complex.exp ((θ : ℂ) * Complex.I) * ((‖z₁‖ + ‖z₂‖ : ℝ) : ℂ) := rfl

/-- For every $0 \le \theta \le \pi/2$, `ComplexMetric.phaseNormSumDist θ` is a CVML on
$\mathbb{C}$. -/
theorem isComplexMetricLike_phaseNormSumDist {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    IsComplexMetricLike (phaseNormSumDist θ) := by
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_mem_Icc ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hexp_re : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
    rw [Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hexp_im : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
    rw [Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re]
  refine ⟨fun z₁ z₂ ↦ ?_, fun z₁ z₂ h ↦ ?_, fun z₁ z₂ ↦ ?_, fun z₁ z₂ z₃ ↦ ?_⟩
  · rw [le_iff]
    simp only [phaseNormSumDist_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.mul_im, zero_add, Complex.zero_re, Complex.zero_im,
      hexp_re, hexp_im]
    exact ⟨mul_nonneg hcos (by positivity), mul_nonneg hsin (by positivity)⟩
  · rw [phaseNormSumDist_apply, mul_eq_zero] at h
    rcases h with hexp | hsum
    · exact False.elim (Complex.exp_ne_zero _ hexp)
    · have hreal : ‖z₁‖ + ‖z₂‖ = 0 := Complex.ofReal_eq_zero.mp hsum
      have hz1 : ‖z₁‖ = 0 := by linarith [norm_nonneg z₁, norm_nonneg z₂]
      have hz2 : ‖z₂‖ = 0 := by linarith [norm_nonneg z₁, norm_nonneg z₂]
      exact (norm_eq_zero.mp hz1).trans (norm_eq_zero.mp hz2).symm
  · simp [phaseNormSumDist_apply, add_comm]
  · rw [le_iff]
    simp only [phaseNormSumDist_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, zero_add,
      hexp_re, hexp_im]
    have hsum : ‖z₁‖ + ‖z₂‖ ≤ (‖z₁‖ + ‖z₃‖) + (‖z₃‖ + ‖z₂‖) := by
      linarith [norm_nonneg z₃]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Sharpness witness: outside $[0, \pi/2]$, e.g. at $\theta = \pi$,
`ComplexMetric.phaseNormSumDist θ` fails nonnegativity ($0 \precsim d(1, 1)$). -/
theorem not_isComplexMetricLike_phaseNormSumDist_pi :
    ¬ IsComplexMetricLike (phaseNormSumDist Real.pi) := by
  intro hd
  have h0 := hd.nonneg 1 1
  rw [le_iff] at h0
  simp [phaseNormSumDist_apply, Complex.exp_pi_mul_I] at h0
  linarith

/-- The imaginary maximum-norm distance $d(x, y) = i \max\{\|x\|, \|y\|\}$ on $\mathbb{C}$. -/
noncomputable def iMaxNormDist (x y : ℂ) : ℂ :=
  Complex.I * ((max ‖x‖ ‖y‖ : ℝ) : ℂ)

/-- Definitional unfolding of `ComplexMetric.iMaxNormDist`. -/
lemma iMaxNormDist_def (x y : ℂ) :
    iMaxNormDist x y = Complex.I * ((max ‖x‖ ‖y‖ : ℝ) : ℂ) := rfl

/-- Pointwise evaluation for `ComplexMetric.iMaxNormDist`. -/
@[simp, grind =]
lemma iMaxNormDist_apply (x y : ℂ) :
    iMaxNormDist x y = Complex.I * ((max ‖x‖ ‖y‖ : ℝ) : ℂ) := rfl

/-- `ComplexMetric.iMaxNormDist` is a CVML on $\mathbb{C}$. -/
theorem isComplexMetricLike_iMaxNormDist : IsComplexMetricLike iMaxNormDist := by
  refine ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [le_iff]
    simp [_root_.le_trans (norm_nonneg x) (le_max_left _ _)]
  · rw [iMaxNormDist_apply, mul_eq_zero] at h
    rcases h with hI | hmax
    · exact False.elim (Complex.I_ne_zero hI)
    · have hreal : max ‖x‖ ‖y‖ = 0 := Complex.ofReal_eq_zero.mp hmax
      have hx : ‖x‖ = 0 := _root_.le_antisymm ((le_max_left _ _).trans_eq hreal) (norm_nonneg x)
      have hy : ‖y‖ = 0 := _root_.le_antisymm ((le_max_right _ _).trans_eq hreal) (norm_nonneg y)
      exact (norm_eq_zero.mp hx).trans (norm_eq_zero.mp hy).symm
  · simp [iMaxNormDist_apply, max_comm]
  · rw [le_iff]
    simp only [iMaxNormDist_apply, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, Complex.add_re, add_zero, Std.le_refl,
      Complex.mul_im, one_mul, zero_add, Complex.add_im, _root_.sup_le_iff, true_and]
    refine ⟨_root_.le_trans (le_max_left _ _) (_root_.le_add_of_nonneg_right
        (_root_.le_trans (norm_nonneg z) (le_max_left ‖z‖ ‖y‖))),
      _root_.le_trans (le_max_right _ _) (_root_.le_add_of_nonneg_left
        (_root_.le_trans (norm_nonneg z) (le_max_right ‖x‖ ‖z‖)))⟩

/-- In $(\mathbb{C}, i \max\{\|\cdot\|, \|\cdot\|\})$, the sequence $x_n = i / (n + 1)$ converges
simultaneously to the distinct points $i$ and $2i$, so $i$ and $2i$ are quasi-equal. -/
theorem quasiEqual_iMaxNormDist_I_two_I :
    ConvergesTo iMaxNormDist (fun n : ℕ ↦ Complex.I / ((n : ℂ) + 1)) Complex.I ∧
      ConvergesTo iMaxNormDist (fun n : ℕ ↦ Complex.I / ((n : ℂ) + 1)) (2 * Complex.I) ∧
      QuasiEqual iMaxNormDist Complex.I (2 * Complex.I) ∧
      (Complex.I : ℂ) ≠ 2 * Complex.I := by
  have h1 : ConvergesTo iMaxNormDist (fun n : ℕ ↦ Complex.I / ((n : ℂ) + 1)) Complex.I := by
    rw [isComplexMetricLike_iMaxNormDist.convergesTo_iff_tendsto_norm]
    have hev : ∀ n : ℕ, ‖iMaxNormDist (Complex.I / ((n : ℂ) + 1)) Complex.I -
        iMaxNormDist Complex.I Complex.I‖ = 0 := by
      intro n
      have hnorm_le : ‖Complex.I / ((n : ℂ) + 1)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_I, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
      rw [iMaxNormDist_apply, iMaxNormDist_apply, Complex.norm_I, max_self,
        max_eq_right hnorm_le, sub_self, norm_zero]
    simp_rw [hev]
    exact tendsto_const_nhds
  have h2 : ConvergesTo iMaxNormDist (fun n : ℕ ↦ Complex.I / ((n : ℂ) + 1)) (2 * Complex.I) := by
    rw [isComplexMetricLike_iMaxNormDist.convergesTo_iff_tendsto_norm]
    have hev : ∀ n : ℕ, ‖iMaxNormDist (Complex.I / ((n : ℂ) + 1)) (2 * Complex.I) -
        iMaxNormDist (2 * Complex.I) (2 * Complex.I)‖ = 0 := by
      intro n
      have hnorm_le : ‖Complex.I / ((n : ℂ) + 1)‖ ≤ ‖(2 * Complex.I : ℂ)‖ := by
        rw [norm_div, Complex.norm_I, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          norm_mul, Complex.norm_I, mul_one,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
        have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
        linarith [abs_of_pos (zero_lt_two' ℝ)]
      rw [iMaxNormDist_apply, iMaxNormDist_apply, max_self,
        max_eq_right hnorm_le, sub_self, norm_zero]
    simp_rw [hev]
    exact tendsto_const_nhds
  refine ⟨h1, h2, ⟨_, h1, h2⟩, ?_⟩
  intro heq
  have him := congrArg Complex.im heq
  norm_num at him

/-- The complex valued partial metric $p(x, y) = (1 + i)\max\{x, y\}$ on $X = (0, 1]$. -/
noncomputable def onePlusIMaxDist (x y : Set.Ioc (0 : ℝ) 1) : ℂ :=
  (1 + Complex.I) * ((max (x : ℝ) (y : ℝ) : ℝ) : ℂ)

/-- Definitional unfolding of `ComplexMetric.onePlusIMaxDist`. -/
lemma onePlusIMaxDist_def (x y : Set.Ioc (0 : ℝ) 1) :
    onePlusIMaxDist x y = (1 + Complex.I) * ((max (x : ℝ) (y : ℝ) : ℝ) : ℂ) := rfl

/-- Pointwise evaluation for `ComplexMetric.onePlusIMaxDist`. -/
@[simp, grind =]
lemma onePlusIMaxDist_apply (x y : Set.Ioc (0 : ℝ) 1) :
    onePlusIMaxDist x y = (1 + Complex.I) * ((max (x : ℝ) (y : ℝ) : ℝ) : ℂ) := rfl

/-- `ComplexMetric.onePlusIMaxDist` is a complex valued partial metric (and hence a CVML) on
$(0, 1]$. -/
theorem isComplexPartialMetric_onePlusIMaxDist : IsComplexPartialMetric onePlusIMaxDist := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [le_iff]
    have hnn : 0 ≤ max (x : ℝ) (y : ℝ) := _root_.le_trans x.property.1.le (le_max_left _ _)
    simpa [onePlusIMaxDist_apply] using hnn
  · constructor
    · intro h
      subst h
      simp
    · rintro ⟨hxx, _⟩
      have hre := congrArg Complex.re hxx
      simp only [onePlusIMaxDist_apply, max_self, Complex.mul_re, Complex.add_re,
        Complex.one_re, Complex.I_re, add_zero, Complex.ofReal_re, one_mul,
        Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.ofReal_im,
        mul_zero, sub_zero] at hre
      exact Subtype.ext hre
  · rw [sup_le_iff]
    simp only [onePlusIMaxDist_apply, max_self, le_iff, Complex.mul_re, Complex.add_re,
      Complex.one_re, Complex.I_re, add_zero, Complex.ofReal_re, one_mul, Complex.add_im,
      Complex.one_im, Complex.I_im, zero_add, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.mul_im, add_zero]
    exact ⟨⟨le_max_left _ _, le_max_left _ _⟩, ⟨le_max_right _ _, le_max_right _ _⟩⟩
  · simp [onePlusIMaxDist_apply, max_comm]
  · rw [le_iff]
    simp only [onePlusIMaxDist_apply, max_self, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.one_re, Complex.I_re,
      add_zero, Complex.ofReal_re, one_mul, Complex.add_im, Complex.one_im, Complex.I_im,
      zero_add, Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, add_zero]
    rcases le_total (x : ℝ) (z : ℝ) with hxz | hzx
    · have h1 : (z : ℝ) ≤ max (y : ℝ) (z : ℝ) := le_max_right _ _
      have h2 : (y : ℝ) ≤ max (x : ℝ) (y : ℝ) := le_max_right _ _
      rw [max_eq_right hxz]
      exact ⟨by linarith, by linarith⟩
    · have h1 : (x : ℝ) ≤ max (x : ℝ) (y : ℝ) := le_max_left _ _
      have h2 : (y : ℝ) ≤ max (y : ℝ) (z : ℝ) := le_max_left _ _
      rw [max_eq_left hzx]
      exact ⟨by linarith, by linarith⟩

/-- Every sequence (in particular every Cauchy sequence) on `(Set.Ioc (0 : ℝ) 1, onePlusIMaxDist)`
converges to `1`, so the space is weakly complete. -/
theorem isWeaklyComplete_onePlusIMaxDist : IsWeaklyComplete onePlusIMaxDist := by
  intro seq _
  let one : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  refine ⟨one, ?_⟩
  rw [isComplexPartialMetric_onePlusIMaxDist.isComplexMetricLike.convergesTo_iff_tendsto_norm]
  have hconst : ∀ n : ℕ, ‖onePlusIMaxDist (seq n) one - onePlusIMaxDist one one‖ = 0 := by
    intro n
    simp only [onePlusIMaxDist_apply, one]
    rw [max_eq_right (seq n).property.2, max_self, sub_self, norm_zero]
  simp_rw [hconst]
  exact tendsto_const_nhds

/-- On `(Set.Ioc (0 : ℝ) 1, onePlusIMaxDist)`, the Cauchy sequence `1 / (n + 1)` has
double limit `0` while every self-distance is nonzero, so the space is NOT complete. -/
theorem not_isComplete_onePlusIMaxDist : ¬ IsComplexMetricLikeComplete onePlusIMaxDist := by
  intro hcomp
  let seq : ℕ → Set.Ioc (0 : ℝ) 1 := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity, by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact div_le_one_of_le₀ hn (by positivity)⟩
  have hlim : Tendsto (fun p : ℕ × ℕ ↦ onePlusIMaxDist (seq p.1) (seq p.2))
      (atTop ×ˢ atTop) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases exists_nat_gt (2 / ε) with ⟨N, hN⟩
    refine Filter.mem_prod_iff.mpr ⟨Set.Ici N, Filter.Ici_mem_atTop N,
      Set.Ici N, Filter.Ici_mem_atTop N, fun p hp ↦ ?_⟩
    have hp1 : (N : ℝ) + 1 ≤ (p.1 : ℝ) + 1 := by
      have : (N : ℝ) ≤ p.1 := by exact_mod_cast hp.1
      linarith
    have hp2 : (N : ℝ) + 1 ≤ (p.2 : ℝ) + 1 := by
      have : (N : ℝ) ≤ p.2 := by exact_mod_cast hp.2
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 1 / ((p.1 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le hN_pos hp1
    have h2 : 1 / ((p.2 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le hN_pos hp2
    have hmax : max (seq p.1 : ℝ) (seq p.2 : ℝ) ≤ 1 / ((N : ℝ) + 1) := max_le h1 h2
    have hmax_nn : 0 ≤ max (seq p.1 : ℝ) (seq p.2 : ℝ) :=
      _root_.le_trans (seq p.1).property.1.le (le_max_left _ _)
    have hnorm : ‖onePlusIMaxDist (seq p.1) (seq p.2)‖ ≤ Real.sqrt 2 * (1 / ((N : ℝ) + 1)) := by
      rw [onePlusIMaxDist_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hmax_nn]
      have h1I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        norm_num
      rw [h1I]
      exact mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg 2)
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hbound : 2 * (1 / ((N : ℝ) + 1)) < ε := by
      have hN' : 2 / ε < (N : ℝ) + 1 := by linarith
      have hmul := (div_lt_iff₀ hε).mp hN'
      rw [mul_one_div, div_lt_iff₀ hN_pos]
      linarith
    have hfin : ‖onePlusIMaxDist (seq p.1) (seq p.2)‖ < ε := by
      have hle : Real.sqrt 2 * (1 / ((N : ℝ) + 1)) ≤ 2 * (1 / ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hsqrt2.le (by positivity)
      linarith
    simpa [dist_zero_right] using hfin
  rcases hcomp seq ⟨0, hlim⟩ with ⟨l, _, hdl⟩
  have hself : onePlusIMaxDist l l = 0 := (tendsto_nhds_unique hlim hdl).symm
  have hre := congrArg Complex.re hself
  simp only [onePlusIMaxDist_apply, max_self, Complex.mul_re, Complex.add_re, Complex.one_re,
    Complex.I_re, add_zero, Complex.ofReal_re, one_mul, Complex.add_im, Complex.one_im,
    Complex.I_im, zero_add, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
  linarith [l.property.1]

end Witnesses

/-! ### Canonical Bridge to $C^*$-Algebra-Valued Metric Spaces -/

section CStarMetricBridge

open scoped ComplexOrder

variable {X : Type*}

private lemma norm_prod_ofReal_le (z : ℂ) :
    ‖(((z.re : ℂ), (z.im : ℂ)) : ℂ × ℂ)‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

private lemma norm_le_two_mul_norm_prod_ofReal (z : ℂ) :
    ‖z‖ ≤ 2 * ‖(((z.re : ℂ), (z.im : ℂ)) : ℂ × ℂ)‖ := by
  rw [Prod.norm_def]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have hre : |z.re| ≤ max |z.re| |z.im| := le_max_left _ _
  have him : |z.im| ≤ max |z.re| |z.im| := le_max_right _ _
  linarith

/-- Every complex valued metric space $(X, d)$ embeds canonically into a
$C^*$-algebra-valued metric space over the commutative $C^*$-algebra $\mathbb{C} \times \mathbb{C}$
via $(x, y) \mapsto (\mathrm{Re}(d(x, y)), \mathrm{Im}(d(x, y)))$. -/
noncomputable def IsComplexMetric.toCStarMetricSpace {d : X → X → ℂ} (hd : IsComplexMetric d) :
    CStarAlgebra.CStarMetricSpace X (ℂ × ℂ) where
  dist x y := (((d x y).re : ℂ), ((d x y).im : ℂ))
  dist_nonneg x y := by
    have h := le_iff.mp (hd.1 x y)
    simp only [Prod.le_def, Prod.fst_zero, Prod.snd_zero, Complex.le_def, Complex.zero_re,
      Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, and_true]
    exact h
  dist_eq_zero {x y} := by
    rw [Prod.mk_eq_zero, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero, ← hd.2.1 x y,
      Complex.ext_iff]
    simp
  dist_symm x y := by
    rw [hd.2.2.1 x y]
  dist_triangle x y z := by
    have h := le_iff.mp (hd.2.2.2 x z y)
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Complex.le_def, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, and_true] at h ⊢
    exact h

/-- Pointwise formula for the $C^*$-algebra-valued distance induced by a complex valued metric. -/
@[simp]
lemma IsComplexMetric.toCStarMetricSpace_dist {d : X → X → ℂ} (hd : IsComplexMetric d) (x y : X) :
    hd.toCStarMetricSpace.dist x y = (((d x y).re : ℂ), ((d x y).im : ℂ)) :=
  rfl

/-- Sequential convergence in `hd.toCStarMetricSpace` coincides with `ComplexMetric.ConvergesTo`
for every complex valued metric. -/
theorem IsComplexMetric.tendsto_toCStarMetricSpace_iff {d : X → X → ℂ} (hd : IsComplexMetric d)
    {x : ℕ → X} {l : X} :
    hd.toCStarMetricSpace.Tendsto x l ↔ ConvergesTo d x l := by
  have hll : d l l = 0 := (hd.2.1 l l).mpr rfl
  rw [CStarAlgebra.CStarMetricSpace.tendsto_iff_norm_tendsto,
    hd.isComplexMetricLike.convergesTo_iff_tendsto_norm]
  simp only [toCStarMetricSpace_dist, hll, sub_zero, Metric.tendsto_atTop, Real.dist_eq,
    abs_of_nonneg (norm_nonneg _)]
  constructor
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle := norm_le_two_mul_norm_prod_ofReal (d (x n) l)
    have hlt := hN n hn
    linarith
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ (norm_prod_ofReal_le (d (x n) l)).trans_lt (hN n hn)⟩

/-- Cauchy sequences in `hd.toCStarMetricSpace` coincide with `ComplexMetric.IsCauchySeq` for every
complex valued metric. -/
theorem IsComplexMetric.cauchySeq_toCStarMetricSpace_iff {d : X → X → ℂ} (hd : IsComplexMetric d)
    {x : ℕ → X} :
    hd.toCStarMetricSpace.CauchySeq x ↔ IsCauchySeq d x := by
  constructor
  · intro h
    refine ⟨0, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine Filter.mem_prod_iff.mpr ⟨Set.Ici N, Filter.Ici_mem_atTop N,
      Set.Ici N, Filter.Ici_mem_atTop N, fun p hp ↦ ?_⟩
    have hlt := hN p.1 hp.1 p.2 hp.2
    rw [toCStarMetricSpace_dist] at hlt
    have hle := norm_le_two_mul_norm_prod_ofReal (d (x p.1) (x p.2))
    have hfin : ‖d (x p.1) (x p.2)‖ < ε := by linarith
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hfin
  · rintro ⟨z₀, hz₀⟩ ε hε
    have hdiag : Tendsto (fun n : ℕ ↦ d (x n) (x n)) atTop (nhds z₀) :=
      hz₀.comp (tendsto_id.prodMk tendsto_id)
    have hzero : Tendsto (fun n : ℕ ↦ d (x n) (x n)) atTop (nhds 0) := by
      have hconst : (fun n : ℕ ↦ d (x n) (x n)) = fun _ ↦ (0 : ℂ) := by
        funext n
        exact (hd.2.1 (x n) (x n)).mpr rfl
      rw [hconst]
      exact tendsto_const_nhds
    have hz0 : z₀ = 0 := tendsto_nhds_unique hdiag hzero
    rw [hz0, Metric.tendsto_nhds] at hz₀
    rcases Filter.mem_prod_iff.mp (hz₀ ε hε) with ⟨S₁, hS₁, S₂, hS₂, hS⟩
    rcases Filter.mem_atTop_sets.mp hS₁ with ⟨N₁, hN₁⟩
    rcases Filter.mem_atTop_sets.mp hS₂ with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hmem : (m, n) ∈ S₁ ×ˢ S₂ :=
      ⟨hN₁ m ((le_max_left N₁ N₂).trans hm), hN₂ n ((le_max_right N₁ N₂).trans hn)⟩
    have hdist : ‖d (x m) (x n)‖ < ε := by
      simpa [dist_zero_right] using hS hmem
    rw [toCStarMetricSpace_dist]
    exact (norm_prod_ofReal_le (d (x m) (x n))).trans_lt hdist

/-- For every complex valued metric space $(X, d)$, completeness in the canonical
$C^*$-algebra-valued metric space `hd.toCStarMetricSpace`
(`CStarAlgebra.CStarMetricSpace.IsComplete`) is equivalent to
`ComplexMetric.IsComplexMetricLikeComplete d` (and `ComplexMetric.IsComplete d`). -/
theorem IsComplexMetric.isComplete_toCStarMetricSpace_iff {d : X → X → ℂ} (hd : IsComplexMetric d) :
    hd.toCStarMetricSpace.IsComplete ↔ IsComplexMetricLikeComplete d := by
  have hself : ∀ x : X, d x x = 0 := fun x ↦ (hd.2.1 x x).mpr rfl
  rw [← hd.isComplexMetricLike.isWeaklyComplete_iff_isComplete_of_self_eq_zero hself]
  constructor
  · intro hc x hx
    rcases hc x (hd.cauchySeq_toCStarMetricSpace_iff.mpr hx) with ⟨l, hl⟩
    exact ⟨l, hd.tendsto_toCStarMetricSpace_iff.mp hl⟩
  · intro hw x hx
    rcases hw x (hd.cauchySeq_toCStarMetricSpace_iff.mp hx) with ⟨l, hl⟩
    exact ⟨l, hd.tendsto_toCStarMetricSpace_iff.mpr hl⟩

end CStarMetricBridge

end ComplexMetric
