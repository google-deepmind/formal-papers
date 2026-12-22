module

public import PaperLib.Topology.BMetricSpace.Hyperspace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Subspace Completeness, Power $b$-Metrics, and Classical Contractions

Building on `PaperLib.Topology.BMetricSpace.Hyperspace`, this module develops subspace and
finite completeness, power $b$-metrics on metric spaces, and the classical Banach, Kannan, and
Chatterjea fixed-point theorems on $b$-metric spaces:

1. **Subspace and finite completeness**: restriction `BMetric.IsBMetric.subtype`, closed-subset
   completeness `BMetric.IsComplete.subtype`, and automatic completeness of finite $b$-metric
   spaces (`BMetric.IsBMetric.isComplete_of_finite`).
2. **Power $b$-metrics**: `BMetric.rpowDist` ($d_r(x, y) = d(x, y)^r$), its agreement at $r = 2$
   with `BMetric.sqDist` on $\mathbb{R}$, its $b$-metric structure with constant $2^{r - 1}$ for
   $r \ge 1$ (`BMetric.isBMetric_rpowDist`), and completeness whenever the base metric space is
   complete and $r > 0$ (`BMetric.isComplete_rpowDist`).
3. **Banach, Kannan, and Chatterjea contractions**: `BMetric.IsContraction`,
   `BMetric.IsKannanContraction`, and `BMetric.IsChatterjeaContraction`, step contraction bounds,
   Picard orbit Cauchyness via `BMetric.IsBMetric.isCauchySeq_of_ratio_lt_one`, unique fixed-point
   existence (including the non-negativity-free Kannan variant
   `BMetric.IsKannanContraction.existsUnique_fixedPt_of_lt`), orbit convergence, and non-vacuity
   and separating witnesses on $(\mathbb{R}, \mathrm{sqDist})$ and
   $(\mathbb{R}, \mathrm{rpowDist}\ 3)$.

## Main declarations

- `BMetric.IsBMetric.subtype`, `BMetric.IsComplete.subtype`,
  `BMetric.IsBMetric.isComplete_of_finite`.
- `BMetric.rpowDist`, `BMetric.isBMetric_rpowDist`, `BMetric.isComplete_rpowDist`,
  `BMetric.rpowDist_two_eq_sqDist`.
- `BMetric.IsContraction`, `BMetric.IsContraction.existsUnique_fixedPt`,
  `BMetric.IsContraction.fixedPoint`, `BMetric.IsContraction.tendsto_iterate`.
- `BMetric.IsKannanContraction`, `BMetric.IsKannanContraction.existsUnique_fixedPt`,
  `BMetric.IsKannanContraction.existsUnique_fixedPt_of_lt`,
  `BMetric.IsKannanContraction.fixedPoint`, `BMetric.IsKannanContraction.tendsto_iterate`.
- `BMetric.IsChatterjeaContraction`, `BMetric.IsChatterjeaContraction.existsUnique_fixedPt`,
  `BMetric.IsChatterjeaContraction.fixedPoint`, `BMetric.IsChatterjeaContraction.tendsto_iterate`.
- `BMetric.discontStepMap`, `BMetric.exists_discont_kannan_chatterjea_not_isContraction_sqDist`.

## References

* Hezekiah Seun Adewinbi, *Fixed Point Theorems for Paired Contractive Mappings in $b$-Metric
  Spaces*, arXiv:2609.04586 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BMetric

/-! ### Subspace Completeness and Finite Completeness -/

section SubspaceAndFinite

variable {X : Type*}

/-- Restricting a $b$-metric $d$ on $X$ to any subset $S \subseteq X$ yields a $b$-metric on $S$
with the same constant $s$. -/
theorem IsBMetric.subtype {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (S : Set X) :
    IsBMetric s (fun x y : S ↦ d (x : X) (y : X)) := by
  refine isBMetric_iff.mpr ⟨hd.one_le, fun x y ↦ hd.nonneg x y, fun x y ↦ ?_,
    fun x y ↦ hd.symm x y, fun x y z ↦ hd.triangle x y z⟩
  rw [hd.eq_zero_iff, Subtype.coe_inj]

/-- Any $d$-closed subset $S \subseteq X$ of a complete $b$-metric space $(X, d)$ is complete
with respect to the restricted $b$-metric. -/
theorem IsComplete.subtype {s : ℝ} {d : X → X → ℝ} (hc : IsComplete d) (hd : IsBMetric s d)
    {S : Set X} (hS : IsClosedSet d S) :
    IsComplete (fun x y : S ↦ d (x : X) (y : X)) := by
  rw [isComplete_iff]
  intro x hx
  have hy_cauchy : IsCauchySeq d (fun n ↦ (x n : X)) := by
    rw [isCauchySeq_iff] at hx ⊢
    exact hx
  obtain ⟨l, hl⟩ := (isComplete_iff.mp hc) _ hy_cauchy
  have hlS : l ∈ S := (hd.isClosedSet_iff_seq.mp hS) (fun n ↦ (x n : X)) l
    (fun n ↦ (x n).property) hl
  refine ⟨⟨l, hlS⟩, ?_⟩
  rw [convergesTo_iff] at hl ⊢
  exact hl

/-- Every finite $b$-metric space $(X, d)$ is automatically complete. -/
theorem IsBMetric.isComplete_of_finite [Finite X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) : IsComplete d := by
  rw [isComplete_iff]
  intro x hx
  obtain ⟨l, hl⟩ := Finite.exists_infinite_fiber x
  refine ⟨l, hd.convergesTo_iff_eps.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := isCauchySeq_iff.mp hx ε hε
  obtain ⟨m, hm_mem, hm_gt⟩ := (Set.infinite_coe_iff.mp hl).exists_gt N
  refine ⟨N, fun n hn ↦ ?_⟩
  have hxm : x m = l := hm_mem
  rw [← hxm]
  exact hN n hn m hm_gt.le

end SubspaceAndFinite

/-! ### Power $b$-Metrics on Metric Spaces -/

section PowerBMetric

variable {X : Type*}

/-- The power distance $d_r(x, y) = \mathrm{dist}(x, y)^r$ on a metric space
$(X, \mathrm{dist})$. -/
noncomputable def rpowDist [MetricSpace X] (r : ℝ) (x y : X) : ℝ :=
  dist x y ^ r

/-- Definitional unfolding of `BMetric.rpowDist`. -/
lemma rpowDist_def [MetricSpace X] (r : ℝ) (x y : X) :
    rpowDist r x y = dist x y ^ r := rfl

/-- Pointwise formula for `BMetric.rpowDist`. -/
@[simp, grind =]
lemma rpowDist_apply [MetricSpace X] (r : ℝ) (x y : X) :
    rpowDist r x y = dist x y ^ r := rfl

/-- Self-distance vanishes for `BMetric.rpowDist` whenever $r > 0$. -/
@[simp 1100]
lemma rpowDist_self [MetricSpace X] {r : ℝ} (hr : 0 < r) (x : X) :
    rpowDist r x x = 0 := by
  simp [rpowDist_apply, hr.ne']

/-- On $\mathbb{R}$, the power distance `BMetric.rpowDist 2` coincides with `BMetric.sqDist`. -/
theorem rpowDist_two_eq_sqDist (x y : ℝ) : rpowDist 2 x y = sqDist x y := by
  simp only [rpowDist_apply, Real.dist_eq, sqDist_apply]
  norm_cast
  exact sq_abs (x - y)

/-- On any metric space $(X, \mathrm{dist})$, for every exponent $r \ge 1$, the power distance
$d_r(x, y) = \mathrm{dist}(x, y)^r$ is a $b$-metric with constant $s = 2^{r - 1}$. -/
theorem isBMetric_rpowDist [MetricSpace X] {r : ℝ} (hr : 1 ≤ r) :
    IsBMetric (2 ^ (r - 1)) (rpowDist r : X → X → ℝ) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  refine isBMetric_iff.mpr ⟨?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hr)
  · rw [rpowDist_apply]
    exact Real.rpow_nonneg dist_nonneg r
  · rw [rpowDist_apply, Real.rpow_eq_zero dist_nonneg hr_pos.ne', dist_eq_zero]
  · rw [rpowDist_apply, rpowDist_apply, dist_comm]
  · have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    have hpow_le : dist x y ^ r ≤ (dist x z + dist z y) ^ r :=
      Real.rpow_le_rpow dist_nonneg htri hr_pos.le
    have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow (nnDist x z) (nnDist z y) hr
    have hreal : (dist x z + dist z y) ^ r ≤
        2 ^ (r - 1) * (dist x z ^ r + dist z y ^ r) := by
      exact_mod_cast hnn
    simpa only [rpowDist_apply] using hpow_le.trans hreal

/-- On any complete metric space $(X, \mathrm{dist})$, for every $r > 0$, $(X, d_r)$ is complete. -/
theorem isComplete_rpowDist [MetricSpace X] [CompleteSpace X] {r : ℝ} (hr : 0 < r) :
    IsComplete (rpowDist r : X → X → ℝ) := by
  rw [isComplete_iff]
  intro x hx
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (isCauchySeq_iff.mp hx) (ε ^ r) (Real.rpow_pos_of_pos hε r)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hpow : dist (x m) (x n) ^ r < ε ^ r := by
      simpa only [rpowDist_apply] using hN m hm n hn
    exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le hr).mp hpow
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨l, ?_⟩
  rw [convergesTo_iff]
  have hdist0 : Tendsto (fun n ↦ dist (x n) l) atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hl
  have hpow0 : Tendsto (fun n ↦ dist (x n) l ^ r) atTop (nhds 0) :=
    hdist0.rpow_const_nhds_zero hr
  simpa only [rpowDist_apply] using hpow0

end PowerBMetric

/-! ### Classical Contractions on $b$-Metric Spaces -/

section BanachContraction

variable {X : Type*}

/-- A self-mapping $T : X \to X$ is a *Banach contraction* with constant $\alpha$ with respect to
$d$ if $0 \le \alpha < 1$ and $d(T(x), T(y)) \le \alpha\, d(x, y)$ for all $x, y \in X$. -/
def IsContraction (d : X → X → ℝ) (α : ℝ) (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∀ x y, d (T x) (T y) ≤ α * d x y

/-- Definitional unfolding of `BMetric.IsContraction`. -/
lemma isContraction_def (d : X → X → ℝ) (α : ℝ) (T : X → X) :
    IsContraction d α T = (0 ≤ α ∧ α < 1 ∧ ∀ x y, d (T x) (T y) ≤ α * d x y) := rfl

/-- Unfolding characterization of `BMetric.IsContraction`. -/
@[grind =]
lemma isContraction_iff {d : X → X → ℝ} {α : ℝ} {T : X → X} :
    IsContraction d α T ↔ 0 ≤ α ∧ α < 1 ∧ ∀ x y, d (T x) (T y) ≤ α * d x y := Iff.rfl

namespace IsContraction

/-- Any two fixed points of a Banach contraction in a $b$-metric space coincide. -/
theorem eq_of_isFixedPt {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) (hd : IsBMetric s d) {p q : X}
    (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) : p = q := by
  have hle : d p q ≤ α * d p q := by simpa [hp.eq, hq.eq] using hT.2.2 p q
  have hnonneg : 0 ≤ d p q := hd.nonneg p q
  have hzero : d p q = 0 := by nlinarith [hT.2.1]
  exact hd.eq_zero_iff.mp hzero

/-- Every Picard orbit of a Banach contraction in a $b$-metric space is Cauchy. -/
theorem isCauchySeq_iterate {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) (hd : IsBMetric s d) (x₀ : X) :
    IsCauchySeq d (fun n ↦ T^[n] x₀) := by
  refine hd.isCauchySeq_of_ratio_lt_one hT.1 hT.2.1 fun n ↦ ?_
  simpa only [Function.iterate_succ_apply'] using hT.2.2 (T^[n + 1] x₀) (T^[n] x₀)

/-- Any limit of a Picard orbit of a Banach contraction in a $b$-metric space is a fixed point of
$T$. -/
theorem isFixedPt_of_convergesTo_iterate {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) (hd : IsBMetric s d) {x₀ p : X}
    (hp : ConvergesTo d (fun n ↦ T^[n] x₀) p) : Function.IsFixedPt T p := by
  have ht0 : Tendsto (fun n ↦ d (T^[n] x₀) p) atTop (nhds 0) := convergesTo_iff.mp hp
  have ht1 : Tendsto (fun n ↦ d (T^[n + 1] x₀) p) atTop (nhds 0) :=
    convergesTo_iff.mp (hp.shift 1)
  have hbound : ∀ n : ℕ, d p (T p) ≤ s * (d (T^[n + 1] x₀) p + α * d (T^[n] x₀) p) := by
    intro n
    have htri : d p (T p) ≤ s * (d p (T^[n + 1] x₀) + d (T^[n + 1] x₀) (T p)) :=
      hd.triangle p (T p) (T^[n + 1] x₀)
    have hcon : d (T^[n + 1] x₀) (T p) ≤ α * d (T^[n] x₀) p := by
      simpa only [Function.iterate_succ_apply'] using hT.2.2 (T^[n] x₀) p
    rw [hd.symm p (T^[n + 1] x₀)] at htri
    exact htri.trans (mul_le_mul_of_nonneg_left (add_le_add_right hcon _) hd.s_nonneg)
  have hlim : Tendsto (fun n ↦ s * (d (T^[n + 1] x₀) p + α * d (T^[n] x₀) p))
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (ht1.add (tendsto_const_nhds.mul ht0))
  have hzero : d p (T p) = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) (hd.nonneg p (T p))
  exact (hd.eq_zero_iff.mp hzero).symm

/-- Banach fixed-point theorem on $b$-metric spaces: every Banach contraction on a nonempty
complete $b$-metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) (hd : IsBMetric s d) (hc : IsComplete d) :
    ∃! p : X, Function.IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd x₀)
  have hfix : Function.IsFixedPt T p := hT.isFixedPt_of_convergesTo_iterate hd hp
  exact ⟨p, hfix, fun q hq ↦ hT.eq_of_isFixedPt hd hq hfix⟩

/-- Distinguished unique fixed point of a Banach contraction on a nonempty complete $b$-metric
space. -/
noncomputable def fixedPoint [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) (hd : IsBMetric s d) (hc : IsComplete d) : X :=
  (hT.existsUnique_fixedPt hd hc).choose

/-- Explicit definition of `BMetric.IsContraction.fixedPoint`. -/
lemma fixedPoint_def [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) (hd : IsBMetric s d) (hc : IsComplete d) :
    hT.fixedPoint hd hc = (hT.existsUnique_fixedPt hd hc).choose := rfl

/-- `BMetric.IsContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) (hd : IsBMetric s d) (hc : IsComplete d) :
    Function.IsFixedPt T (hT.fixedPoint hd hc) :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.1

/-- Uniqueness characterization of `BMetric.IsContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) (hd : IsBMetric s d) (hc : IsComplete d) {q : X}
    (hq : Function.IsFixedPt T q) : q = hT.fixedPoint hd hc :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.2 q hq

/-- Every Picard orbit of a Banach contraction on a complete $b$-metric space converges to
`BMetric.IsContraction.fixedPoint`. -/
theorem tendsto_iterate [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsContraction d α T) (hd : IsBMetric s d) (hc : IsComplete d) (x₀ : X) :
    ConvergesTo d (fun n ↦ T^[n] x₀) (hT.fixedPoint hd hc) := by
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd x₀)
  rwa [← hT.eq_fixedPoint_of_isFixedPt hd hc (hT.isFixedPt_of_convergesTo_iterate hd hp)]

end IsContraction

end BanachContraction

section KannanContraction

variable {X : Type*}

/-- A self-mapping $T : X \to X$ is a *Kannan contraction* with respect to constant $s$ and
parameter $\alpha$ if $0 \le \alpha < \min(1/2, 1/s)$ and
$d(T(x), T(y)) \le \alpha\,(d(x, T(x)) + d(y, T(y)))$ for all $x, y \in X$. -/
def IsKannanContraction (s : ℝ) (d : X → X → ℝ) (α : ℝ) (T : X → X) : Prop :=
  0 ≤ α ∧ α < min (1 / 2) (1 / s) ∧ ∀ x y, d (T x) (T y) ≤ α * (d x (T x) + d y (T y))

/-- Definitional unfolding of `BMetric.IsKannanContraction`. -/
lemma isKannanContraction_def (s : ℝ) (d : X → X → ℝ) (α : ℝ) (T : X → X) :
    IsKannanContraction s d α T =
      (0 ≤ α ∧ α < min (1 / 2) (1 / s) ∧
        ∀ x y, d (T x) (T y) ≤ α * (d x (T x) + d y (T y))) := rfl

/-- Unfolding characterization of `BMetric.IsKannanContraction`. -/
@[grind =]
lemma isKannanContraction_iff {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X} :
    IsKannanContraction s d α T ↔
      0 ≤ α ∧ α < min (1 / 2) (1 / s) ∧
        ∀ x y, d (T x) (T y) ≤ α * (d x (T x) + d y (T y)) := Iff.rfl

namespace IsKannanContraction

/-- Any two fixed points of a Kannan contraction in a $b$-metric space coincide. -/
theorem eq_of_isFixedPt {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (hd : IsBMetric s d) {p q : X}
    (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) : p = q := by
  have hle : d p q ≤ α * (d p p + d q q) := by simpa [hp.eq, hq.eq] using hT.2.2 p q
  rw [hd.self p, hd.self q, add_zero, mul_zero] at hle
  exact hd.eq_zero_iff.mp (le_antisymm hle (hd.nonneg p q))

/-- Step-contraction inequality $d(T(x), T^2(x)) \le \frac{\alpha}{1 - \alpha} d(x, T(x))$ for a
Kannan contraction. -/
theorem step_le {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (x : X) :
    d (T x) (T (T x)) ≤ (α / (1 - α)) * d x (T x) := by
  have hα_half : α < 1 / 2 := hT.2.1.trans_le (min_le_left _ _)
  have h1α : 0 < 1 - α := by linarith
  have hle : d (T x) (T (T x)) * (1 - α) ≤ α * d x (T x) := by
    linarith [hT.2.2 x (T x)]
  rw [div_mul_eq_mul_div, le_div_iff₀ h1α]
  exact hle

/-- Every Picard orbit of a Kannan contraction in a $b$-metric space is Cauchy. -/
theorem isCauchySeq_iterate {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (hd : IsBMetric s d) (x₀ : X) :
    IsCauchySeq d (fun n ↦ T^[n] x₀) := by
  have hα_half : α < 1 / 2 := hT.2.1.trans_le (min_le_left _ _)
  have h1α : 0 < 1 - α := by linarith
  have hγ0 : 0 ≤ α / (1 - α) := div_nonneg hT.1 h1α.le
  have hγ1 : α / (1 - α) < 1 := (div_lt_one h1α).mpr (by linarith)
  refine hd.isCauchySeq_of_ratio_lt_one hγ0 hγ1 fun n ↦ ?_
  rw [hd.symm (T^[n + 2] x₀) (T^[n + 1] x₀), hd.symm (T^[n + 1] x₀) (T^[n] x₀)]
  simpa only [Function.iterate_succ_apply'] using hT.step_le (T^[n] x₀)

/-- Any limit of a Picard orbit of a Kannan contraction in a $b$-metric space is a fixed point of
$T$. -/
theorem isFixedPt_of_convergesTo_iterate {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (hd : IsBMetric s d) {x₀ p : X}
    (hp : ConvergesTo d (fun n ↦ T^[n] x₀) p) : Function.IsFixedPt T p := by
  have ht_succ : Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) :=
    hd.tendsto_succ_of_isCauchySeq (hT.isCauchySeq_iterate hd x₀)
  have ht1 : Tendsto (fun n ↦ d (T^[n + 1] x₀) p) atTop (nhds 0) :=
    convergesTo_iff.mp (hp.shift 1)
  have hbound : ∀ n : ℕ,
      (1 - s * α) * d p (T p) ≤
        s * d (T^[n + 1] x₀) p + s * α * d (T^[n] x₀) (T^[n + 1] x₀) := by
    intro n
    have htri : d p (T p) ≤ s * (d p (T^[n + 1] x₀) + d (T^[n + 1] x₀) (T p)) :=
      hd.triangle p (T p) (T^[n + 1] x₀)
    have hkan : d (T^[n + 1] x₀) (T p) ≤
        α * (d (T^[n] x₀) (T^[n + 1] x₀) + d p (T p)) := by
      simpa only [Function.iterate_succ_apply'] using hT.2.2 (T^[n] x₀) p
    rw [hd.symm p (T^[n + 1] x₀)] at htri
    have hmul : d p (T p) ≤
        s * (d (T^[n + 1] x₀) p + α * (d (T^[n] x₀) (T^[n + 1] x₀) + d p (T p))) :=
      htri.trans (mul_le_mul_of_nonneg_left (add_le_add_right hkan _) hd.s_nonneg)
    linarith
  have hlim : Tendsto (fun n ↦ s * d (T^[n + 1] x₀) p + s * α * d (T^[n] x₀) (T^[n + 1] x₀))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul ht_succ)
  have hle0 : (1 - s * α) * d p (T p) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbound)
  have hα_s : α < 1 / s := hT.2.1.trans_le (min_le_right _ _)
  have hsα : s * α < 1 := by
    have hmul := (lt_div_iff₀ hd.pos).mp hα_s
    linarith
  have hzero : d p (T p) = 0 := by nlinarith [hd.nonneg p (T p)]
  exact (hd.eq_zero_iff.mp hzero).symm

/-- Kannan fixed-point theorem on $b$-metric spaces: every Kannan contraction on a nonempty
complete $b$-metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) :
    ∃! p : X, Function.IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd x₀)
  have hfix : Function.IsFixedPt T p := hT.isFixedPt_of_convergesTo_iterate hd hp
  exact ⟨p, hfix, fun q hq ↦ hT.eq_of_isFixedPt hd hq hfix⟩

/-- Non-negativity-free Kannan fixed-point theorem on $b$-metric spaces: if
$\alpha < \min(1/2, 1/s)$ and $d(T(x), T(y)) \le \alpha\,(d(x, T(x)) + d(y, T(y)))$ for all
$x, y \in X$ (without assuming $0 \le \alpha$), then $T$ admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_lt [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hd : IsBMetric s d) (hc : IsComplete d) (hα : α < min (1 / 2) (1 / s))
    (hT : ∀ x y, d (T x) (T y) ≤ α * (d x (T x) + d y (T y))) :
    ∃! p : X, Function.IsFixedPt T p := by
  by_cases hα0 : 0 ≤ α
  · exact IsKannanContraction.existsUnique_fixedPt ⟨hα0, hα, hT⟩ hd hc
  · have hα_neg : α < 0 := lt_of_not_ge hα0
    obtain ⟨p⟩ := ‹Nonempty X›
    have hpp : d (T p) (T p) ≤ α * (d p (T p) + d p (T p)) := hT p p
    rw [hd.self (T p)] at hpp
    have hdp : d p (T p) = 0 := by nlinarith [hd.nonneg p (T p)]
    have hp_fix : Function.IsFixedPt T p := (hd.eq_zero_iff.mp hdp).symm
    refine ⟨p, hp_fix, fun q hq ↦ ?_⟩
    have hpq : d p q ≤ α * (d p p + d q q) := by simpa [hp_fix.eq, hq.eq] using hT p q
    rw [hd.self p, hd.self q, add_zero, mul_zero] at hpq
    exact (hd.eq_zero_iff.mp (le_antisymm hpq (hd.nonneg p q))).symm

/-- Distinguished unique fixed point of a Kannan contraction on a nonempty complete $b$-metric
space. -/
noncomputable def fixedPoint [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) : X :=
  (hT.existsUnique_fixedPt hd hc).choose

/-- Explicit definition of `BMetric.IsKannanContraction.fixedPoint`. -/
lemma fixedPoint_def [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) :
    hT.fixedPoint hd hc = (hT.existsUnique_fixedPt hd hc).choose := rfl

/-- `BMetric.IsKannanContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) :
    Function.IsFixedPt T (hT.fixedPoint hd hc) :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.1

/-- Uniqueness characterization of `BMetric.IsKannanContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) {q : X}
    (hq : Function.IsFixedPt T q) : q = hT.fixedPoint hd hc :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.2 q hq

/-- Every Picard orbit of a Kannan contraction on a complete $b$-metric space converges to
`BMetric.IsKannanContraction.fixedPoint`. -/
theorem tendsto_iterate [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsKannanContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) (x₀ : X) :
    ConvergesTo d (fun n ↦ T^[n] x₀) (hT.fixedPoint hd hc) := by
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd x₀)
  rwa [← hT.eq_fixedPoint_of_isFixedPt hd hc (hT.isFixedPt_of_convergesTo_iterate hd hp)]

end IsKannanContraction

end KannanContraction

section ChatterjeaContraction

variable {X : Type*}

/-- A self-mapping $T : X \to X$ is a *Chatterjea contraction* with respect to constant $s$ and
parameter $\alpha$ if $0 \le \alpha < \frac{1}{2s}$ and
$d(T(x), T(y)) \le \alpha\,(d(x, T(y)) + d(y, T(x)))$ for all $x, y \in X$. -/
def IsChatterjeaContraction (s : ℝ) (d : X → X → ℝ) (α : ℝ) (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 / (2 * s) ∧ ∀ x y, d (T x) (T y) ≤ α * (d x (T y) + d y (T x))

/-- Definitional unfolding of `BMetric.IsChatterjeaContraction`. -/
lemma isChatterjeaContraction_def (s : ℝ) (d : X → X → ℝ) (α : ℝ) (T : X → X) :
    IsChatterjeaContraction s d α T =
      (0 ≤ α ∧ α < 1 / (2 * s) ∧ ∀ x y, d (T x) (T y) ≤ α * (d x (T y) + d y (T x))) := rfl

/-- Unfolding characterization of `BMetric.IsChatterjeaContraction`. -/
@[grind =]
lemma isChatterjeaContraction_iff {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X} :
    IsChatterjeaContraction s d α T ↔
      0 ≤ α ∧ α < 1 / (2 * s) ∧ ∀ x y, d (T x) (T y) ≤ α * (d x (T y) + d y (T x)) := Iff.rfl

namespace IsChatterjeaContraction

/-- Any two fixed points of a Chatterjea contraction in a $b$-metric space coincide. -/
theorem eq_of_isFixedPt {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) {p q : X}
    (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) : p = q := by
  have hle : d p q ≤ α * (d p q + d q p) := by simpa [hp.eq, hq.eq] using hT.2.2 p q
  rw [hd.symm q p] at hle
  have h2s_pos : 0 < 2 * s := by linarith [hd.pos]
  have hmul : α * (2 * s) < 1 := (lt_div_iff₀ h2s_pos).mp hT.2.1
  have h2α : 2 * α < 1 := by nlinarith [hd.one_le, hT.1]
  have hzero : d p q = 0 := by nlinarith [hd.nonneg p q]
  exact hd.eq_zero_iff.mp hzero

/-- Step-contraction inequality $d(T(x), T^2(x)) \le \frac{s\alpha}{1 - s\alpha} d(x, T(x))$ for a
Chatterjea contraction. -/
theorem step_le {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) (x : X) :
    d (T x) (T (T x)) ≤ (s * α / (1 - s * α)) * d x (T x) := by
  have h2s_pos : 0 < 2 * s := by linarith [hd.pos]
  have hmul : α * (2 * s) < 1 := (lt_div_iff₀ h2s_pos).mp hT.2.1
  have h1sα : 0 < 1 - s * α := by linarith
  have hch := hT.2.2 x (T x)
  rw [hd.self (T x), add_zero] at hch
  have htri : d x (T (T x)) ≤ s * (d x (T x) + d (T x) (T (T x))) :=
    hd.triangle x (T (T x)) (T x)
  have hmul_le : d (T x) (T (T x)) ≤ α * (s * (d x (T x) + d (T x) (T (T x)))) :=
    hch.trans (mul_le_mul_of_nonneg_left htri hT.1)
  have hcomb : d (T x) (T (T x)) * (1 - s * α) ≤ s * α * d x (T x) := by linarith
  exact ((le_div_iff₀ h1sα).mpr hcomb).trans_eq (by ring)

/-- Every Picard orbit of a Chatterjea contraction in a $b$-metric space is Cauchy. -/
theorem isCauchySeq_iterate {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) (x₀ : X) :
    IsCauchySeq d (fun n ↦ T^[n] x₀) := by
  have h2s_pos : 0 < 2 * s := by linarith [hd.pos]
  have hmul : α * (2 * s) < 1 := (lt_div_iff₀ h2s_pos).mp hT.2.1
  have h1sα : 0 < 1 - s * α := by linarith
  have hγ0 : 0 ≤ s * α / (1 - s * α) :=
    div_nonneg (mul_nonneg hd.s_nonneg hT.1) h1sα.le
  have hγ1 : s * α / (1 - s * α) < 1 := (div_lt_one h1sα).mpr (by linarith)
  refine hd.isCauchySeq_of_ratio_lt_one hγ0 hγ1 fun n ↦ ?_
  rw [hd.symm (T^[n + 2] x₀) (T^[n + 1] x₀), hd.symm (T^[n + 1] x₀) (T^[n] x₀)]
  simpa only [Function.iterate_succ_apply'] using hT.step_le hd (T^[n] x₀)

/-- Any limit of a Picard orbit of a Chatterjea contraction in a $b$-metric space is a fixed point
of $T$. -/
theorem isFixedPt_of_convergesTo_iterate {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) {x₀ p : X}
    (hp : ConvergesTo d (fun n ↦ T^[n] x₀) p) : Function.IsFixedPt T p := by
  have h2s_pos : 0 < 2 * s := by linarith [hd.pos]
  have hmul : α * (2 * s) < 1 := (lt_div_iff₀ h2s_pos).mp hT.2.1
  have h1sα : 0 < 1 - s * α := by linarith
  have ht_succ : Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) :=
    hd.tendsto_succ_of_isCauchySeq (hT.isCauchySeq_iterate hd x₀)
  have ht1 : Tendsto (fun n ↦ d (T^[n + 1] x₀) p) atTop (nhds 0) :=
    convergesTo_iff.mp (hp.shift 1)
  have hbound : ∀ n : ℕ, d (T^[n + 1] x₀) (T p) ≤
      (s * α * d (T^[n] x₀) (T^[n + 1] x₀) + α * d (T^[n + 1] x₀) p) / (1 - s * α) := by
    intro n
    have hch : d (T^[n + 1] x₀) (T p) ≤
        α * (d (T^[n] x₀) (T p) + d p (T^[n + 1] x₀)) := by
      simpa only [Function.iterate_succ_apply'] using hT.2.2 (T^[n] x₀) p
    have htri : d (T^[n] x₀) (T p) ≤
        s * (d (T^[n] x₀) (T^[n + 1] x₀) + d (T^[n + 1] x₀) (T p)) :=
      hd.triangle (T^[n] x₀) (T p) (T^[n + 1] x₀)
    have hcomb : d (T^[n + 1] x₀) (T p) ≤
        α * (s * (d (T^[n] x₀) (T^[n + 1] x₀) + d (T^[n + 1] x₀) (T p)) +
          d p (T^[n + 1] x₀)) :=
      hch.trans (mul_le_mul_of_nonneg_left (add_le_add htri le_rfl) hT.1)
    rw [hd.symm p (T^[n + 1] x₀)] at hcomb
    exact (le_div_iff₀ h1sα).mpr (by linarith)
  have hlim : Tendsto (fun n ↦
      (s * α * d (T^[n] x₀) (T^[n + 1] x₀) + α * d (T^[n + 1] x₀) p) / (1 - s * α))
      atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds.mul ht_succ).add
      (tendsto_const_nhds.mul ht1)).div_const (1 - s * α)
  have hconv_Tp : ConvergesTo d (fun n ↦ T^[n + 1] x₀) (T p) := by
    rw [convergesTo_iff]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ hd.nonneg _ _) hbound
  exact (hd.convergesTo_unique (hp.shift 1) hconv_Tp).symm

/-- Chatterjea fixed-point theorem on $b$-metric spaces: every Chatterjea contraction on a nonempty
complete $b$-metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) :
    ∃! p : X, Function.IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd x₀)
  have hfix : Function.IsFixedPt T p := hT.isFixedPt_of_convergesTo_iterate hd hp
  exact ⟨p, hfix, fun q hq ↦ hT.eq_of_isFixedPt hd hq hfix⟩

/-- Distinguished unique fixed point of a Chatterjea contraction on a nonempty complete $b$-metric
space. -/
noncomputable def fixedPoint [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) : X :=
  (hT.existsUnique_fixedPt hd hc).choose

/-- Explicit definition of `BMetric.IsChatterjeaContraction.fixedPoint`. -/
lemma fixedPoint_def [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) :
    hT.fixedPoint hd hc = (hT.existsUnique_fixedPt hd hc).choose := rfl

/-- `BMetric.IsChatterjeaContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) :
    Function.IsFixedPt T (hT.fixedPoint hd hc) :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.1

/-- Uniqueness characterization of `BMetric.IsChatterjeaContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) {q : X}
    (hq : Function.IsFixedPt T q) : q = hT.fixedPoint hd hc :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.2 q hq

/-- Every Picard orbit of a Chatterjea contraction on a complete $b$-metric space converges to
`BMetric.IsChatterjeaContraction.fixedPoint`. -/
theorem tendsto_iterate [Nonempty X] {s : ℝ} {d : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsChatterjeaContraction s d α T) (hd : IsBMetric s d) (hc : IsComplete d) (x₀ : X) :
    ConvergesTo d (fun n ↦ T^[n] x₀) (hT.fixedPoint hd hc) := by
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd x₀)
  rwa [← hT.eq_fixedPoint_of_isFixedPt hd hc (hT.isFixedPt_of_convergesTo_iterate hd hp)]

end IsChatterjeaContraction

end ChatterjeaContraction

/-! ### Non-Vacuity and Separating Witnesses -/

section Witnesses

/-- The compact unit interval $[0, 1]$ is closed in $(\mathbb{R}, d_{\mathrm{sq}})$. -/
theorem isClosedSet_Icc_sqDist : IsClosedSet sqDist (Set.Icc (0 : ℝ) 1) := by
  rw [isBMetric_two_sqDist.isClosedSet_iff_seq]
  intro x l hx hconv
  rw [convergesTo_iff] at hconv
  have hlim : Tendsto x atTop (nhds l) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hconv
    obtain ⟨N, hN⟩ := hconv (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsq : (x n - l) ^ 2 < ε ^ 2 := by
      have h0 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (isBMetric_two_sqDist.nonneg (x n) l)] at h0
      simpa only [sqDist_apply] using h0
    rw [Real.dist_eq]
    simpa [abs_of_pos hε] using sq_lt_sq.mp hsq
  exact isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hx)

/-- Positive subspace-completeness witness: $[0, 1]$ with the restricted squared Euclidean
distance is complete. -/
theorem isComplete_Icc_sqDist :
    IsComplete (fun x y : Set.Icc (0 : ℝ) 1 ↦ sqDist (x : ℝ) (y : ℝ)) :=
  isComplete_sqDist.subtype isBMetric_two_sqDist isClosedSet_Icc_sqDist

/-- Positive finite $b$-metric witness on `Fin 3` equipped with squared Euclidean distance. -/
theorem isBMetric_fin_sqDist : IsBMetric 2 (fun i j : Fin 3 ↦ sqDist (i : ℝ) (j : ℝ)) := by
  refine isBMetric_iff.mpr ⟨isBMetric_two_sqDist.one_le,
    fun i j ↦ isBMetric_two_sqDist.nonneg i j, fun i j ↦ ?_,
    fun i j ↦ isBMetric_two_sqDist.symm i j,
    fun i j k ↦ isBMetric_two_sqDist.triangle i j k⟩
  rw [isBMetric_two_sqDist.eq_zero_iff, Nat.cast_inj, Fin.val_inj]

/-- Positive finite-completeness witness: `Fin 3` equipped with squared Euclidean distance is
complete. -/
theorem isComplete_fin_sqDist : IsComplete (fun i j : Fin 3 ↦ sqDist (i : ℝ) (j : ℝ)) :=
  isBMetric_fin_sqDist.isComplete_of_finite

/-- Positive power-$b$-metric witness: `BMetric.rpowDist 3` on $\mathbb{R}$ is a $b$-metric with
constant $s = 4$. -/
theorem isBMetric_four_rpowDist_three : IsBMetric 4 (rpowDist 3 : ℝ → ℝ → ℝ) := by
  have h := isBMetric_rpowDist (X := ℝ) (r := 3) (by norm_num)
  have h4 : (2 : ℝ) ^ ((3 : ℝ) - 1) = 4 := by norm_num
  rwa [h4] at h

/-- Positive power-completeness witness: $(\mathbb{R}, \mathrm{rpowDist}\ 3)$ is complete. -/
theorem isComplete_rpowDist_three : IsComplete (rpowDist 3 : ℝ → ℝ → ℝ) :=
  isComplete_rpowDist (by norm_num)

/-- Positive Banach-contraction witness on $(\mathbb{R}, d_{\mathrm{sq}})$ ($s = 2$) in the
regime $s \alpha = 9/8 > 1$: $T(x) = \frac{3}{4} x$ is a Banach contraction with constant
$\alpha = \frac{9}{16}$. -/
theorem isContraction_sqDist_threeQuarters :
    IsContraction sqDist (9 / 16) (fun x : ℝ ↦ (3 / 4) * x) := by
  refine isContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [sqDist_apply]
  linarith [le_of_eq (by ring : ((3 / 4 : ℝ) * x - 3 / 4 * y) ^ 2 = 9 / 16 * (x - y) ^ 2)]

/-- Positive Banach-contraction witness on $(\mathbb{R}, \mathrm{rpowDist}\ 3)$ ($s = 4$):
$T(x) = x / 2$ is a Banach contraction with constant $\alpha = \frac{1}{8}$. -/
theorem isContraction_rpowDist_three_half :
    IsContraction (rpowDist 3) (1 / 8) (fun x : ℝ ↦ x / 2) := by
  refine isContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [rpowDist_apply, Real.dist_eq]
  have heq : x / 2 - y / 2 = (1 / 2) * (x - y) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Real.mul_rpow (by norm_num) (abs_nonneg _)]
  norm_num

/-- On any nontrivial $b$-metric space, the identity map is not a Banach contraction for any
parameter $\alpha \in \mathbb{R}$. -/
theorem not_isContraction_id {X : Type*} [Nontrivial X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) (α : ℝ) : ¬ IsContraction d α id := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  exact hpq (h.eq_of_isFixedPt hd (Function.isFixedPt_id p) (Function.isFixedPt_id q))

/-- On any nontrivial $b$-metric space, the identity map is not a Kannan contraction for any
parameter $\alpha \in \mathbb{R}$. -/
theorem not_isKannanContraction_id {X : Type*} [Nontrivial X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) (α : ℝ) : ¬ IsKannanContraction s d α id := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  exact hpq (h.eq_of_isFixedPt hd (Function.isFixedPt_id p) (Function.isFixedPt_id q))

/-- On any nontrivial $b$-metric space, the identity map is not a Chatterjea contraction for any
parameter $\alpha \in \mathbb{R}$. -/
theorem not_isChatterjeaContraction_id {X : Type*} [Nontrivial X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) (α : ℝ) : ¬ IsChatterjeaContraction s d α id := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  exact hpq (h.eq_of_isFixedPt hd (Function.isFixedPt_id p) (Function.isFixedPt_id q))

/-- Negative identity witness on $(\mathbb{R}, d_{\mathrm{sq}})$: `id` is not a Banach
contraction for any $\alpha \in \mathbb{R}$. -/
theorem not_isContraction_sqDist_id (α : ℝ) : ¬ IsContraction sqDist α (id : ℝ → ℝ) :=
  not_isContraction_id isBMetric_two_sqDist α

/-- Negative identity witness on $(\mathbb{R}, d_{\mathrm{sq}})$: `id` is not a Kannan
contraction with $s = 2$ for any $\alpha \in \mathbb{R}$. -/
theorem not_isKannanContraction_sqDist_id (α : ℝ) :
    ¬ IsKannanContraction 2 sqDist α (id : ℝ → ℝ) :=
  not_isKannanContraction_id isBMetric_two_sqDist α

/-- Negative identity witness on $(\mathbb{R}, d_{\mathrm{sq}})$: `id` is not a Chatterjea
contraction with $s = 2$ for any $\alpha \in \mathbb{R}$. -/
theorem not_isChatterjeaContraction_sqDist_id (α : ℝ) :
    ¬ IsChatterjeaContraction 2 sqDist α (id : ℝ → ℝ) :=
  not_isChatterjeaContraction_id isBMetric_two_sqDist α

/-- Discontinuous step map $T_0 : \mathbb{R} \to \mathbb{R}$ defined by $T_0(x) = 0$ for
$x \le 2$ and $T_0(x) = -1/2$ for $x > 2$, separating Kannan and Chatterjea contractions from
Banach contractions. -/
noncomputable def discontStepMap (x : ℝ) : ℝ := if x ≤ 2 then 0 else -1 / 2

/-- Definitional unfolding of `BMetric.discontStepMap`. -/
lemma discontStepMap_def :
    discontStepMap = fun x : ℝ ↦ if x ≤ 2 then 0 else -1 / 2 := rfl

/-- Pointwise evaluation formula for `BMetric.discontStepMap`. -/
@[simp, grind =]
lemma discontStepMap_apply (x : ℝ) :
    discontStepMap x = if x ≤ 2 then 0 else -1 / 2 := rfl

/-- `BMetric.discontStepMap` is a Kannan contraction on $(\mathbb{R}, d_{\mathrm{sq}})$ with
$s = 2$ and $\alpha = \frac{1}{16}$. -/
theorem isKannanContraction_two_sqDist_discontStepMap :
    IsKannanContraction 2 sqDist (1 / 16) discontStepMap := by
  refine isKannanContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [sqDist_apply, discontStepMap_apply]
  split_ifs with hx hy hy
  · norm_num; positivity
  · have hy2 : 2 < y := not_le.mp hy
    nlinarith [sq_nonneg x]
  · have hx2 : 2 < x := not_le.mp hx
    nlinarith [sq_nonneg y]
  · norm_num; positivity

/-- `BMetric.discontStepMap` is a Chatterjea contraction on $(\mathbb{R}, d_{\mathrm{sq}})$ with
$s = 2$ and $\alpha = \frac{1}{16}$. -/
theorem isChatterjeaContraction_two_sqDist_discontStepMap :
    IsChatterjeaContraction 2 sqDist (1 / 16) discontStepMap := by
  refine isChatterjeaContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [sqDist_apply, discontStepMap_apply]
  split_ifs with hx hy hy
  · norm_num; positivity
  · have hy2 : 2 < y := not_le.mp hy
    nlinarith [sq_nonneg (x - (-1 / 2))]
  · have hx2 : 2 < x := not_le.mp hx
    nlinarith [sq_nonneg (y - (-1 / 2))]
  · norm_num; positivity

/-- `BMetric.discontStepMap` is a Kannan contraction on $(\mathbb{R}, \mathrm{rpowDist}\ 3)$ with
$s = 4$ and $\alpha = \frac{1}{16}$. -/
theorem isKannanContraction_four_rpowDist_three_discontStepMap :
    IsKannanContraction 4 (rpowDist 3) (1 / 16) discontStepMap := by
  have hbranch : ∀ u v : ℝ, u ≤ 2 → 2 < v →
      |(0 : ℝ) - (-1 / 2)| ^ (3 : ℝ) ≤
        (1 / 16 : ℝ) * (|u - 0| ^ (3 : ℝ) + |v - (-1 / 2)| ^ (3 : ℝ)) := by
    intro u v _ hv
    have hv52 : (5 / 2 : ℝ) ≤ |v - (-1 / 2)| := by
      rw [abs_of_pos (by linarith)]
      linarith
    have hv_pow : (5 / 2 : ℝ) ^ (3 : ℝ) ≤ |v - (-1 / 2)| ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hv52 (by norm_num)
    have hu_nn : 0 ≤ |u - 0| ^ (3 : ℝ) := Real.rpow_nonneg (abs_nonneg _) 3
    have hnum : |(0 : ℝ) - (-1 / 2)| ^ (3 : ℝ) = 1 / 8 := by norm_num
    have hnum2 : (5 / 2 : ℝ) ^ (3 : ℝ) = 125 / 8 := by norm_num
    linarith
  refine isKannanContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [rpowDist_apply, Real.dist_eq, discontStepMap_apply]
  split_ifs with hx hy hy
  · simp only [sub_self, abs_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
    positivity
  · exact hbranch x y hx (not_le.mp hy)
  · simpa only [abs_sub_comm (-1 / 2 : ℝ) 0, add_comm] using hbranch y x hy (not_le.mp hx)
  · simp only [sub_self, abs_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
    positivity

/-- `BMetric.discontStepMap` is a Chatterjea contraction on $(\mathbb{R}, \mathrm{rpowDist}\ 3)$
with $s = 4$ and $\alpha = \frac{1}{16}$. -/
theorem isChatterjeaContraction_four_rpowDist_three_discontStepMap :
    IsChatterjeaContraction 4 (rpowDist 3) (1 / 16) discontStepMap := by
  have hbranch : ∀ u v : ℝ, u ≤ 2 → 2 < v →
      |(0 : ℝ) - (-1 / 2)| ^ (3 : ℝ) ≤
        (1 / 16 : ℝ) * (|u - (-1 / 2)| ^ (3 : ℝ) + |v - 0| ^ (3 : ℝ)) := by
    intro u v _ hv
    have hv2 : (2 : ℝ) ≤ |v - 0| := by
      rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    have hv_pow : (2 : ℝ) ^ (3 : ℝ) ≤ |v - 0| ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hv2 (by norm_num)
    have hu_nn : 0 ≤ |u - (-1 / 2)| ^ (3 : ℝ) := Real.rpow_nonneg (abs_nonneg _) 3
    have hnum : |(0 : ℝ) - (-1 / 2)| ^ (3 : ℝ) = 1 / 8 := by norm_num
    have hnum2 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    linarith
  refine isChatterjeaContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [rpowDist_apply, Real.dist_eq, discontStepMap_apply]
  split_ifs with hx hy hy
  · simp only [sub_self, abs_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
    positivity
  · exact hbranch x y hx (not_le.mp hy)
  · simpa only [abs_sub_comm (-1 / 2 : ℝ) 0, add_comm] using hbranch y x hy (not_le.mp hx)
  · simp only [sub_self, abs_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
    positivity

/-- The unique fixed point of `BMetric.discontStepMap` on $(\mathbb{R}, d_{\mathrm{sq}})$ is
$0$. -/
theorem fixedPoint_discontStepMap_eq_zero :
    isKannanContraction_two_sqDist_discontStepMap.fixedPoint
      isBMetric_two_sqDist isComplete_sqDist = 0 := by
  symm
  refine isKannanContraction_two_sqDist_discontStepMap.eq_fixedPoint_of_isFixedPt
    isBMetric_two_sqDist isComplete_sqDist ?_
  simp [Function.IsFixedPt, discontStepMap_apply]

/-- `BMetric.discontStepMap` is discontinuous on $\mathbb{R}$. -/
theorem not_continuous_discontStepMap : ¬ Continuous discontStepMap := by
  intro hcont
  rw [Metric.continuous_iff] at hcont
  obtain ⟨δ, hδ, hmap⟩ := hcont 2 (1 / 4) (by norm_num)
  have hy_lt : dist (2 + δ / 2) 2 < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith
  have hdist := hmap (2 + δ / 2) hy_lt
  have hval : discontStepMap (2 + δ / 2) = -1 / 2 := by
    simp only [discontStepMap_apply]
    split_ifs with h
    · linarith
    · rfl
  have h2 : discontStepMap 2 = 0 := by norm_num [discontStepMap_apply]
  rw [hval, h2, Real.dist_eq] at hdist
  norm_num at hdist

/-- `BMetric.discontStepMap` is not a Banach contraction on $(\mathbb{R}, d_{\mathrm{sq}})$ for
any parameter $\alpha \in \mathbb{R}$. -/
theorem not_isContraction_sqDist_discontStepMap (α : ℝ) :
    ¬ IsContraction sqDist α discontStepMap := by
  intro h
  have hle := h.2.2 2 (5 / 2)
  norm_num [sqDist_apply, discontStepMap_apply] at hle
  linarith [h.2.1]

/-- Separating witness on $(\mathbb{R}, d_{\mathrm{sq}})$: there exists a discontinuous self-map
that is both a Kannan contraction and a Chatterjea contraction with constant $s = 2$, yet fails
to be a Banach contraction for every parameter $\alpha \in \mathbb{R}$. -/
theorem exists_discont_kannan_chatterjea_not_isContraction_sqDist :
    ∃ T : ℝ → ℝ, ¬ Continuous T ∧
      IsKannanContraction 2 sqDist (1 / 16) T ∧
      IsChatterjeaContraction 2 sqDist (1 / 16) T ∧
      ∀ α, ¬ IsContraction sqDist α T :=
  ⟨discontStepMap, not_continuous_discontStepMap,
    isKannanContraction_two_sqDist_discontStepMap,
    isChatterjeaContraction_two_sqDist_discontStepMap,
    not_isContraction_sqDist_discontStepMap⟩

end Witnesses

end BMetric
