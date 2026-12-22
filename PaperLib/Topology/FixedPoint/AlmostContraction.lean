module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Berinde Almost Contractions and Auxiliary Uniqueness

Berinde $(\delta, L)$-almost contractions (weak contractions), Picard orbit convergence on
complete metric spaces without continuity hypotheses, quantitative error estimates, Berinde's
auxiliary $(\delta', L')$-uniqueness condition, and multi-fixed-point separating witnesses.

## Main declarations

- `IsAlmostContraction`, `IsAlmostContraction.limitFixedPoint`: Berinde almost contractions,
  Picard convergence to initial-point-dependent fixed points, and orbit error bounds.
- `IsUniqueAlmostContraction`, `IsUniqueAlmostContraction.fixedPoint`: Berinde's auxiliary
  uniqueness condition, global fixed-point uniqueness, and geometric convergence bounds.
- `almostContractionTwoFixedMap`, `exists_nontrivial_isAlmostContraction_two_fixedPts`:
  two-fixed-point witness separating `IsAlmostContraction` from `IsUniqueAlmostContraction`.

## References

* Vasile Berinde, Mădălina Păcurar, *Recent developments in the fixed point theory of enriched
  contractive mappings. A survey*, arXiv:2404.04928 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section AlmostContraction

open Set Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Berinde $(\delta, L)$-almost
contraction* (or *weak contraction*) if $\delta \in [0, 1)$, $L \ge 0$, and
$d(Tx, Ty) \le \delta \, d(x, y) + L \, d(y, Tx)$ for all $x, y \in X$. -/
def IsAlmostContraction {X : Type*} [PseudoMetricSpace X] (δ L : ℝ) (T : X → X) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧ ∀ x y, dist (T x) (T y) ≤ δ * dist x y + L * dist y (T x)

/-- Unfolding characterization of `IsAlmostContraction δ L T`. -/
@[grind =]
lemma isAlmostContraction_iff {X : Type*} [PseudoMetricSpace X] {δ L : ℝ} {T : X → X} :
    IsAlmostContraction δ L T ↔
      0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧ ∀ x y, dist (T x) (T y) ≤ δ * dist x y + L * dist y (T x) :=
  Iff.rfl

/-- A Berinde $(\delta, L)$-almost contraction satisfying the auxiliary uniqueness condition
$d(Tx, Ty) \le \delta' d(x, y) + L' d(x, Tx)$ with $\delta' \in [0, 1)$ and $L' \ge 0$. -/
def IsUniqueAlmostContraction {X : Type*} [PseudoMetricSpace X] (δ L δ' L' : ℝ) (T : X → X) :
    Prop :=
  0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧ (∀ x y, dist (T x) (T y) ≤ δ * dist x y + L * dist y (T x)) ∧
    0 ≤ δ' ∧ δ' < 1 ∧ 0 ≤ L' ∧ ∀ x y, dist (T x) (T y) ≤ δ' * dist x y + L' * dist x (T x)

/-- Unfolding characterization of `IsUniqueAlmostContraction δ L δ' L' T`. -/
@[grind =]
lemma isUniqueAlmostContraction_iff {X : Type*} [PseudoMetricSpace X] {δ L δ' L' : ℝ}
    {T : X → X} :
    IsUniqueAlmostContraction δ L δ' L' T ↔
      0 ≤ δ ∧ δ < 1 ∧ 0 ≤ L ∧ (∀ x y, dist (T x) (T y) ≤ δ * dist x y + L * dist y (T x)) ∧
        0 ≤ δ' ∧ δ' < 1 ∧ 0 ≤ L' ∧ ∀ x y, dist (T x) (T y) ≤ δ' * dist x y + L' * dist x (T x) :=
  Iff.rfl

/-- Equivalence of `IsUniqueAlmostContraction` with `IsAlmostContraction` plus the uniqueness
estimate. -/
theorem isUniqueAlmostContraction_iff_isAlmostContraction {X : Type*} [PseudoMetricSpace X]
    {δ L δ' L' : ℝ} {T : X → X} :
    IsUniqueAlmostContraction δ L δ' L' T ↔
      IsAlmostContraction δ L T ∧
        0 ≤ δ' ∧ δ' < 1 ∧ 0 ≤ L' ∧ ∀ x y, dist (T x) (T y) ≤ δ' * dist x y + L' * dist x (T x) := by
  rw [isUniqueAlmostContraction_iff, isAlmostContraction_iff]; tauto

/-- Every Banach $c$-contraction ($c \in [0, 1)$) is a $(c, 0)$-almost contraction. -/
theorem IsAlmostContraction.of_dist_le_mul {X : Type*} [PseudoMetricSpace X] {c : ℝ} {T : X → X}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hT : ∀ x y, dist (T x) (T y) ≤ c * dist x y) :
    IsAlmostContraction c 0 T :=
  ⟨hc₀, hc₁, le_rfl, fun x y ↦ by simpa using hT x y⟩

/-- Every Banach $c$-contraction ($c \in [0, 1)$) satisfies the unique $(c, 0, c, 0)$-almost
contraction condition. -/
theorem IsUniqueAlmostContraction.of_dist_le_mul {X : Type*} [PseudoMetricSpace X] {c : ℝ}
    {T : X → X} (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hT : ∀ x y, dist (T x) (T y) ≤ c * dist x y) :
    IsUniqueAlmostContraction c 0 c 0 T :=
  isUniqueAlmostContraction_iff_isAlmostContraction.mpr
    ⟨IsAlmostContraction.of_dist_le_mul hc₀ hc₁ hT, hc₀, hc₁, le_rfl,
      fun x y ↦ by simpa using hT x y⟩

/-- Every Banach `ContractingWith` map is a $(K, 0)$-almost contraction. -/
theorem _root_.ContractingWith.isAlmostContraction {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsAlmostContraction K 0 T :=
  IsAlmostContraction.of_dist_le_mul K.coe_nonneg (NNReal.coe_lt_one.mpr hT.1) hT.dist_le_mul

/-- Every Banach `ContractingWith` map satisfies `IsUniqueAlmostContraction`. -/
theorem _root_.ContractingWith.isUniqueAlmostContraction {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsUniqueAlmostContraction K 0 K 0 T :=
  IsUniqueAlmostContraction.of_dist_le_mul K.coe_nonneg (NNReal.coe_lt_one.mpr hT.1) hT.dist_le_mul

namespace IsAlmostContraction

/-- Graphic step-contraction inequality $d(Tx, T(Tx)) \le \delta \, d(x, Tx)$. -/
theorem step_dist_le {X : Type*} [PseudoMetricSpace X] {δ L : ℝ} {T : X → X}
    (h : IsAlmostContraction δ L T) (x : X) : dist (T x) (T (T x)) ≤ δ * dist x (T x) := by
  simpa using h.2.2.2 x (T x)

/-- Every Picard orbit of a Berinde almost contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {δ L : ℝ} {T : X → X}
    (h : IsAlmostContraction δ L T) (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) :=
  cauchySeq_of_step_decay h.1 h.2.1 (fun _ ↦ le_rfl) fun k ↦ by
    simpa only [iterate_succ_apply'] using h.step_dist_le (T^[k] x₀)

variable {X : Type*} [MetricSpace X] {δ L : ℝ} {T : X → X}

/-- Any limit of a Picard orbit of a Berinde almost contraction on a metric space is a fixed point
of $T$, without requiring continuity of $T$. -/
theorem isFixedPt_of_tendsto_iterate (h : IsAlmostContraction δ L T) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p)) : IsFixedPt T p := by
  have hbound : ∀ n, dist p (T p) ≤
      (1 + L) * dist (T^[n + 1] x₀) p + δ * dist (T^[n] x₀) p := fun n ↦ by
    have htri : dist p (T p) ≤ dist (T^[n + 1] x₀) p + dist (T^[n + 1] x₀) (T p) := by
      rw [dist_comm (T^[n + 1] x₀) p]; exact dist_triangle p (T^[n + 1] x₀) (T p)
    have hac : dist (T^[n + 1] x₀) (T p) ≤ δ * dist (T^[n] x₀) p + L * dist (T^[n + 1] x₀) p := by
      simpa only [iterate_succ_apply', dist_comm p] using h.2.2.2 (T^[n] x₀) p
    linarith
  have ht0 := tendsto_iff_dist_tendsto_zero.mp hp
  have ht1 := (tendsto_add_atTop_iff_nat 1).mpr ht0
  have hlim : Tendsto (fun n ↦ (1 + L) * dist (T^[n + 1] x₀) p + δ * dist (T^[n] x₀) p)
      atTop (𝓝 0) := by simpa using (ht1.const_mul (1 + L)).add (ht0.const_mul δ)
  exact dist_le_zero.mp (by rw [dist_comm]; exact ge_of_tendsto hlim (Eventually.of_forall hbound))

variable [CompleteSpace X]

/-- Limit fixed point $\lim_{n \to \infty} T^{[n]}(x_0)$ of a Berinde almost contraction starting
from $x_0 \in X$. -/
noncomputable def limitFixedPoint (h : IsAlmostContraction δ L T) (x₀ : X) : X :=
  (cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)).choose

/-- Explicit definition of `IsAlmostContraction.limitFixedPoint`. -/
lemma limitFixedPoint_def (h : IsAlmostContraction δ L T) (x₀ : X) :
    h.limitFixedPoint x₀ = (cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)).choose :=
  rfl

/-- Berinde's almost contraction convergence theorem: for every $x_0 \in X$, the Picard orbit
$T^{[n]}(x_0)$ converges to `IsAlmostContraction.limitFixedPoint`. -/
theorem tendsto_iterate_limitFixedPoint (h : IsAlmostContraction δ L T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 (h.limitFixedPoint x₀)) :=
  (cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)).choose_spec

/-- `IsAlmostContraction.limitFixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_limitFixedPoint (h : IsAlmostContraction δ L T) (x₀ : X) :
    IsFixedPt T (h.limitFixedPoint x₀) :=
  h.isFixedPt_of_tendsto_iterate (h.tendsto_iterate_limitFixedPoint x₀)

/-- `IsAlmostContraction.limitFixedPoint` belongs to `Function.fixedPoints`. -/
theorem limitFixedPoint_mem_fixedPoints (h : IsAlmostContraction δ L T) (x₀ : X) :
    h.limitFixedPoint x₀ ∈ fixedPoints T :=
  h.isFixedPt_limitFixedPoint x₀

/-- Every Berinde almost contraction on a nonempty complete metric space has a nonempty
fixed-point set. -/
theorem nonempty_fixedPoints [Nonempty X] (h : IsAlmostContraction δ L T) :
    (fixedPoints T).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨h.limitFixedPoint x₀, h.limitFixedPoint_mem_fixedPoints x₀⟩

/-- Starting from a fixed point $x_0$ yields `IsAlmostContraction.limitFixedPoint` equal to
$x_0$. -/
theorem limitFixedPoint_eq_of_isFixedPt (h : IsAlmostContraction δ L T) {x₀ : X}
    (hx₀ : IsFixedPt T x₀) : h.limitFixedPoint x₀ = x₀ := by
  have hconst : (fun n ↦ T^[n] x₀) = fun _ ↦ x₀ := funext fun n ↦ hx₀.iterate n
  have hlim := h.tendsto_iterate_limitFixedPoint x₀
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- A priori error bound $d(T^{[n]}(x_0), x^\ast) \le \frac{\delta^n}{1 - \delta} d(x_0, Tx_0)$
toward `IsAlmostContraction.limitFixedPoint`. -/
theorem apriori_dist_iterate_le (h : IsAlmostContraction δ L T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) (h.limitFixedPoint x₀) ≤ δ ^ n / (1 - δ) * dist x₀ (T x₀) :=
  apriori_dist_le_of_step_decay h.1 h.2.1 (fun _ ↦ le_rfl)
    (fun k ↦ by simpa only [iterate_succ_apply'] using h.step_dist_le (T^[k] x₀))
    (h.tendsto_iterate_limitFixedPoint x₀) n

/-- Subtractive $(n, i)$-step error bound toward `IsAlmostContraction.limitFixedPoint`
($i \le n$). -/
theorem dist_iterate_le_of_le (h : IsAlmostContraction δ L T) (x₀ : X) {n i : ℕ} (hi : i ≤ n) :
    dist (T^[n] x₀) (h.limitFixedPoint x₀) ≤
      δ ^ i / (1 - δ) * dist (T^[n - i + 1] x₀) (T^[n - i] x₀) := by
  have hle := dist_le_of_le_of_step_decay h.1 h.2.1 (fun _ ↦ le_rfl)
    (fun k ↦ by simpa only [iterate_succ_apply'] using h.step_dist_le (T^[k] x₀))
    (h.tendsto_iterate_limitFixedPoint x₀) hi
  rwa [dist_comm (T^[n - i] x₀)] at hle

/-- A posteriori error bound toward `IsAlmostContraction.limitFixedPoint` ($n \ge 1$). -/
theorem aposteriori_dist_iterate_le (h : IsAlmostContraction δ L T) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    dist (T^[n] x₀) (h.limitFixedPoint x₀) ≤ δ / (1 - δ) * dist (T^[n] x₀) (T^[n - 1] x₀) := by
  simpa [Nat.sub_add_cancel hn] using h.dist_iterate_le_of_le x₀ hn

/-- Additive $(n, i)$-step error bound toward `IsAlmostContraction.limitFixedPoint` ($n \ge 1$). -/
theorem dist_iterate_add_sub_one_le (h : IsAlmostContraction δ L T) (x₀ : X) {n : ℕ} (hn : 1 ≤ n)
    (i : ℕ) :
    dist (T^[n + i - 1] x₀) (h.limitFixedPoint x₀) ≤
      δ ^ i / (1 - δ) * dist (T^[n] x₀) (T^[n - 1] x₀) := by
  have hle := dist_add_sub_one_le_of_step_decay h.1 h.2.1 (fun _ ↦ le_rfl)
    (fun k ↦ by simpa only [iterate_succ_apply'] using h.step_dist_le (T^[k] x₀))
    (h.tendsto_iterate_limitFixedPoint x₀) hn i
  rw [Nat.sub_add_cancel hn, dist_comm (T^[n - 1] x₀)] at hle; exact hle

end IsAlmostContraction

/-- Berinde's auxiliary uniqueness criterion: if $d(Tx, Ty) \le \delta' d(x, y) + L' d(x, Tx)$
with $\delta' < 1$, then $T$ admits at most one fixed point. -/
theorem eq_of_isFixedPt_of_dist_le_add_dist_self {X : Type*} [MetricSpace X] {δ' L' : ℝ}
    {T : X → X} (hδ' : δ' < 1)
    (huniq : ∀ x y, dist (T x) (T y) ≤ δ' * dist x y + L' * dist x (T x)) {p q : X}
    (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  have hle := huniq p q
  rw [hp.eq, hq.eq, dist_self, mul_zero, add_zero] at hle
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := p) (y := q)])

/-- Standalone uniqueness theorem for a Berinde almost contraction satisfying the auxiliary
uniqueness condition $d(Tx, Ty) \le \delta' d(x, y) + L' d(x, Tx)$ with $\delta' < 1$. -/
theorem existsUnique_fixedPt_of_isAlmostContraction {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {δ L δ' L' : ℝ} {T : X → X} (hT : IsAlmostContraction δ L T) (hδ' : δ' < 1)
    (huniq : ∀ x y, dist (T x) (T y) ≤ δ' * dist x y + L' * dist x (T x)) :
    ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨hT.limitFixedPoint x₀, hT.isFixedPt_limitFixedPoint x₀,
    fun q hq ↦ eq_of_isFixedPt_of_dist_le_add_dist_self hδ' huniq hq
      (hT.isFixedPt_limitFixedPoint x₀)⟩

namespace IsUniqueAlmostContraction

/-- Every `IsUniqueAlmostContraction` on a pseudometric space is an `IsAlmostContraction`. -/
theorem isAlmostContraction {X : Type*} [PseudoMetricSpace X] {δ L δ' L' : ℝ} {T : X → X}
    (h : IsUniqueAlmostContraction δ L δ' L' T) : IsAlmostContraction δ L T :=
  (isUniqueAlmostContraction_iff_isAlmostContraction.mp h).1

variable {X : Type*} [MetricSpace X] {δ L δ' L' : ℝ} {T : X → X}

/-- Any two fixed points of an `IsUniqueAlmostContraction` coincide. -/
theorem eq_of_isFixedPt (h : IsUniqueAlmostContraction δ L δ' L' T) {p q : X} (hp : IsFixedPt T p)
    (hq : IsFixedPt T q) : p = q :=
  eq_of_isFixedPt_of_dist_le_add_dist_self h.2.2.2.2.2.1 h.2.2.2.2.2.2.2 hp hq

/-- Contraction toward a fixed point $p$: $d(Tx, p) \le \delta' d(x, p)$ for every $x \in X$. -/
theorem dist_apply_le_of_isFixedPt (h : IsUniqueAlmostContraction δ L δ' L' T) {p : X}
    (hp : IsFixedPt T p) (x : X) : dist (T x) p ≤ δ' * dist x p := by
  have hle := h.2.2.2.2.2.2.2 p x
  rw [hp.eq, dist_self, mul_zero, add_zero, dist_comm p (T x), dist_comm p x] at hle
  exact hle

variable [CompleteSpace X] [Nonempty X]

/-- Berinde's uniqueness theorem for almost contractions: every `IsUniqueAlmostContraction` on a
nonempty complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsUniqueAlmostContraction δ L δ' L' T) :
    ∃! p : X, IsFixedPt T p :=
  existsUnique_fixedPt_of_isAlmostContraction h.isAlmostContraction h.2.2.2.2.2.1 h.2.2.2.2.2.2.2

/-- Distinguished unique fixed point of an `IsUniqueAlmostContraction`. -/
noncomputable def fixedPoint (h : IsUniqueAlmostContraction δ L δ' L' T) : X :=
  h.existsUnique_fixedPt.choose

/-- Explicit definition of `IsUniqueAlmostContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsUniqueAlmostContraction δ L δ' L' T) :
    h.fixedPoint = h.existsUnique_fixedPt.choose :=
  rfl

/-- `IsUniqueAlmostContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (h : IsUniqueAlmostContraction δ L δ' L' T) :
    IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsUniqueAlmostContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsUniqueAlmostContraction δ L δ' L' T) {q : X}
    (hq : IsFixedPt T q) : q = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of an `IsUniqueAlmostContraction` is a singleton. -/
theorem fixedPoints_eq_singleton (h : IsUniqueAlmostContraction δ L δ' L' T) :
    fixedPoints T = {h.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hq, fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint⟩

/-- For every $x_0 \in X$, `IsAlmostContraction.limitFixedPoint` coincides with
`IsUniqueAlmostContraction.fixedPoint`. -/
theorem limitFixedPoint_eq_fixedPoint (h : IsUniqueAlmostContraction δ L δ' L' T) (x₀ : X) :
    h.isAlmostContraction.limitFixedPoint x₀ = h.fixedPoint :=
  h.eq_fixedPoint_of_isFixedPt (h.isAlmostContraction.isFixedPt_limitFixedPoint x₀)

/-- Every Picard orbit of an `IsUniqueAlmostContraction` converges to
`IsUniqueAlmostContraction.fixedPoint`. -/
theorem tendsto_iterate (h : IsUniqueAlmostContraction δ L δ' L' T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  h.limitFixedPoint_eq_fixedPoint x₀ ▸ h.isAlmostContraction.tendsto_iterate_limitFixedPoint x₀

/-- Geometric convergence rate $d(T^{[n]}(x_0), p) \le (\delta')^n d(x_0, p)$. -/
theorem dist_iterate_le_pow_mul (h : IsUniqueAlmostContraction δ L δ' L' T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤ δ' ^ n * dist x₀ h.fixedPoint := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (h.dist_apply_le_of_isFixedPt h.isFixedPt_fixedPoint _).trans
      (mul_le_mul_of_nonneg_left ih h.2.2.2.2.1)

/-- A priori error bound toward `IsUniqueAlmostContraction.fixedPoint`. -/
theorem apriori_dist_iterate_le (h : IsUniqueAlmostContraction δ L δ' L' T) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) h.fixedPoint ≤ δ ^ n / (1 - δ) * dist x₀ (T x₀) :=
  h.limitFixedPoint_eq_fixedPoint x₀ ▸ h.isAlmostContraction.apriori_dist_iterate_le x₀ n

/-- Subtractive $(n, i)$-step error bound toward `IsUniqueAlmostContraction.fixedPoint`
($i \le n$). -/
theorem dist_iterate_le_of_le (h : IsUniqueAlmostContraction δ L δ' L' T) (x₀ : X) {n i : ℕ}
    (hi : i ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤
      δ ^ i / (1 - δ) * dist (T^[n - i + 1] x₀) (T^[n - i] x₀) :=
  h.limitFixedPoint_eq_fixedPoint x₀ ▸ h.isAlmostContraction.dist_iterate_le_of_le x₀ hi

/-- A posteriori error bound toward `IsUniqueAlmostContraction.fixedPoint` ($n \ge 1$). -/
theorem aposteriori_dist_iterate_le (h : IsUniqueAlmostContraction δ L δ' L' T) (x₀ : X) {n : ℕ}
    (hn : 1 ≤ n) :
    dist (T^[n] x₀) h.fixedPoint ≤ δ / (1 - δ) * dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.limitFixedPoint_eq_fixedPoint x₀ ▸ h.isAlmostContraction.aposteriori_dist_iterate_le x₀ hn

/-- Additive $(n, i)$-step error bound toward `IsUniqueAlmostContraction.fixedPoint` ($n \ge 1$). -/
theorem dist_iterate_add_sub_one_le (h : IsUniqueAlmostContraction δ L δ' L' T) (x₀ : X) {n : ℕ}
    (hn : 1 ≤ n) (i : ℕ) :
    dist (T^[n + i - 1] x₀) h.fixedPoint ≤
      δ ^ i / (1 - δ) * dist (T^[n] x₀) (T^[n - 1] x₀) :=
  h.limitFixedPoint_eq_fixedPoint x₀ ▸ h.isAlmostContraction.dist_iterate_add_sub_one_le x₀ hn i

end IsUniqueAlmostContraction

/-- Threshold step map $T : \mathbb{R} \to \mathbb{R}$ defined by $T(x) = 0$ for $x \le 1/2$ and
$T(x) = 1$ for $x > 1/2$, a $(1/2, 2)$-almost contraction with two distinct fixed points. -/
noncomputable def almostContractionTwoFixedMap (x : ℝ) : ℝ := if x ≤ 1 / 2 then 0 else 1

/-- Explicit unfolding formula for `almostContractionTwoFixedMap`. -/
lemma almostContractionTwoFixedMap_def :
    almostContractionTwoFixedMap = fun x : ℝ ↦ if x ≤ 1 / 2 then 0 else 1 :=
  rfl

/-- Evaluation formula for `almostContractionTwoFixedMap x`. -/
@[simp, grind =]
lemma almostContractionTwoFixedMap_apply (x : ℝ) :
    almostContractionTwoFixedMap x = if x ≤ 1 / 2 then 0 else 1 :=
  rfl

/-- `almostContractionTwoFixedMap` is a Berinde $(1/2, 2)$-almost contraction on $\mathbb{R}$. -/
theorem isAlmostContraction_almostContractionTwoFixedMap :
    IsAlmostContraction (1 / 2) 2 almostContractionTwoFixedMap := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq, almostContractionTwoFixedMap_apply]
  split_ifs with hx hy hy
  · rw [sub_self, abs_zero]; positivity
  · rw [zero_sub, abs_neg, abs_one, sub_zero, abs_of_pos (by linarith : 0 < y)]
    linarith [abs_nonneg (x - y)]
  · rw [sub_zero, abs_one, abs_of_nonpos (by linarith : y - 1 ≤ 0)]
    linarith [abs_nonneg (x - y)]
  · rw [sub_self, abs_zero]; positivity

/-- $0$ is a fixed point of `almostContractionTwoFixedMap`. -/
theorem isFixedPt_almostContractionTwoFixedMap_zero :
    IsFixedPt almostContractionTwoFixedMap 0 := by
  norm_num [IsFixedPt, almostContractionTwoFixedMap_apply]

/-- $1$ is a fixed point of `almostContractionTwoFixedMap`. -/
theorem isFixedPt_almostContractionTwoFixedMap_one :
    IsFixedPt almostContractionTwoFixedMap 1 := by
  norm_num [IsFixedPt, almostContractionTwoFixedMap_apply]

/-- Non-vacuity and non-uniqueness witness: a Berinde almost contraction on a `Nontrivial`
complete metric space admitting two distinct fixed points. -/
theorem exists_nontrivial_isAlmostContraction_two_fixedPts :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X) (p q : X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧ p ≠ q ∧ IsFixedPt T p ∧ IsFixedPt T q ∧
        @IsAlmostContraction X m.toPseudoMetricSpace (1 / 2) 2 T :=
  ⟨ℝ, inferInstance, almostContractionTwoFixedMap, 0, 1, inferInstance, inferInstance,
    zero_ne_one, isFixedPt_almostContractionTwoFixedMap_zero,
    isFixedPt_almostContractionTwoFixedMap_one, isAlmostContraction_almostContractionTwoFixedMap⟩

/-- Non-vacuity witness: there exists a Berinde almost contraction on $\mathbb{R}$. -/
theorem exists_isAlmostContraction : ∃ T : ℝ → ℝ, IsAlmostContraction (1 / 2) 2 T :=
  ⟨almostContractionTwoFixedMap, isAlmostContraction_almostContractionTwoFixedMap⟩

/-- The translation $x \mapsto x + 1$ on $\mathbb{R}$ is not a Berinde almost contraction. -/
theorem not_isAlmostContraction_add_one (δ L : ℝ) :
    ¬ IsAlmostContraction δ L (fun x : ℝ ↦ x + 1) := by
  intro h
  have hfp := h.isFixedPt_limitFixedPoint 0
  linarith [hfp.eq]

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ failing `IsAlmostContraction` for all
parameters $(\delta, L)$. -/
theorem exists_not_isAlmostContraction :
    ∃ T : ℝ → ℝ, ∀ δ L, ¬ IsAlmostContraction δ L T :=
  ⟨fun x ↦ x + 1, not_isAlmostContraction_add_one⟩

/-- `almostContractionTwoFixedMap` fails `IsUniqueAlmostContraction` for all $(\delta', L')$. -/
theorem not_isUniqueAlmostContraction_almostContractionTwoFixedMap (δ L δ' L' : ℝ) :
    ¬ IsUniqueAlmostContraction δ L δ' L' almostContractionTwoFixedMap :=
  fun h ↦ zero_ne_one
    (h.eq_of_isFixedPt isFixedPt_almostContractionTwoFixedMap_zero
      isFixedPt_almostContractionTwoFixedMap_one)

/-- Halving $x \mapsto x / 2$ on $\mathbb{R}$ satisfies `IsUniqueAlmostContraction` with parameters
$(1/2, 0, 1/2, 0)$. -/
theorem isUniqueAlmostContraction_div_two :
    IsUniqueAlmostContraction (1 / 2) 0 (1 / 2) 0 (fun x : ℝ ↦ x / 2) := by
  refine IsUniqueAlmostContraction.of_dist_le_mul (by norm_num) (by norm_num) fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Non-vacuity witness: there exists an `IsUniqueAlmostContraction` on $\mathbb{R}$. -/
theorem exists_isUniqueAlmostContraction :
    ∃ T : ℝ → ℝ, IsUniqueAlmostContraction (1 / 2) 0 (1 / 2) 0 T :=
  ⟨fun x ↦ x / 2, isUniqueAlmostContraction_div_two⟩

/-- Non-tautology witness: there exists an almost contraction on $\mathbb{R}$ failing
`IsUniqueAlmostContraction` for all parameters. -/
theorem exists_not_isUniqueAlmostContraction :
    ∃ T : ℝ → ℝ, IsAlmostContraction (1 / 2) 2 T ∧
      ∀ δ L δ' L', ¬ IsUniqueAlmostContraction δ L δ' L' T :=
  ⟨almostContractionTwoFixedMap, isAlmostContraction_almostContractionTwoFixedMap,
    not_isUniqueAlmostContraction_almostContractionTwoFixedMap⟩

end AlmostContraction
