module

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.SinghContraction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Topology.FixedPoint.Maia

/-!
# Iterated Contractions: Iterate Bridges and Singh–Chatterjea Extensions

Fixed-point and full-orbit convergence bridges for iterated self-mappings on topological and
complete metric spaces, Singh–Chatterjea iterated Chatterjea contractions (building on
`FixedPoint.IsSinghContraction` in `PaperLib.Topology.FixedPoint.SinghContraction`), eventual
Singh–Chatterjea thresholds for Banach contractions, and discontinuous and sharp optimality
counterexamples.

## Main declarations

- `isFixedPt_of_isFixedPt_iterate_unique`,
  `existsUnique_fixedPt_of_existsUnique_fixedPt_iterate`, `tendsto_iterate_of_tendsto_iterate_pow`,
  `isUniqueAlmostContraction_iterate_existsUnique_fixedPt`,
  `isUniqueAlmostContraction_iterate_tendsto_iterate`, `contractingWith_iterate_tendsto_iterate`,
  `existsUnique_fixedPt_of_isKannanContraction_iterate`,
  `tendsto_iterate_of_isKannanContraction_iterate`: general fixed-point uniqueness transfer and
  full-orbit convergence bridges from $T^{[p]}$ to $T$.
- `IsSinghChatterjeaContraction`, `IsSinghChatterjeaContraction.fixedPoint`,
  `IsSinghChatterjeaContraction.tendsto_iterate`,
  `FixedPoint.IsSinghContraction.isSinghChatterjeaContraction`: Singh–Chatterjea iterated
  Chatterjea contractions, Singh-to-Singh–Chatterjea and Banach-to-Singh–Chatterjea
  small-constant bridges, unique fixed points, and full-orbit convergence for all
  $p \in \mathbb{N}$.
- `minIterPowLeThird`, `minIterPowLtThird`, `ContractingWith.exists_isSinghChatterjeaContraction`:
  exact logarithmic threshold orders for $c^p \le 1/3$ and $c^p < 1/3$, proving that every
  Banach contraction eventually satisfies the Singh–Chatterjea condition.
- `singhChatterjeaSepMap`, `singhChatterjeaNonBanachMap`, `cyclicNegCycleMap`,
  `exists_banach_not_isSinghChatterjeaContraction_le`: discontinuous and continuous separating
  witnesses, sharpness of $c < 1/3$ and $\frac{c}{1 - c}$, and sharpness of `minIterPowLtThird`.

## References

* Zouaoui Bekri, Nicola Fabiano, *Fixed Point Theory For Singh-Chatterjea Type Contractive
  Mappings*, arXiv:2510.11975 (2025) (source licensed under CC BY 4.0).
-/

public section

section IterateBridges

open Filter Function
open scoped Topology NNReal

/-- If $x^\ast$ is the unique fixed point of $T^{[p]}$ ($p \in \mathbb{N}$), then $x^\ast$ is a
fixed point of $T$. -/
theorem isFixedPt_of_isFixedPt_iterate_unique {X : Type*} {T : X → X} {p : ℕ} {xStar : X}
    (hfix : IsFixedPt (T^[p]) xStar) (huniq : ∀ y : X, IsFixedPt (T^[p]) y → y = xStar) :
    IsFixedPt T xStar := by
  refine huniq (T xStar) ?_
  change T^[p] (T xStar) = T xStar
  rw [← iterate_succ_apply, iterate_succ_apply', hfix.eq]

/-- If $T^{[p]}$ ($p \in \mathbb{N}$) admits a unique fixed point, then $T$ admits a unique fixed
point. -/
theorem existsUnique_fixedPt_of_existsUnique_fixedPt_iterate {X : Type*} {T : X → X} {p : ℕ}
    (h : ∃! x : X, IsFixedPt (T^[p]) x) : ∃! x : X, IsFixedPt T x := by
  obtain ⟨xStar, hxfix, hxuniq⟩ := h
  exact ⟨xStar, isFixedPt_of_isFixedPt_iterate_unique hxfix hxuniq,
    fun y hy ↦ hxuniq y (hy.iterate p)⟩

/-- Full-orbit convergence from iterate-power convergence: if $p \ge 1$ and $(T^{[p]})^{[n]}(y)
\to x^\ast$ for every $y \in X$ in a topological space, then $T^{[n]}(x_0) \to x^\ast$ for every
$x_0 \in X$. -/
theorem tendsto_iterate_of_tendsto_iterate_pow {X : Type*} [TopologicalSpace X] {T : X → X} {p : ℕ}
    (hp : 1 ≤ p) {xStar : X}
    (hpow : ∀ y : X, Tendsto (fun n ↦ (T^[p])^[n] y) atTop (𝓝 xStar)) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar) := by
  rw [Filter.tendsto_def]
  intro s hs
  choose N hN using fun r : Fin p ↦
    Filter.eventually_atTop.mp ((hpow (T^[r.val] x₀)).eventually hs)
  refine Filter.eventually_atTop.mpr ⟨p * Finset.univ.sup N, fun n hn ↦ ?_⟩
  have hk : Finset.univ.sup N ≤ n / p :=
    (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hn)
  have hmem := hN ⟨n % p, Nat.mod_lt n hp⟩ (n / p) (le_trans (Finset.le_sup (Finset.mem_univ _)) hk)
  rwa [← iterate_mul, ← iterate_add_apply, Nat.div_add_mod] at hmem

/-- Unique-fixed-point existence for $T$ whenever $T^{[p]}$ ($p \in \mathbb{N}$) satisfies
`IsUniqueAlmostContraction` on a nonempty complete metric space. -/
theorem isUniqueAlmostContraction_iterate_existsUnique_fixedPt {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {δ L δ' L' : ℝ} {T : X → X} {p : ℕ}
    (hT : IsUniqueAlmostContraction δ L δ' L' (T^[p])) : ∃! xStar : X, IsFixedPt T xStar :=
  existsUnique_fixedPt_of_existsUnique_fixedPt_iterate hT.existsUnique_fixedPt

/-- Full-orbit convergence $T^{[n]}(x_0) \to x^\ast$ whenever $T^{[p]}$ ($p \in \mathbb{N}$)
satisfies `IsUniqueAlmostContraction` on a nonempty complete metric space. -/
theorem isUniqueAlmostContraction_iterate_tendsto_iterate {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {δ L δ' L' : ℝ} {T : X → X} {p : ℕ}
    (hT : IsUniqueAlmostContraction δ L δ' L' (T^[p])) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 hT.fixedPoint) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hsub : ∀ x y : X, x = y :=
      fun x y ↦ hT.eq_of_isFixedPt (isFixedPt_id x) (isFixedPt_id y)
    rw [show (fun n ↦ T^[n] x₀) = fun _ ↦ hT.fixedPoint from funext fun n ↦ hsub _ _]
    exact tendsto_const_nhds
  · exact tendsto_iterate_of_tendsto_iterate_pow hp (fun y ↦ hT.tendsto_iterate y) x₀

/-- Full-orbit convergence $T^{[n]}(x_0) \to x^\ast$ for any self-map whose $p$-th iterate
($p \in \mathbb{N}$) is a Banach `ContractingWith` map on a nonempty complete metric space. -/
theorem contractingWith_iterate_tendsto_iterate {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {K : ℝ≥0} {T : X → X} {p : ℕ} (hT : ContractingWith K (T^[p])) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 (hT.fixedPoint (T^[p]))) := by
  have hlim := isUniqueAlmostContraction_iterate_tendsto_iterate hT.isUniqueAlmostContraction x₀
  have heq : hT.isUniqueAlmostContraction.fixedPoint = hT.fixedPoint (T^[p]) :=
    (hT.isUniqueAlmostContraction.eq_fixedPoint_of_isFixedPt hT.fixedPoint_isFixedPt).symm
  rwa [heq] at hlim

/-- Standalone fixed-point existence and uniqueness for any $p \in \mathbb{N}$ (including $p = 0$)
when $T^{[p]}$ is a Kannan contraction on a nonempty complete metric space. -/
theorem existsUnique_fixedPt_of_isKannanContraction_iterate {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {a : ℝ} {T : X → X} {p : ℕ} (h : IsKannanContraction a (T^[p])) :
    ∃! x : X, IsFixedPt T x :=
  isUniqueAlmostContraction_iterate_existsUnique_fixedPt h.isUniqueAlmostContraction

/-- Standalone full-orbit convergence for any $p \in \mathbb{N}$ (including $p = 0$) when
$T^{[p]}$ is a Kannan contraction on a nonempty complete metric space. -/
theorem tendsto_iterate_of_isKannanContraction_iterate {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {a : ℝ} {T : X → X} {p : ℕ} (h : IsKannanContraction a (T^[p]))
    (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  isUniqueAlmostContraction_iterate_tendsto_iterate h.isUniqueAlmostContraction x₀

end IterateBridges

section SinghChatterjeaContraction

open Set Filter Function
open scoped Topology

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Singh–Chatterjea contraction* of
order $p \ge 1$ and parameter $b \in [0, 1/2)$ if its $p$-th iterate $T^{[p]}$ is a Chatterjea
contraction with parameter $b$. -/
def IsSinghChatterjeaContraction {X : Type*} [PseudoMetricSpace X] (p : ℕ) (b : ℝ) (T : X → X) :
    Prop :=
  1 ≤ p ∧ IsChatterjeaContraction b (T^[p])

/-- Unfolding characterization of `IsSinghChatterjeaContraction p b T`. -/
@[grind =]
lemma isSinghChatterjeaContraction_iff {X : Type*} [PseudoMetricSpace X] {p : ℕ} {b : ℝ}
    {T : X → X} :
    IsSinghChatterjeaContraction p b T ↔ 1 ≤ p ∧ IsChatterjeaContraction b (T^[p]) :=
  Iff.rfl

/-- Every Chatterjea contraction is a Singh–Chatterjea contraction of order $p = 1$. -/
lemma IsChatterjeaContraction.isSinghChatterjeaContraction {X : Type*} [PseudoMetricSpace X]
    {b : ℝ} {T : X → X} (h : IsChatterjeaContraction b T) :
    IsSinghChatterjeaContraction 1 b T :=
  ⟨le_rfl, by simpa using h⟩

/-- Every Singh contraction of order $p$ and parameter $a < 1/4$ is a Singh–Chatterjea
contraction of order $p$ and parameter $\frac{a}{1 - 2a}$. -/
theorem FixedPoint.IsSinghContraction.isSinghChatterjeaContraction {X : Type*}
    [PseudoMetricSpace X] {p : ℕ} {a : ℝ} {T : X → X}
    (h : FixedPoint.IsSinghContraction p a T) (ha : a < 1 / 4) :
    IsSinghChatterjeaContraction p (a / (1 - 2 * a)) T :=
  ⟨h.pos, h.isKannanContraction_iterate.isChatterjeaContraction ha⟩

/-- If $T^{[p]}$ ($p \ge 1$) is a Banach contraction with constant $c \in [0, 1/3)$, then $T$ is a
Singh–Chatterjea contraction of order $p$ and parameter $\frac{c}{1 - c}$. -/
theorem IsSinghChatterjeaContraction.of_dist_le_mul {X : Type*} [PseudoMetricSpace X] {p : ℕ}
    {c : ℝ} {T : X → X} (hp : 1 ≤ p) (hc₀ : 0 ≤ c) (hc₁ : c < 1 / 3)
    (hT : ∀ x y, dist (T^[p] x) (T^[p] y) ≤ c * dist x y) :
    IsSinghChatterjeaContraction p (c / (1 - c)) T :=
  ⟨hp, IsChatterjeaContraction.of_dist_le_mul hc₀ hc₁ hT⟩

namespace IsSinghChatterjeaContraction

/-- Order positivity $1 \le p$ of a Singh–Chatterjea contraction. -/
theorem pos_order {X : Type*} [PseudoMetricSpace X] {p : ℕ} {b : ℝ} {T : X → X}
    (h : IsSinghChatterjeaContraction p b T) : 1 ≤ p :=
  h.1

/-- Underlying Chatterjea contraction on $T^{[p]}$. -/
theorem isChatterjeaContraction {X : Type*} [PseudoMetricSpace X] {p : ℕ} {b : ℝ} {T : X → X}
    (h : IsSinghChatterjeaContraction p b T) : IsChatterjeaContraction b (T^[p]) :=
  h.2

/-- Every Singh–Chatterjea contraction satisfies `IsUniqueAlmostContraction` for $T^{[p]}$. -/
theorem isUniqueAlmostContraction {X : Type*} [PseudoMetricSpace X] {p : ℕ} {b : ℝ} {T : X → X}
    (h : IsSinghChatterjeaContraction p b T) :
    IsUniqueAlmostContraction (b / (1 - b)) (2 * b / (1 - b)) (b / (1 - b)) (2 * b / (1 - b))
      (T^[p]) :=
  h.isChatterjeaContraction.isUniqueAlmostContraction

variable {X : Type*} [MetricSpace X] {p : ℕ} {b : ℝ} {T : X → X}

/-- A Singh–Chatterjea contraction has at most one fixed point. -/
theorem eq_of_isFixedPt (h : IsSinghChatterjeaContraction p b T) {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : x = y :=
  h.isChatterjeaContraction.eq_of_isFixedPt (hx.iterate p) (hy.iterate p)

variable [CompleteSpace X] [Nonempty X]

/-- Fixed-point theorem for Singh–Chatterjea contractions on a nonempty complete metric space. -/
theorem existsUnique_fixedPt (h : IsSinghChatterjeaContraction p b T) : ∃! x : X, IsFixedPt T x :=
  isUniqueAlmostContraction_iterate_existsUnique_fixedPt h.isUniqueAlmostContraction

/-- Distinguished unique fixed point of a Singh–Chatterjea contraction on a complete metric
space. -/
noncomputable def fixedPoint (h : IsSinghChatterjeaContraction p b T) : X :=
  h.isChatterjeaContraction.fixedPoint

/-- Explicit definition of `IsSinghChatterjeaContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsSinghChatterjeaContraction p b T) :
    h.fixedPoint = h.isChatterjeaContraction.fixedPoint := by
  rfl

/-- `IsSinghChatterjeaContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (h : IsSinghChatterjeaContraction p b T) :
    IsFixedPt T h.fixedPoint :=
  isFixedPt_of_isFixedPt_iterate_unique h.isChatterjeaContraction.isFixedPt_fixedPoint
    fun _ hy ↦ h.isChatterjeaContraction.eq_fixedPoint_of_isFixedPt hy

/-- Uniqueness characterization of `IsSinghChatterjeaContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsSinghChatterjeaContraction p b T) {y : X}
    (hy : IsFixedPt T y) : y = h.fixedPoint :=
  h.isChatterjeaContraction.eq_fixedPoint_of_isFixedPt (hy.iterate p)

/-- The fixed-point set of a Singh–Chatterjea contraction is a singleton. -/
theorem fixedPoints_eq_singleton (h : IsSinghChatterjeaContraction p b T) :
    fixedPoints T = {h.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hy ↦ h.eq_fixedPoint_of_isFixedPt hy, fun hy ↦ hy.symm ▸ h.isFixedPt_fixedPoint⟩

/-- Block-iterate convergence $(T^{[p]})^{[n]}(x_0) \to x^\ast$ for a Singh–Chatterjea
contraction. -/
theorem tendsto_iterate_pow (h : IsSinghChatterjeaContraction p b T) (x₀ : X) :
    Tendsto (fun n ↦ (T^[p])^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  h.isChatterjeaContraction.tendsto_iterate x₀

/-- Full-orbit convergence $T^{[n]}(x_0) \to x^\ast$ for a Singh–Chatterjea contraction. -/
theorem tendsto_iterate (h : IsSinghChatterjeaContraction p b T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  isUniqueAlmostContraction_iterate_tendsto_iterate h.isUniqueAlmostContraction x₀

/-- Block geometric rate $d(T^{[p n]}(x_0), x^\ast) \le \bigl(\frac{b}{1 - b}\bigr)^n d(x_0,
x^\ast)$ for a Singh–Chatterjea contraction. -/
theorem dist_iterate_mul_le_pow_mul (h : IsSinghChatterjeaContraction p b T) (x₀ : X) (n : ℕ) :
    dist (T^[p * n] x₀) h.fixedPoint ≤ (b / (1 - b)) ^ n * dist x₀ h.fixedPoint := by
  simpa only [iterate_mul, fixedPoint_def] using
    h.isChatterjeaContraction.dist_iterate_le_pow_mul x₀ n

end IsSinghChatterjeaContraction

/-- Standalone fixed-point existence and uniqueness for any $p \in \mathbb{N}$ (including $p = 0$)
when $T^{[p]}$ is a Chatterjea contraction on a nonempty complete metric space. -/
theorem existsUnique_fixedPt_of_isChatterjeaContraction_iterate {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {b : ℝ} {T : X → X} {p : ℕ}
    (h : IsChatterjeaContraction b (T^[p])) : ∃! x : X, IsFixedPt T x :=
  isUniqueAlmostContraction_iterate_existsUnique_fixedPt h.isUniqueAlmostContraction

/-- Standalone full-orbit convergence for any $p \in \mathbb{N}$ (including $p = 0$) when
$T^{[p]}$ is a Chatterjea contraction on a nonempty complete metric space. -/
theorem tendsto_iterate_of_isChatterjeaContraction_iterate {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {b : ℝ} {T : X → X} {p : ℕ}
    (h : IsChatterjeaContraction b (T^[p])) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  isUniqueAlmostContraction_iterate_tendsto_iterate h.isUniqueAlmostContraction x₀

end SinghChatterjeaContraction

section BanachEventualThresholds

open Function
open scoped NNReal

/-- Iterate Lipschitz bound $d(T^{[n]} x, T^{[n]} y) \le c^n d(x, y)$ for a $c$-Lipschitz
self-mapping ($c \ge 0$) on a pseudometric space. -/
theorem dist_iterate_le_pow_mul_of_dist_le_mul {X : Type*} [PseudoMetricSpace X] {c : ℝ}
    (hc₀ : 0 ≤ c) {T : X → X} (hT : ∀ x y, dist (T x) (T y) ≤ c * dist x y) (n : ℕ) (x y : X) :
    dist (T^[n] x) (T^[n] y) ≤ c ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (hT _ _).trans (mul_le_mul_of_nonneg_left ih hc₀)

/-- Least positive iterate order $p \ge 1$ satisfying $c^p \le 1/3$ for $c \in (0, 1)$, namely
$\lceil \ln 3 / (-\ln c) \rceil$. -/
noncomputable def minIterPowLeThird (c : ℝ) : ℕ :=
  Nat.ceil (Real.log 3 / (-Real.log c))

/-- Explicit definition of `minIterPowLeThird`. -/
lemma minIterPowLeThird_def (c : ℝ) :
    minIterPowLeThird c = Nat.ceil (Real.log 3 / (-Real.log c)) := by rfl

/-- Equivalence of `minIterPowLeThird c` with $\lceil \ln(1/3) / \ln c \rceil$. -/
lemma minIterPowLeThird_eq_ceil_log_one_third (c : ℝ) :
    minIterPowLeThird c = Nat.ceil (Real.log (1 / 3) / Real.log c) := by
  rw [minIterPowLeThird_def, one_div, Real.log_inv, div_neg, neg_div]

/-- For $c \in (0, 1)$, `minIterPowLeThird c` is at least $1$. -/
theorem one_le_minIterPowLeThird {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    1 ≤ minIterPowLeThird c := by
  rw [minIterPowLeThird_def]
  exact Nat.ceil_pos.mpr
    (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3)) (neg_pos.mpr (Real.log_neg hc₀ hc₁)))

/-- Exact threshold equivalence for $c \in (0, 1)$ and $p \ge 1$: `minIterPowLeThird c ≤ p` if
and only if $c^p \le 1/3$. -/
theorem minIterPowLeThird_le_iff {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) {p : ℕ} (hp : 1 ≤ p) :
    minIterPowLeThird c ≤ p ↔ c ^ p ≤ 1 / 3 := by
  have hneg : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc₀ hc₁)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hcp_pos : 0 < c ^ p := pow_pos hc₀ p
  rw [minIterPowLeThird_def, Nat.ceil_le, div_le_comm₀ hneg hp_pos, div_le_iff₀ hp_pos,
    ← Real.log_le_log_iff hcp_pos (by norm_num : (0 : ℝ) < 1 / 3), Real.log_pow, one_div,
    Real.log_inv]
  constructor <;> intro h <;> linarith

/-- The power $c^{\mathrm{minIterPowLeThird}(c)}$ is at most $1/3$ for $c \in (0, 1)$. -/
theorem pow_minIterPowLeThird_le_third {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    c ^ minIterPowLeThird c ≤ 1 / 3 :=
  (minIterPowLeThird_le_iff hc₀ hc₁ (one_le_minIterPowLeThird hc₀ hc₁)).mp le_rfl

/-- Least positive iterate order $p \ge 1$ satisfying $c^p < 1/3$ for $c \in (0, 1)$, namely
$\lfloor \ln 3 / (-\ln c) \rfloor + 1$. -/
noncomputable def minIterPowLtThird (c : ℝ) : ℕ := Nat.floor (Real.log 3 / (-Real.log c)) + 1

/-- Explicit definition of `minIterPowLtThird`. -/
lemma minIterPowLtThird_def (c : ℝ) :
    minIterPowLtThird c = Nat.floor (Real.log 3 / (-Real.log c)) + 1 := by rfl

/-- `minIterPowLtThird c` is at least $1$ for every $c \in \mathbb{R}$. -/
theorem one_le_minIterPowLtThird (c : ℝ) : 1 ≤ minIterPowLtThird c :=
  Nat.le_add_left 1 _

/-- Exact threshold equivalence for $c \in (0, 1)$ and $p \ge 1$: `minIterPowLtThird c ≤ p` if
and only if $c^p < 1/3$. -/
theorem minIterPowLtThird_le_iff {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) {p : ℕ} (hp : 1 ≤ p) :
    minIterPowLtThird c ≤ p ↔ c ^ p < 1 / 3 := by
  have hneg : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc₀ hc₁)
  have hcp_pos : 0 < c ^ p := pow_pos hc₀ p
  rw [minIterPowLtThird_def, Nat.add_one_le_iff, Nat.floor_lt' (Nat.ne_of_gt hp),
    div_lt_iff₀ hneg, ← Real.log_lt_log_iff hcp_pos (by norm_num : (0 : ℝ) < 1 / 3),
    Real.log_pow, one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

/-- The power $c^{\mathrm{minIterPowLtThird}(c)}$ is strictly less than $1/3$ for $c \in (0, 1)$. -/
theorem pow_minIterPowLtThird_lt_third {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    c ^ minIterPowLtThird c < 1 / 3 :=
  (minIterPowLtThird_le_iff hc₀ hc₁ (one_le_minIterPowLtThird c)).mp le_rfl

/-- Explicit eventual Singh–Chatterjea property of a $c$-Banach contraction ($0 < c < 1$) at the
sharp threshold order $p = \mathrm{minIterPowLtThird}(c)$. -/
theorem isSinghChatterjeaContraction_of_dist_le_mul_minIterPowLtThird {X : Type*}
    [PseudoMetricSpace X] {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) {T : X → X}
    (hT : ∀ x y, dist (T x) (T y) ≤ c * dist x y) :
    IsSinghChatterjeaContraction (minIterPowLtThird c)
      (c ^ minIterPowLtThird c / (1 - c ^ minIterPowLtThird c)) T :=
  IsSinghChatterjeaContraction.of_dist_le_mul (one_le_minIterPowLtThird c)
    (pow_nonneg hc₀.le _) (pow_minIterPowLtThird_lt_third hc₀ hc₁)
    (dist_iterate_le_pow_mul_of_dist_le_mul hc₀.le hT (minIterPowLtThird c))

/-- Every Banach $c$-contraction ($c \in [0, 1)$) on a pseudometric space is eventually a
Singh–Chatterjea contraction. -/
theorem exists_isSinghChatterjeaContraction_of_dist_le_mul {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) {T : X → X}
    (hT : ∀ x y, dist (T x) (T y) ≤ c * dist x y) :
    ∃ p b, IsSinghChatterjeaContraction p b T := by
  rcases eq_or_lt_of_le hc₀ with rfl | hc_pos
  · refine ⟨1, 0, ?_⟩
    simpa using IsSinghChatterjeaContraction.of_dist_le_mul (p := 1) le_rfl le_rfl (by norm_num)
      fun x y ↦ by simpa using hT x y
  · exact ⟨_, _, isSinghChatterjeaContraction_of_dist_le_mul_minIterPowLtThird hc_pos hc₁ hT⟩

/-- Every Banach $c$-contraction ($c \in [0, 1)$) on a pseudometric space is eventually a
Singh–Chatterjea contraction with strictly positive parameter $b \in (0, 1/2)$. -/
theorem exists_pos_isSinghChatterjeaContraction_of_dist_le_mul {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) {T : X → X}
    (hT : ∀ x y, dist (T x) (T y) ≤ c * dist x y) :
    ∃ p b, 0 < b ∧ b < 1 / 2 ∧ IsSinghChatterjeaContraction p b T := by
  rcases eq_or_lt_of_le hc₀ with rfl | hc_pos
  · refine ⟨1, 1 / 4, by norm_num, by norm_num, le_rfl, isChatterjeaContraction_iff.mpr
      ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩⟩
    have h0 := hT x y
    rw [zero_mul] at h0
    exact h0.trans (by positivity)
  · have hSC := isSinghChatterjeaContraction_of_dist_le_mul_minIterPowLtThird hc_pos hc₁ hT
    have hpow_pos : 0 < c ^ minIterPowLtThird c := pow_pos hc_pos _
    have hpow_lt : c ^ minIterPowLtThird c < 1 / 3 := pow_minIterPowLtThird_lt_third hc_pos hc₁
    have hlt := (isChatterjeaContraction_iff.mp hSC.isChatterjeaContraction).2.1
    exact ⟨_, _, div_pos hpow_pos (by linarith), hlt, hSC⟩

/-- Every Banach `ContractingWith` map on a metric space is eventually a Singh–Chatterjea
contraction. -/
theorem _root_.ContractingWith.exists_isSinghChatterjeaContraction {X : Type*} [MetricSpace X]
    {K : ℝ≥0} {T : X → X} (hT : ContractingWith K T) :
    ∃ p b, IsSinghChatterjeaContraction p b T :=
  exists_isSinghChatterjeaContraction_of_dist_le_mul K.coe_nonneg (NNReal.coe_lt_one.mpr hT.1)
    hT.dist_le_mul

end BanachEventualThresholds

section WitnessesAndSharpness

open Function
open scoped Topology NNReal

/-- Discontinuous point-spike map $T : \mathbb{R} \to \mathbb{R}$ sending $1 \mapsto 2$ and all
$x \ne 1$ to $0$, whose square $T^{[2]}$ is identically $0$. -/
noncomputable def singhChatterjeaSepMap (x : ℝ) : ℝ := if x = 1 then 2 else 0

/-- Explicit unfolding formula for `singhChatterjeaSepMap`. -/
lemma singhChatterjeaSepMap_def :
    singhChatterjeaSepMap = fun x : ℝ ↦ if x = 1 then 2 else 0 := by rfl

/-- Evaluation formula for `singhChatterjeaSepMap x`. -/
@[simp, grind =]
lemma singhChatterjeaSepMap_apply (x : ℝ) :
    singhChatterjeaSepMap x = if x = 1 then 2 else 0 := by rfl

/-- The second iterate of `singhChatterjeaSepMap` vanishes identically on $\mathbb{R}$. -/
@[simp]
lemma singhChatterjeaSepMap_iterate_two (x : ℝ) : singhChatterjeaSepMap^[2] x = 0 := by
  by_cases hx : x = 1 <;> simp [hx, iterate_succ_apply']

/-- `singhChatterjeaSepMap` is a Singh–Chatterjea contraction of order $2$ for any
$b \in [0, 1/2)$. -/
theorem isSinghChatterjeaContraction_singhChatterjeaSepMap {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1 / 2) :
    IsSinghChatterjeaContraction 2 b singhChatterjeaSepMap :=
  ⟨by norm_num, isChatterjeaContraction_iff.mpr
    ⟨hb₀, hb₁, fun x y ↦ by simp only [singhChatterjeaSepMap_iterate_two, dist_self]; positivity⟩⟩

/-- `singhChatterjeaSepMap` is a Singh contraction of order $2$ for any $a \in [0, 1/2)$. -/
theorem isSinghContraction_singhChatterjeaSepMap {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2) :
    FixedPoint.IsSinghContraction 2 a singhChatterjeaSepMap :=
  FixedPoint.isSinghContraction_iff.mpr
    ⟨by norm_num, ha₀, ha₁, fun x y ↦ by
      simp only [singhChatterjeaSepMap_iterate_two, dist_self]; positivity⟩

/-- `singhChatterjeaSepMap` is not continuous on $\mathbb{R}$. -/
theorem not_continuous_singhChatterjeaSepMap : ¬ Continuous singhChatterjeaSepMap :=
  not_continuous_of_right_seq_eq (x₀ := 1) (y := 0)
    (fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [singhChatterjeaSepMap_apply]; split_ifs <;> [linarith; rfl])
    (by norm_num [singhChatterjeaSepMap_apply])

/-- `singhChatterjeaSepMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_singhChatterjeaSepMap (K : ℝ≥0) :
    ¬ ContractingWith K singhChatterjeaSepMap :=
  fun hK ↦ not_continuous_singhChatterjeaSepMap hK.2.continuous

/-- `singhChatterjeaSepMap` is not a Kannan contraction for any parameter $a$. -/
theorem not_isKannanContraction_singhChatterjeaSepMap (a : ℝ) :
    ¬ IsKannanContraction a singhChatterjeaSepMap := fun h ↦ by
  have hle := (isKannanContraction_iff.mp h).2.2 1 0
  norm_num [singhChatterjeaSepMap_apply, Real.dist_eq] at hle
  linarith [(isKannanContraction_iff.mp h).2.1]

/-- `singhChatterjeaSepMap` is not a Chatterjea contraction for any parameter $b$. -/
theorem not_isChatterjeaContraction_singhChatterjeaSepMap (b : ℝ) :
    ¬ IsChatterjeaContraction b singhChatterjeaSepMap := fun h ↦ by
  have hle := (isChatterjeaContraction_iff.mp h).2.2 1 2
  norm_num [singhChatterjeaSepMap_apply, Real.dist_eq] at hle
  linarith [(isChatterjeaContraction_iff.mp h).2.1]

/-- Continuous piecewise-linear map $T : \mathbb{R} \to \mathbb{R}$ defined by $T(x) = 1 - x$ for
$x \le 1/2$ and $T(x) = 1/2$ for $x > 1/2$, satisfying $T^{[2]} \equiv 1/2$. -/
noncomputable def singhChatterjeaNonBanachMap (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 1 - x else 1 / 2

/-- Explicit unfolding formula for `singhChatterjeaNonBanachMap`. -/
lemma singhChatterjeaNonBanachMap_def :
    singhChatterjeaNonBanachMap = fun x : ℝ ↦ if x ≤ 1 / 2 then 1 - x else 1 / 2 := by rfl

/-- Evaluation formula for `singhChatterjeaNonBanachMap x`. -/
@[simp, grind =]
lemma singhChatterjeaNonBanachMap_apply (x : ℝ) :
    singhChatterjeaNonBanachMap x = if x ≤ 1 / 2 then 1 - x else 1 / 2 := by rfl

/-- `singhChatterjeaNonBanachMap` is continuous on $\mathbb{R}$. -/
theorem continuous_singhChatterjeaNonBanachMap : Continuous singhChatterjeaNonBanachMap := by
  rw [show singhChatterjeaNonBanachMap = fun x : ℝ ↦ max (1 / 2) (1 - x) from
    funext fun x ↦ by rw [singhChatterjeaNonBanachMap_apply, max_def]; split_ifs <;> linarith]
  exact continuous_const.max (continuous_const.sub continuous_id)

/-- The second iterate of `singhChatterjeaNonBanachMap` equals $1/2$ identically on
$\mathbb{R}$. -/
@[simp]
lemma singhChatterjeaNonBanachMap_iterate_two (x : ℝ) :
    singhChatterjeaNonBanachMap^[2] x = 1 / 2 := by
  simp only [iterate_succ_apply', iterate_zero_apply, singhChatterjeaNonBanachMap_apply]
  split_ifs <;> linarith

/-- `singhChatterjeaNonBanachMap` is a Singh–Chatterjea contraction of order $2$ for any
$b \in [0, 1/2)$. -/
theorem isSinghChatterjeaContraction_singhChatterjeaNonBanachMap {b : ℝ} (hb₀ : 0 ≤ b)
    (hb₁ : b < 1 / 2) : IsSinghChatterjeaContraction 2 b singhChatterjeaNonBanachMap :=
  ⟨by norm_num, isChatterjeaContraction_iff.mpr
    ⟨hb₀, hb₁, fun x y ↦ by
      simp only [singhChatterjeaNonBanachMap_iterate_two, dist_self]; positivity⟩⟩

/-- `singhChatterjeaNonBanachMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_singhChatterjeaNonBanachMap (K : ℝ≥0) :
    ¬ ContractingWith K singhChatterjeaNonBanachMap := fun hK ↦ by
  have hle := hK.dist_le_mul 0 (1 / 2)
  norm_num [singhChatterjeaNonBanachMap_apply, Real.dist_eq] at hle
  exact absurd hle (not_le_of_gt hK.1)

/-- `singhChatterjeaNonBanachMap` is not a Kannan contraction for any parameter $a$. -/
theorem not_isKannanContraction_singhChatterjeaNonBanachMap (a : ℝ) :
    ¬ IsKannanContraction a singhChatterjeaNonBanachMap := fun h ↦ by
  have hle := (isKannanContraction_iff.mp h).2.2 0 (1 / 2)
  norm_num [singhChatterjeaNonBanachMap_apply, Real.dist_eq] at hle
  linarith [(isKannanContraction_iff.mp h).2.1]

/-- `singhChatterjeaNonBanachMap` is not a Chatterjea contraction for any parameter $b$. -/
theorem not_isChatterjeaContraction_singhChatterjeaNonBanachMap (b : ℝ) :
    ¬ IsChatterjeaContraction b singhChatterjeaNonBanachMap := fun h ↦ by
  have hle := (isChatterjeaContraction_iff.mp h).2.2 0 (1 / 2)
  norm_num [singhChatterjeaNonBanachMap_apply, Real.dist_eq] at hle
  linarith [(isChatterjeaContraction_iff.mp h).2.1]

/-- Non-vacuity witness: discontinuous Singh–Chatterjea contraction on $\mathbb{R}$ that is
neither a Banach, Kannan, nor Chatterjea contraction. -/
theorem exists_nontrivial_isSinghChatterjeaContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] T ∧
        (∀ a, ¬ @IsKannanContraction X m.toPseudoMetricSpace a T) ∧
        (∀ b, ¬ @IsChatterjeaContraction X m.toPseudoMetricSpace b T) ∧
        @IsSinghChatterjeaContraction X m.toPseudoMetricSpace 2 0 T :=
  ⟨ℝ, inferInstance, singhChatterjeaSepMap, inferInstance, inferInstance,
    not_continuous_singhChatterjeaSepMap, not_isKannanContraction_singhChatterjeaSepMap,
    not_isChatterjeaContraction_singhChatterjeaSepMap,
    isSinghChatterjeaContraction_singhChatterjeaSepMap le_rfl (by norm_num)⟩

/-- The identity map on $\mathbb{R}$ is not a Singh–Chatterjea contraction for any order $p$ and
parameter $b$. -/
theorem not_isSinghChatterjeaContraction_id (p : ℕ) (b : ℝ) :
    ¬ IsSinghChatterjeaContraction p b (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ failing `IsSinghChatterjeaContraction`
for all $(p, b)$. -/
theorem exists_not_isSinghChatterjeaContraction :
    ∃ T : ℝ → ℝ, ∀ p b, ¬ IsSinghChatterjeaContraction p b T :=
  ⟨id, not_isSinghChatterjeaContraction_id⟩

/-- Sharpness of $c < 1/3$ in `IsChatterjeaContraction.of_dist_le_mul`: the $1/3$-Banach
contraction $x \mapsto -(1/3) x$ on $\mathbb{R}$ fails `IsChatterjeaContraction b` for every
$b \in \mathbb{R}$. -/
theorem not_isChatterjeaContraction_neg_third_mul (b : ℝ) :
    ¬ IsChatterjeaContraction b (fun x : ℝ ↦ -(1 / 3) * x) := fun h ↦ by
  have hle := (isChatterjeaContraction_iff.mp h).2.2 1 (-1)
  norm_num [Real.dist_eq] at hle
  linarith [(isChatterjeaContraction_iff.mp h).2.1]

/-- Sharpness of the parameter $\frac{c}{1 - c}$: for $0 < c < 1/3$, the $c$-Banach contraction
$x \mapsto -c x$ on $\mathbb{R}$ fails `IsChatterjeaContraction c` with the same constant $c$. -/
theorem neg_mul_fails_chatterjea_same_const {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1 / 3) :
    ¬ IsChatterjeaContraction c (fun x : ℝ ↦ -c * x) := by
  intro h
  have hle := (isChatterjeaContraction_iff.mp h).2.2 1 (-1)
  simp only [Real.dist_eq] at hle
  rw [show -c * 1 - -c * -1 = -(2 * c) by ring, abs_neg, abs_of_pos (by linarith),
    show (1 : ℝ) - -c * -1 = 1 - c by ring, show (-1 : ℝ) - -c * 1 = -(1 - c) by ring,
    abs_neg, abs_of_pos (by linarith)] at hle
  nlinarith

/-- Signed cyclic shift on $\mathbb{R}^p$ ($p \ge 1$) with scaling factor $c$, sending index $0$
to $-c \, v_{p-1}$ and index $i > 0$ to $c \, v_{i-1}$. -/
def cyclicNegCycleMap (p : ℕ) (hp : 1 ≤ p) (c : ℝ) (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦
    if i.val = 0 then -c * v ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩
    else c * v ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩

/-- Explicit definition of `cyclicNegCycleMap`. -/
lemma cyclicNegCycleMap_def (p : ℕ) (hp : 1 ≤ p) (c : ℝ) :
    cyclicNegCycleMap p hp c = fun v i ↦
      if i.val = 0 then -c * v ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩
      else c * v ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ := by
  rfl

/-- Coordinate evaluation formula for `cyclicNegCycleMap p hp c v i`. -/
@[simp, grind =]
lemma cyclicNegCycleMap_apply (p : ℕ) (hp : 1 ≤ p) (c : ℝ) (v : Fin p → ℝ) (i : Fin p) :
    cyclicNegCycleMap p hp c v i =
      if i.val = 0 then -c * v ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩
      else c * v ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ := by
  rfl

/-- The signed cyclic shift `cyclicNegCycleMap p hp c` satisfies the $\ell^\infty$ Lipschitz
estimate $d(S_{p, c}(u), S_{p, c}(v)) \le |c| \, d(u, v)$ for all $c \in \mathbb{R}$. -/
theorem dist_cyclicNegCycleMap_le {p : ℕ} (hp : 1 ≤ p) (c : ℝ) (u v : Fin p → ℝ) :
    dist (cyclicNegCycleMap p hp c u) (cyclicNegCycleMap p hp c v) ≤ |c| * dist u v := by
  rw [dist_pi_le_iff (mul_nonneg (abs_nonneg c) dist_nonneg)]
  intro i
  rw [cyclicNegCycleMap_apply, cyclicNegCycleMap_apply]
  split_ifs
  · rw [Real.dist_eq, show -c * u _ - -c * v _ = -c * (u _ - v _) by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using dist_le_pi_dist u v _)
      (abs_nonneg c)
  · rw [Real.dist_eq, show c * u _ - c * v _ = c * (u _ - v _) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using dist_le_pi_dist u v _)
      (abs_nonneg c)

/-- The signed cyclic shift `cyclicNegCycleMap p hp c` is $|c|$-Lipschitz on $\mathbb{R}^p$ for
every $c \in \mathbb{R}$. -/
theorem lipschitzWith_cyclicNegCycleMap {p : ℕ} (hp : 1 ≤ p) (c : ℝ) :
    LipschitzWith ‖c‖₊ (cyclicNegCycleMap p hp c) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [coe_nnNorm, Real.norm_eq_abs] using dist_cyclicNegCycleMap_le hp c u v

private lemma cyclicNegCycleMap_zero (p : ℕ) (hp : 1 ≤ p) (c : ℝ) :
    cyclicNegCycleMap p hp c 0 = 0 := by
  ext i; rw [cyclicNegCycleMap_apply]; split_ifs <;> simp

private lemma cyclicNegCycleMap_iterate_aux (p : ℕ) (hp : 1 ≤ p) (c : ℝ) (k : ℕ) (hk : k ≤ p)
    (v : Fin p → ℝ) (i : Fin p) :
    (cyclicNegCycleMap p hp c)^[k] v i =
      if hlt : i.val < k then -(c ^ k) * v ⟨i.val + p - k, by omega⟩
      else c ^ k * v ⟨i.val - k, by omega⟩ := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', cyclicNegCycleMap_apply]
    split_ifs with hi0 hlt
    · rw [ih (by omega) ⟨p - 1, _⟩]
      split_ifs with hlt2
      · exfalso; dsimp only at hlt2; omega
      · rw [show (⟨p - 1 - k, by omega⟩ : Fin p) = ⟨i.val + p - (k + 1), by omega⟩ by
          ext; dsimp; omega, pow_succ']; ring
    · exfalso; omega
    · rw [ih (by omega) ⟨i.val - 1, _⟩]
      split_ifs with hlt2
      · rw [show (⟨i.val - 1 + p - k, by omega⟩ : Fin p) = ⟨i.val + p - (k + 1), by omega⟩ by
          ext; dsimp; omega, pow_succ']; ring
      · exfalso; dsimp only at hlt2; omega
    · rw [ih (by omega) ⟨i.val - 1, _⟩]
      split_ifs with hlt2
      · exfalso; dsimp only at hlt2; omega
      · rw [show (⟨i.val - 1 - k, by omega⟩ : Fin p) = ⟨i.val - (k + 1), by omega⟩ by
          ext; dsimp; omega, pow_succ']; ring

/-- The $p$-th iterate of `cyclicNegCycleMap p hp c` acts on $\mathbb{R}^p$ by scalar
multiplication by $-c^p$. -/
theorem cyclicNegCycleMap_iterate_eq (p : ℕ) (hp : 1 ≤ p) (c : ℝ) (v : Fin p → ℝ) (i : Fin p) :
    (cyclicNegCycleMap p hp c)^[p] v i = -(c ^ p) * v i := by
  have haux := cyclicNegCycleMap_iterate_aux p hp c p le_rfl v i
  split_ifs at haux with hlt
  · rwa [show (⟨i.val + p - p, by omega⟩ : Fin p) = i by ext; dsimp; omega] at haux
  · exact absurd i.isLt hlt

private lemma iterate_pi_apply {ι : Type*} {α : ι → Type*} (f : ∀ i, α i → α i) (n : ℕ)
    (x : ∀ i, α i) (i : ι) : ((fun y j ↦ f j (y j))^[n] x) i = (f i)^[n] (x i) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply', ih]

/-- Sharpness of `minIterPowLtThird c`: for any $c \in (0, 1)$ and $m \ge 1$ with
$1/3 \le c^m$, there exists a `Nontrivial` complete metric space and a $c$-Banach contraction
that fails `IsSinghChatterjeaContraction p b` for every $1 \le p \le m$ and every
$b \in \mathbb{R}$. -/
theorem exists_banach_not_isSinghChatterjeaContraction_le {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    {m : ℕ} (hm : 1 ≤ m) (hpow : 1 / 3 ≤ c ^ m) :
    ∃ T : (∀ k : Fin m, Fin (k.val + 1) → ℝ) → (∀ k : Fin m, Fin (k.val + 1) → ℝ),
      Nontrivial (∀ k : Fin m, Fin (k.val + 1) → ℝ) ∧
      CompleteSpace (∀ k : Fin m, Fin (k.val + 1) → ℝ) ∧
      ContractingWith ⟨c, hc₀.le⟩ T ∧
      (∀ x y, dist (T x) (T y) ≤ c * dist x y) ∧
      ∀ p, 1 ≤ p → p ≤ m → ∀ b, ¬ IsSinghChatterjeaContraction p b T := by
  let X := ∀ k : Fin m, Fin (k.val + 1) → ℝ
  let T : X → X := fun x k ↦ cyclicNegCycleMap (k.val + 1) (Nat.succ_pos k.val) c (x k)
  have hnt : Nontrivial X := ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ by
    have h0 := congr_fun (congr_fun h ⟨0, hm⟩) ⟨0, Nat.succ_pos 0⟩
    norm_num at h0⟩
  have hlip : ∀ x y : X, dist (T x) (T y) ≤ c * dist x y := fun x y ↦
    (dist_pi_le_iff (mul_nonneg hc₀.le dist_nonneg)).mpr fun k ↦ by
      have hk := dist_cyclicNegCycleMap_le (Nat.succ_pos k.val) c (x k) (y k)
      rw [abs_of_pos hc₀] at hk
      exact hk.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y k) hc₀.le)
  refine ⟨T, hnt, inferInstance, ⟨by exact_mod_cast hc₁, LipschitzWith.of_dist_le_mul hlip⟩,
    hlip, fun p hp1 hpm b hSC ↦ ?_⟩
  let k₀ : Fin m := ⟨p - 1, by omega⟩
  have hq : k₀.val + 1 = p := Nat.sub_add_cancel hp1
  rw [← hq] at hSC
  have hCh := hSC.isChatterjeaContraction
  have hblt : b < 1 / 2 := (isChatterjeaContraction_iff.mp hCh).2.1
  have hb_nonneg : 0 ≤ b := (isChatterjeaContraction_iff.mp hCh).1
  let x₀ : X := fun k ↦ if k = k₀ then (fun _ ↦ 1) else 0
  let y₀ : X := fun k ↦ if k = k₀ then (fun _ ↦ -1) else 0
  have hzero : ∀ (k : Fin m) (n : ℕ), (cyclicNegCycleMap (k.val + 1) (Nat.succ_pos k.val) c)^[n] 0 =
      0 := fun k n ↦ by
    induction n with
    | zero => rfl
    | succ r ih => rw [iterate_succ_apply', ih, cyclicNegCycleMap_zero]
  have hx_k0 : (T^[k₀.val + 1] x₀) k₀ = fun _ ↦ -(c ^ (k₀.val + 1)) := by
    ext i; rw [iterate_pi_apply, cyclicNegCycleMap_iterate_eq]; simp [x₀]
  have hy_k0 : (T^[k₀.val + 1] y₀) k₀ = fun _ ↦ c ^ (k₀.val + 1) := by
    ext i; rw [iterate_pi_apply, cyclicNegCycleMap_iterate_eq]; simp [y₀]
  have hxy_other : ∀ k : Fin m, k ≠ k₀ →
      (T^[k₀.val + 1] x₀) k = 0 ∧ (T^[k₀.val + 1] y₀) k = 0 := fun k hk ↦ by
    rw [iterate_pi_apply, iterate_pi_apply]; simp [x₀, y₀, hk, hzero]
  have hcq_lt : c ^ (k₀.val + 1) < 1 := pow_lt_one₀ hc₀.le hc₁ (Nat.succ_ne_zero k₀.val)
  have hcq_ge : 1 / 3 ≤ c ^ (k₀.val + 1) :=
    hpow.trans (pow_le_pow_of_le_one hc₀.le hc₁.le (hq ▸ hpm))
  have hdist_lhs : 2 * c ^ (k₀.val + 1) ≤ dist (T^[k₀.val + 1] x₀) (T^[k₀.val + 1] y₀) := by
    have hi := dist_le_pi_dist ((T^[k₀.val + 1] x₀) k₀) ((T^[k₀.val + 1] y₀) k₀)
      ⟨0, Nat.succ_pos k₀.val⟩
    rw [hx_k0, hy_k0, Real.dist_eq, show -(c ^ (k₀.val + 1)) - c ^ (k₀.val + 1) =
      -(2 * c ^ (k₀.val + 1)) by ring, abs_neg, abs_of_nonneg (by positivity)] at hi
    calc 2 * c ^ (k₀.val + 1) ≤ dist ((T^[k₀.val + 1] x₀) k₀) ((T^[k₀.val + 1] y₀) k₀) := by
          rw [hx_k0, hy_k0]; exact hi
      _ ≤ dist (T^[k₀.val + 1] x₀) (T^[k₀.val + 1] y₀) := dist_le_pi_dist _ _ k₀
  have hdist_xy : dist x₀ (T^[k₀.val + 1] y₀) ≤ 1 - c ^ (k₀.val + 1) :=
    (dist_pi_le_iff (by linarith)).mpr fun k ↦ by
      by_cases hk : k = k₀
      · subst hk; rw [dist_pi_le_iff (by linarith)]
        intro i; rw [hy_k0, Real.dist_eq]; simp [x₀, abs_of_nonneg (by linarith : 0 ≤ 1 - c ^ _)]
      · rw [(hxy_other k hk).2]; simp [x₀, hk, show (0 : ℝ) ≤ 1 - c ^ (k₀.val + 1) by linarith]
  have hdist_yx : dist y₀ (T^[k₀.val + 1] x₀) ≤ 1 - c ^ (k₀.val + 1) :=
    (dist_pi_le_iff (by linarith)).mpr fun k ↦ by
      by_cases hk : k = k₀
      · subst hk; rw [dist_pi_le_iff (by linarith)]
        intro i; rw [hx_k0, Real.dist_eq, show y₀ k₀ i = -1 by simp [y₀],
          show (-1 : ℝ) - -(c ^ (k₀.val + 1)) = -(1 - c ^ (k₀.val + 1)) by ring, abs_neg,
          abs_of_nonneg (by linarith : 0 ≤ 1 - c ^ (k₀.val + 1))]
      · rw [(hxy_other k hk).1]; simp [y₀, hk, show (0 : ℝ) ≤ 1 - c ^ (k₀.val + 1) by linarith]
  have hmain := (isChatterjeaContraction_iff.mp hCh).2.2 x₀ y₀
  have hmul : b * (dist x₀ (T^[k₀.val + 1] y₀) + dist y₀ (T^[k₀.val + 1] x₀)) <
      1 - c ^ (k₀.val + 1) := by nlinarith
  linarith

end WitnessesAndSharpness
