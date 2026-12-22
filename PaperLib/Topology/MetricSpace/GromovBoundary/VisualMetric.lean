module

public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import PaperLib.Topology.MetricSpace.GromovBoundary.FloydMetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Visual Metrics and Frink Metrization on the Gromov Boundary

This module develops visual metrics on the sequential Gromov boundary $\partial_\infty X$ of a
Gromov hyperbolic pseudometric space $(X, d)$ with basepoint $o \in X$, reusing
`Metric.GromovBoundary`, `Metric.boundaryGromovProduct`, and `Metric.expNegMulENNReal`.

For a nonnegative premetric $\rho: \alpha \to \alpha \to \mathbb{R}$, the chain-infimum distance
`Metric.chainInfDist` satisfies:
1. **Ultrametric equality ($K = 1$)**: `chainInfDist ρ x y = ρ x y` when
   $\rho(x, z) \le \max(\rho(x, y), \rho(y, z))$.
2. **Frink's metrization lemma ($K = 2$)**: $\frac{1}{4}\rho(x, y) \le
   \mathrm{chainInfDist}\,\rho\,x\,y$ whenever $\rho(x, z) \le 2 \max(\rho(x, y), \rho(y, z))$,
   proved via the sharp telescoping weighted-sum inequality
   $\rho(c_0, c_k) \le 2 e_0 + 4 \sum_{i=1}^{k-2} e_i + 2 e_{k-1}$.

Specializing to `Metric.visualPremetric o a ξ η:= expNegMulENNReal a (boundaryGromovProduct o ξ η)`
yields `Metric.visualDist o a`. Whenever $X$ is $\delta$-hyperbolic and $a > 0$ satisfies
$2 a \delta \le \log 2$, `visualDist o a` is a $(1/4, 1)$ $a$-visual metric (and an exact $(1, 1)$
metric when $\delta = 0$). Every $a$-visual metric induces the exact topology
`instTopologicalSpaceGromovBoundary`, yields a bounded complete `MetricSpace (GromovBoundary o)`
via `MetricSpace.ofDistTopology` (zero topology diamond), is bi-Lipschitz equivalent to other
$a$-visual metrics, is Hölder/snowflake equivalent with exponent $a_2 / a_1$ to $a_2$-visual
metrics, and is invariant under basepoint change. Hence `GromovBoundary o` is always completely
metrizable (`IsCompletelyMetrizableSpace`, `MetrizableSpace`), and compact (`CompactSpace`)
whenever $X$ is proper and roughly star-geodesic from $o$.

## Main declarations

- `Metric.expNegMulENNReal_add_ofReal`, `Metric.expNegMulENNReal_min`,
  `Metric.expNegMulENNReal_rpow`, `Metric.tendsto_expNegMulENNReal_iff`: algebraic and convergence
  extensions of `Metric.expNegMulENNReal`.
- `Metric.chainLength`, `Metric.chainSet`, `Metric.chainInfDist`,
  `Metric.chainInfDist_eq_of_ultrametric`, `Metric.quarter_mul_le_chainLength`,
  `Metric.quarter_mul_le_chainInfDist`: abstract chain-infimum metrization and Frink's lemma.
- `Metric.visualPremetric`, `Metric.visualDist`: visual premetric $e^{-a(\xi \mid \eta)_o}$ and
  canonical chain-infimum visual distance on `Metric.GromovBoundary o`.
- `Metric.IsVisualMetricWith`, `Metric.IsVisualMetric`, `Metric.metricSpaceOfVisualDist`:
  visual metric predicates, topology agreement, and homeomorphism pullback.
- `Metric.IsVisualMetricWith.biLipschitz_le`, `Metric.IsVisualMetric.exists_biLipschitz`,
  `Metric.IsVisualMetricWith.snowflake_le`, `Metric.IsVisualMetric.exists_snowflake`:
  bi-Lipschitz and Hölder/snowflake equivalences.
- `Metric.gromovBoundaryChangeBasepoint`, `Metric.IsVisualMetricWith.changeBasepoint`,
  `Metric.isVisualMetric_changeBasepoint_iff`: basepoint-change homeomorphism and invariance.
- `Metric.IsVisualMetricWith.completeSpace`, `Metric.instIsCompletelyMetrizableSpaceGromovBoundary`,
  `Metric.instMetrizableSpaceGromovBoundary`, `Metric.compactSpace_gromovBoundary`,
  `Metric.instCompactSpaceGromovBoundary`: completeness, metrizability, and compactness.
- `Metric.posInfReal`, `Metric.negInfReal`, `Metric.visualDist_posInfReal_negInfReal`,
  `Metric.isVisualMetricWith_visualDist_real`, `Metric.not_isVisualMetric_zero_real`,
  `Metric.exists_metricSpace_bool_isVisualMetric_zero`: positive, negative, and contrast witnesses.

## Source correspondence

- `Metric.chainLength`, `Metric.chainSet`,
  `Metric.chainInfDist`, `Metric.visualPremetric`, `Metric.visualDist`,
  `Metric.IsVisualMetricWith`, `Metric.IsVisualMetric`, `Metric.gromovBoundaryChangeBasepoint`,
  `Metric.instIsCompletelyMetrizableSpaceGromovBoundary`,
  `Metric.instMetrizableSpaceGromovBoundary`, `Metric.compactSpace_gromovBoundary`,
  `Metric.instCompactSpaceGromovBoundary`.
- `Metric.visualPremetric`, `Metric.visualPremetric_def`,
  `Metric.IsVisualMetricWith`, `Metric.isVisualMetricWith_def`, `Metric.isVisualMetricWith_iff`,
  `Metric.IsVisualMetric`, `Metric.isVisualMetric_def`, `Metric.isVisualMetric_iff`,
  `Metric.isVisualMetric_iff_exists_ge_one`, `Metric.isVisualMetric_iff_exists_gt_one`,
  `Metric.IsVisualMetricWith.tendsto_iff`, `Metric.IsVisualMetricWith.isOpen_iff`,
  `Metric.IsVisualMetricWith.toMetricSpace`,
  `Metric.IsVisualMetricWith.topologicalSpace_eq_of_metricSpace`,
  `Metric.IsVisualMetricWith.biLipschitz_le`, `Metric.IsVisualMetric.exists_biLipschitz`,
  `Metric.IsVisualMetricWith.snowflake_le`, `Metric.IsVisualMetric.exists_snowflake`,
  `Metric.IsVisualMetricWith.changeBasepoint`, `Metric.isVisualMetric_changeBasepoint_iff`.
- `Metric.chainInfDist_eq_of_ultrametric`,
  `Metric.quarter_mul_le_chainLength`, `Metric.quarter_mul_le_chainInfDist`,
  `Metric.visualPremetric_quasi_ultrametric`, `Metric.quarter_mul_visualPremetric_le_visualDist`,
  `Metric.visualDist_eq_visualPremetric_of_zero`, `Metric.isVisualMetricWith_visualDist`,
  `Metric.isVisualMetricWith_visualDist_of_zero`, `Metric.exists_visualParam_visualDist`,
  `Metric.exists_visualMetric`, `Metric.metricSpaceOfVisualDist`,
  `Metric.IsVisualMetricWith.completeSpace`, `Metric.visualDist_posInfReal_negInfReal`,
  `Metric.isVisualMetricWith_visualDist_real`, `Metric.not_isVisualMetric_zero_real`,
  `Metric.exists_metricSpace_bool_isVisualMetric_zero`.
-/

@[expose] public section

open Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Metric

/-! ### Algebraic and convergence extensions of `expNegMulENNReal` -/

section ExpNegMulENNRealExt

/-- Translating $t$ by `ENNReal.ofReal r` ($r \ge 0$) scales `expNegMulENNReal` by $e^{-ar}$. -/
theorem expNegMulENNReal_add_ofReal (a : ℝ) (t : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    expNegMulENNReal a (t + ENNReal.ofReal r) = Real.exp (-a * r) * expNegMulENNReal a t := by
  by_cases ht : t = ⊤
  · simp [ht]
  · have hsum : t + ENNReal.ofReal r ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ht, ENNReal.ofReal_ne_top⟩
    rw [expNegMulENNReal_eq_exp_of_ne_top a hsum, expNegMulENNReal_eq_exp_of_ne_top a ht,
      ENNReal.toReal_add ht ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr, ← Real.exp_add]
    congr 1; ring

/-- For $a \ge 0$, `Metric.expNegMulENNReal a` maps `min` to `max`. -/
theorem expNegMulENNReal_min {a : ℝ} (ha : 0 ≤ a) (s t : ℝ≥0∞) :
    expNegMulENNReal a (min s t) = max (expNegMulENNReal a s) (expNegMulENNReal a t) := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_left (expNegMulENNReal_anti ha hst)]
  · rw [min_eq_right hts, max_eq_right (expNegMulENNReal_anti ha hts)]

/-- Raising `Metric.expNegMulENNReal a t` to $p > 0$ multiplies the decay parameter by $p$. -/
theorem expNegMulENNReal_rpow (a : ℝ) {p : ℝ} (hp : 0 < p) (t : ℝ≥0∞) :
    (expNegMulENNReal a t) ^ p = expNegMulENNReal (a * p) t := by
  by_cases ht : t = ⊤
  · rw [ht, expNegMulENNReal_top, expNegMulENNReal_top, Real.zero_rpow hp.ne']
  · rw [expNegMulENNReal_eq_exp_of_ne_top a ht, expNegMulENNReal_eq_exp_of_ne_top (a * p) ht,
      ← Real.exp_mul]
    congr 1; ring

/-- Parameter-change power identity for `Metric.expNegMulENNReal` when $a_1, a_2 > 0$. -/
theorem expNegMulENNReal_rpow_div {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (t : ℝ≥0∞) :
    (expNegMulENNReal a₁ t) ^ (a₂ / a₁) = expNegMulENNReal a₂ t := by
  rw [expNegMulENNReal_rpow a₁ (div_pos ha₂ ha₁) t, mul_div_cancel₀ _ ha₁.ne']

/-- For $a > 0$, `expNegMulENNReal a (f i) → 0` along a filter if and only if `f i → ⊤`. -/
theorem tendsto_expNegMulENNReal_iff {ι : Type*} {l : Filter ι} {a : ℝ} (ha : 0 < a)
    {f : ι → ℝ≥0∞} :
    Tendsto (fun i ↦ expNegMulENNReal a (f i)) l (𝓝 0) ↔ Tendsto f l (𝓝 ⊤) := by
  refine ⟨fun h ↦ ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_,
    fun h ↦ (tendsto_expNegMulENNReal_top ha).comp h⟩
  filter_upwards [Metric.tendsto_nhds.mp h _ (Real.exp_pos (-a * (r : ℝ)))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (expNegMulENNReal_nonneg a (f i))] at hi
  exact by_contra fun hle ↦ hi.not_ge
    (expNegMulENNReal_coe a r ▸ expNegMulENNReal_anti ha.le (le_of_not_gt hle))

end ExpNegMulENNRealExt

/-! ### Abstract chain-infimum metrization and Frink's lemma -/

section ChainInfDist

variable {α : Type*}

/-- Sum of premetric step weights along a finite chain $c_0, c_1, \dots, c_k$. -/
def chainLength (ρ : α → α → ℝ) (k : ℕ) (c : ℕ → α) : ℝ :=
  ∑ i ∈ Finset.range k, ρ (c i) (c (i + 1))

/-- Equational unfolding of `Metric.chainLength`. -/
theorem chainLength_def (ρ : α → α → ℝ) (k : ℕ) (c : ℕ → α) :
    chainLength ρ k c = ∑ i ∈ Finset.range k, ρ (c i) (c (i + 1)) := rfl

@[simp, grind =] lemma chainLength_zero (ρ : α → α → ℝ) (c : ℕ → α) :
    chainLength ρ 0 c = 0 := by simp [chainLength]

@[simp, grind =] lemma chainLength_one (ρ : α → α → ℝ) (c : ℕ → α) :
    chainLength ρ 1 c = ρ (c 0) (c 1) := by simp [chainLength]

lemma chainLength_succ (ρ : α → α → ℝ) (k : ℕ) (c : ℕ → α) :
    chainLength ρ (k + 1) c = chainLength ρ k c + ρ (c k) (c (k + 1)) :=
  Finset.sum_range_succ _ k

lemma chainLength_nonneg {ρ : α → α → ℝ} (hρ : ∀ x y, 0 ≤ ρ x y) (k : ℕ) (c : ℕ → α) :
    0 ≤ chainLength ρ k c := Finset.sum_nonneg fun i _ ↦ hρ (c i) (c (i + 1))

/-- Reversing a finite chain preserves `Metric.chainLength` when $\rho$ is symmetric. -/
theorem chainLength_reverse {ρ : α → α → ℝ} (hcomm : ∀ x y, ρ x y = ρ y x) (k : ℕ) (c : ℕ → α) :
    chainLength ρ k (fun i ↦ c (k - i)) = chainLength ρ k c := by
  rw [chainLength, chainLength]
  have hsum : ∑ i ∈ Finset.range k, ρ (c (k - i)) (c (k - (i + 1))) =
      ∑ i ∈ Finset.range k, ρ (c (k - 1 - i)) (c (k - 1 - i + 1)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hik : i < k := Finset.mem_range.mp hi
      rw [hcomm, show k - (i + 1) = k - 1 - i by omega, show k - i = k - 1 - i + 1 by omega]
  rw [hsum]; exact Finset.sum_range_reflect (fun j ↦ ρ (c j) (c (j + 1))) k

/-- Concatenating two matching chains adds their `Metric.chainLength` values. -/
theorem chainLength_append (ρ : α → α → ℝ) {k₁ k₂ : ℕ} {c₁ c₂ : ℕ → α} (h : c₁ k₁ = c₂ 0) :
    chainLength ρ (k₁ + k₂) (fun i ↦ if i ≤ k₁ then c₁ i else c₂ (i - k₁)) =
      chainLength ρ k₁ c₁ + chainLength ρ k₂ c₂ := by
  rw [chainLength, Finset.sum_range_add]; congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k₁ := Finset.mem_range.mp hi
    simp only [hik.le, show i + 1 ≤ k₁ from hik, ↓reduceIte]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgt : ¬ k₁ + i + 1 ≤ k₁ := by omega
    by_cases hi0 : i = 0
    · subst hi0; simp only [Nat.add_zero, le_refl, ↓reduceIte, hgt, Nat.add_sub_cancel_left, h]
    · simp only [show ¬ k₁ + i ≤ k₁ by omega, hgt, ↓reduceIte,
        show k₁ + i - k₁ = i by omega, show k₁ + i + 1 - k₁ = i + 1 by omega]

/-- Set of `Metric.chainLength` values of all finite chains from $x$ to $y$. -/
def chainSet (ρ : α → α → ℝ) (x y : α) : Set ℝ :=
  { r : ℝ | ∃ (k : ℕ) (c : ℕ → α), c 0 = x ∧ c k = y ∧ r = chainLength ρ k c }

/-- Equational unfolding of `Metric.chainSet`. -/
theorem chainSet_def (ρ : α → α → ℝ) (x y : α) :
    chainSet ρ x y =
      { r : ℝ | ∃ (k : ℕ) (c : ℕ → α), c 0 = x ∧ c k = y ∧ r = chainLength ρ k c } := rfl

@[simp, grind =] lemma mem_chainSet_iff (ρ : α → α → ℝ) (x y : α) (r : ℝ) :
    r ∈ chainSet ρ x y ↔
      ∃ (k : ℕ) (c : ℕ → α), c 0 = x ∧ c k = y ∧ r = chainLength ρ k c := Iff.rfl

lemma nonempty_chainSet (ρ : α → α → ℝ) (x y : α) : (chainSet ρ x y).Nonempty :=
  ⟨ρ x y, 1, fun i ↦ if i = 0 then x else y, by simp, by simp, by simp [chainLength]⟩

lemma bddBelow_chainSet {ρ : α → α → ℝ} (hρ : ∀ x y, 0 ≤ ρ x y) (x y : α) :
    BddBelow (chainSet ρ x y) :=
  ⟨0, fun _ ⟨k, c, _, _, hr⟩ ↦ hr ▸ chainLength_nonneg hρ k c⟩

/-- Chain-infimum distance associated with a premetric $\rho : \alpha \to \alpha \to \mathbb{R}$,
defined as the infimum of `Metric.chainLength` over all finite chains connecting $x$ to $y$. -/
noncomputable def chainInfDist (ρ : α → α → ℝ) (x y : α) : ℝ := sInf (chainSet ρ x y)

/-- Equational unfolding of `Metric.chainInfDist`. -/
theorem chainInfDist_def (ρ : α → α → ℝ) (x y : α) :
    chainInfDist ρ x y = sInf (chainSet ρ x y) := rfl

lemma chainInfDist_le_chainLength {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    {x y : α} {k : ℕ} {c : ℕ → α} (h0 : c 0 = x) (hk : c k = y) :
    chainInfDist ρ x y ≤ chainLength ρ k c :=
  csInf_le (bddBelow_chainSet hρ x y) ⟨k, c, h0, hk, rfl⟩

/-- `Metric.chainInfDist` is bounded above by the single-step premetric $\rho(x, y)$. -/
theorem chainInfDist_le {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v) (x y : α) :
    chainInfDist ρ x y ≤ ρ x y :=
  csInf_le (bddBelow_chainSet hρ x y)
    ⟨1, fun i ↦ if i = 0 then x else y, by simp, by simp, by simp [chainLength]⟩

/-- `Metric.chainInfDist` is nonnegative whenever $\rho$ is nonnegative. -/
theorem chainInfDist_nonneg {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v) (x y : α) :
    0 ≤ chainInfDist ρ x y :=
  Real.sInf_nonneg fun _ ⟨k, c, _, _, hr⟩ ↦ hr ▸ chainLength_nonneg hρ k c

/-- `Metric.chainInfDist` vanishes on the diagonal via the empty chain. -/
@[simp, grind =] theorem chainInfDist_self {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v) (x : α) :
    chainInfDist ρ x x = 0 :=
  le_antisymm (by simpa only [chainLength_zero] using
    chainInfDist_le_chainLength hρ (c := fun _ ↦ x) (k := 0) rfl rfl) (chainInfDist_nonneg hρ x x)

/-- `Metric.chainInfDist` is symmetric whenever $\rho$ is symmetric. -/
theorem chainInfDist_comm {ρ : α → α → ℝ} (hcomm : ∀ u v, ρ u v = ρ v u) (x y : α) :
    chainInfDist ρ x y = chainInfDist ρ y x := by
  have hsub : ∀ u v : α, chainSet ρ u v ⊆ chainSet ρ v u := fun u v _ ⟨k, c, h0, hk, hr⟩ ↦
    ⟨k, fun i ↦ c (k - i), by simpa using hk, by simpa using h0,
      hr.trans (chainLength_reverse hcomm k c).symm⟩
  rw [chainInfDist, chainInfDist, Set.Subset.antisymm (hsub x y) (hsub y x)]

/-- `Metric.chainInfDist` satisfies the triangle inequality for every nonnegative $\rho$. -/
theorem chainInfDist_triangle {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v) (x y z : α) :
    chainInfDist ρ x z ≤ chainInfDist ρ x y + chainInfDist ρ y z := by
  have hstep : ∀ r₁ ∈ chainSet ρ x y, ∀ r₂ ∈ chainSet ρ y z, chainInfDist ρ x z ≤ r₁ + r₂ := by
    rintro _ ⟨k₁, c₁, h01, hk1, rfl⟩ _ ⟨k₂, c₂, h02, hk2, rfl⟩
    let c : ℕ → α := fun i ↦ if i ≤ k₁ then c₁ i else c₂ (i - k₁)
    have hck : c (k₁ + k₂) = z := by
      by_cases hk₂ : k₂ = 0
      · subst hk₂; simp [c, hk1, h02.symm.trans hk2]
      · simp [c, show ¬ k₁ + k₂ ≤ k₁ by omega, hk2]
    rw [← chainLength_append ρ (hk1.trans h02.symm)]
    exact chainInfDist_le_chainLength hρ (by simp [h01]) hck
  have h1 : ∀ r₁ ∈ chainSet ρ x y, chainInfDist ρ x z - r₁ ≤ chainInfDist ρ y z :=
    fun r₁ hr₁ ↦ le_csInf (nonempty_chainSet ρ y z) fun r₂ hr₂ ↦ by linarith [hstep r₁ hr₁ r₂ hr₂]
  have h2 : chainInfDist ρ x z - chainInfDist ρ y z ≤ chainInfDist ρ x y :=
    le_csInf (nonempty_chainSet ρ x y) fun r₁ hr₁ ↦ by linarith [h1 r₁ hr₁]
  linarith

/-- For an ultrametric premetric, every finite chain satisfies
$\rho(c_0, c_k) \le \mathrm{chainLength}\,\rho\,k\,c$. -/
theorem le_chainLength_of_ultrametric {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    (hself : ∀ u, ρ u u = 0) (hultra : ∀ u v w, ρ u w ≤ max (ρ u v) (ρ v w))
    (k : ℕ) (c : ℕ → α) : ρ (c 0) (c k) ≤ chainLength ρ k c := by
  induction k with
  | zero => rw [hself, chainLength_zero]
  | succ k ih =>
    rw [chainLength_succ]
    exact (hultra (c 0) (c k) (c (k + 1))).trans (max_le
      (ih.trans (le_add_of_nonneg_right (hρ _ _)))
      (le_add_of_nonneg_left (chainLength_nonneg hρ k c)))

/-- For an ultrametric premetric, `Metric.chainInfDist` agrees identically with $\rho$. -/
theorem chainInfDist_eq_of_ultrametric {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    (hself : ∀ u, ρ u u = 0) (hultra : ∀ u v w, ρ u w ≤ max (ρ u v) (ρ v w)) (x y : α) :
    chainInfDist ρ x y = ρ x y :=
  le_antisymm (chainInfDist_le hρ x y)
    (le_csInf (nonempty_chainSet ρ x y) fun _ ⟨k, c, h0, hk, hr⟩ ↦ by
      rw [hr, ← h0, ← hk]; exact le_chainLength_of_ultrametric hρ hself hultra k c)

private lemma frink_weight_bound {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    (hquasi : ∀ u v w, ρ u w ≤ 2 * max (ρ u v) (ρ v w)) (c : ℕ → α) :
    let P : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, ρ (c i) (c (i + 1))
    let W : ℕ → ℕ → ℝ := fun a b ↦
      if b = a + 1 then ρ (c a) (c (a + 1))
      else 2 * ((P b - P a) + (P (b - 1) - P (a + 1)))
    ∀ d a b : ℕ, a < b → b - a = d → ρ (c a) (c b) ≤ W a b := by
  intro P W d
  have hP_mono : Monotone P := fun _ _ hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ hρ _ _
  have hP_step : ∀ j, P (j + 1) - P j = ρ (c j) (c (j + 1)) := fun j ↦ by
    simp [P, Finset.sum_range_succ]
  have hW_ge2 : ∀ a b, a + 2 ≤ b → W a b = 2 * ((P b - P a) + (P (b - 1) - P (a + 1))) := by
    intro a b hab; dsimp only [W]; split_ifs with h
    · omega
    · rfl
  have hW_left : ∀ a b, a + 2 ≤ b → 2 * W a (a + 1) ≤ W a b := fun a b hab ↦ by
    have h1 : W a (a + 1) = P (a + 1) - P a := by
      dsimp only [W]; split_ifs with h
      · exact (hP_step a).symm
      · exact absurd rfl h
    linarith [hW_ge2 a b hab, hP_mono (show a + 1 ≤ b - 1 by omega),
      hP_mono (show a + 1 ≤ b by omega)]
  have hW_right : ∀ a b, a + 2 ≤ b → 2 * W (b - 1) b ≤ W a b := fun a b hab ↦ by
    have heq : b = b - 1 + 1 := by omega
    have h1 : W (b - 1) b = P b - P (b - 1) := by
      have hif : W (b - 1) b = ρ (c (b - 1)) (c (b - 1 + 1)) := by
        dsimp only [W]; split_ifs; rfl
      rw [hif, ← hP_step (b - 1), ← heq]
    linarith [hW_ge2 a b hab, hP_mono (show a ≤ b - 1 by omega),
      hP_mono (show a + 1 ≤ b - 1 by omega)]
  have hW_add : ∀ a k b, a + 1 ≤ k → k + 2 ≤ b → W a (k + 1) + W k b = W a b :=
    fun a k b hak hkb ↦ by
      have h1 := hW_ge2 a (k + 1) (by omega); simp only [Nat.add_sub_cancel] at h1
      linarith [hW_ge2 k b hkb, hW_ge2 a b (by omega)]
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hab hd
    by_cases h1 : b = a + 1
    · subst h1; dsimp only [W]; split_ifs
      · exact le_rfl
      · contradiction
    · have hab2 : a + 2 ≤ b := by omega
      classical
      let S : Finset ℕ := (Finset.Ico (a + 1) b).filter (fun j ↦ 2 * W a j ≤ W a b)
      have ha1 : a + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hW_left a b hab2⟩
      let k := S.max' ⟨a + 1, ha1⟩
      have hk_mem := Finset.max'_mem S ⟨a + 1, ha1⟩
      have hk_r : a + 1 ≤ k ∧ k < b := Finset.mem_Ico.mp (Finset.mem_filter.mp hk_mem).1
      have hk_left : 2 * W a k ≤ W a b := (Finset.mem_filter.mp hk_mem).2
      have hk_right : 2 * W k b ≤ W a b := by
        by_cases hkb : k = b - 1
        · rw [hkb]; exact hW_right a b hab2
        · have hgt : W a b < 2 * W a (k + 1) := by_contra fun hle ↦
            (Nat.lt_succ_self k).not_ge (Finset.le_max' S (k + 1) (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, le_of_not_gt hle⟩))
          linarith [hW_add a k b hk_r.1 (by omega)]
      refine (hquasi (c a) (c k) (c b)).trans ?_
      rw [mul_max_of_nonneg _ _ zero_le_two]
      exact max_le
        ((mul_le_mul_of_nonneg_left (ih (k - a) (by omega) a k (by omega) rfl) zero_le_two).trans
          hk_left)
        ((mul_le_mul_of_nonneg_left (ih (b - k) (by omega) k b hk_r.2 rfl) zero_le_two).trans
          hk_right)

/-- **Frink's metrization inequality ($K = 2$)**: if
$\rho(u, w) \le 2 \max(\rho(u, v), \rho(v, w))$, then
$\frac{1}{4} \rho(c_0, c_k) \le \mathrm{chainLength}\,\rho\,k\,c$. -/
theorem quarter_mul_le_chainLength {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    (hself : ∀ u, ρ u u = 0) (hquasi : ∀ u v w, ρ u w ≤ 2 * max (ρ u v) (ρ v w))
    (k : ℕ) (c : ℕ → α) : (1 / 4 : ℝ) * ρ (c 0) (c k) ≤ chainLength ρ k c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hself, mul_zero, chainLength_zero]
  · have hbound := frink_weight_bound hρ hquasi c k 0 k hk (Nat.sub_zero k)
    by_cases hk1 : k = 1
    · subst hk1; simp only [Nat.zero_add, ↓reduceIte] at hbound
      rw [chainLength_one]; linarith [hρ (c 0) (c 1)]
    · simp only [Nat.zero_add, hk1, ↓reduceIte, Finset.range_zero, Finset.sum_empty, sub_zero]
        at hbound
      have hmono : ∑ i ∈ Finset.range (k - 1), ρ (c i) (c (i + 1)) ≤ chainLength ρ k c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le k 1))
          fun _ _ _ ↦ hρ _ _
      have h0 : 0 ≤ ∑ i ∈ Finset.range 1, ρ (c i) (c (i + 1)) :=
        Finset.sum_nonneg fun _ _ ↦ hρ _ _
      change ρ (c 0) (c k) ≤ 2 * (chainLength ρ k c +
        (∑ i ∈ Finset.range (k - 1), ρ (c i) (c (i + 1)) -
          ∑ i ∈ Finset.range 1, ρ (c i) (c (i + 1)))) at hbound
      linarith

/-- **Frink's metrization theorem ($K = 2$)**: for a $2$-quasi-ultrametric premetric $\rho$,
$\frac{1}{4}\rho(x, y) \le \mathrm{chainInfDist}\,\rho\,x\,y$. -/
theorem quarter_mul_le_chainInfDist {ρ : α → α → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v)
    (hself : ∀ u, ρ u u = 0) (hquasi : ∀ u v w, ρ u w ≤ 2 * max (ρ u v) (ρ v w))
    (x y : α) : (1 / 4 : ℝ) * ρ x y ≤ chainInfDist ρ x y :=
  le_csInf (nonempty_chainSet ρ x y) fun _ ⟨k, c, h0, hk, hr⟩ ↦ by
    rw [hr, ← h0, ← hk]; exact quarter_mul_le_chainLength hρ hself hquasi k c

end ChainInfDist

/-! ### Visual premetric and canonical chain-infimum visual distance -/

section VisualPremetricAndDist

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X]

/-- The visual premetric $\rho_{o, a}(\xi, \eta) := e^{-a (\xi \mid \eta)_o}$ on
`Metric.GromovBoundary o` (equal to $0$ when $\xi = \eta$). -/
noncomputable def visualPremetric (o : X) (a : ℝ) (ξ η : GromovBoundary o) : ℝ :=
  expNegMulENNReal a (boundaryGromovProduct o ξ η)

/-- Equational unfolding of `Metric.visualPremetric`. -/
theorem visualPremetric_def (o : X) (a : ℝ) (ξ η : GromovBoundary o) :
    visualPremetric o a ξ η = expNegMulENNReal a (boundaryGromovProduct o ξ η) := rfl

@[simp, grind =] lemma visualPremetric_self (o : X) (a : ℝ) (ξ : GromovBoundary o) :
    visualPremetric o a ξ ξ = 0 := by simp [visualPremetric]

/-- `Metric.visualPremetric` is symmetric in its boundary arguments. -/
theorem visualPremetric_comm (o : X) (a : ℝ) (ξ η : GromovBoundary o) :
    visualPremetric o a ξ η = visualPremetric o a η ξ := by
  rw [visualPremetric_def, visualPremetric_def, boundaryGromovProduct_comm]

lemma visualPremetric_nonneg (o : X) (a : ℝ) (ξ η : GromovBoundary o) :
    0 ≤ visualPremetric o a ξ η := expNegMulENNReal_nonneg a _

lemma visualPremetric_pos_of_ne (o : X) (a : ℝ) {ξ η : GromovBoundary o} (hne : ξ ≠ η) :
    0 < visualPremetric o a ξ η :=
  expNegMulENNReal_pos_of_ne_top a fun htop ↦ hne ((boundaryGromovProduct_eq_top_iff o ξ η).mp htop)

@[simp, grind =] lemma visualPremetric_eq_zero_iff (o : X) (a : ℝ) (ξ η : GromovBoundary o) :
    visualPremetric o a ξ η = 0 ↔ ξ = η := by simp [visualPremetric]

lemma visualPremetric_le_one (o : X) {a : ℝ} (ha : 0 ≤ a) (ξ η : GromovBoundary o) :
    visualPremetric o a ξ η ≤ 1 := expNegMulENNReal_le_one ha _

/-- Raising `Metric.visualPremetric` to $p > 0$ multiplies the decay parameter by $p$. -/
theorem visualPremetric_rpow (o : X) (a : ℝ) {p : ℝ} (hp : 0 < p) (ξ η : GromovBoundary o) :
    (visualPremetric o a ξ η) ^ p = visualPremetric o (a * p) ξ η := expNegMulENNReal_rpow a hp _

/-- Parameter-change power identity for `Metric.visualPremetric` when $a_1, a_2 > 0$. -/
theorem visualPremetric_rpow_div (o : X) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ξ η : GromovBoundary o) :
    (visualPremetric o a₁ ξ η) ^ (a₂ / a₁) = visualPremetric o a₂ ξ η :=
  expNegMulENNReal_rpow_div ha₁ ha₂ _

/-- Quasi-ultrametric inequality for `Metric.visualPremetric` in a $\delta$-hyperbolic space:
$\rho_{o, a}(\xi, \zeta) \le e^{2 a \delta} \max(\rho_{o, a}(\xi, \eta), \rho_{o, a}(\eta, \zeta))$
for all $a \ge 0$. -/
theorem visualPremetric_quasi_ultrametric {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 ≤ a) (ξ η ζ : GromovBoundary o) :
    visualPremetric o a ξ ζ ≤
      Real.exp (2 * a * δ) * max (visualPremetric o a ξ η) (visualPremetric o a η ζ) := by
  have hanti := expNegMulENNReal_anti ha (min_boundaryGromovProduct_le hδ o ξ η ζ)
  rw [expNegMulENNReal_add_ofReal a _ (by linarith [hδ.nonneg]), expNegMulENNReal_min ha] at hanti
  have hexp : Real.exp (2 * a * δ) * Real.exp (-a * (2 * δ)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  calc visualPremetric o a ξ ζ
      = Real.exp (2 * a * δ) * (Real.exp (-a * (2 * δ)) * visualPremetric o a ξ ζ) := by
          rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (2 * a * δ) * max (visualPremetric o a ξ η) (visualPremetric o a η ζ) :=
          mul_le_mul_of_nonneg_left hanti (Real.exp_pos _).le

/-- In a $0$-hyperbolic space, `Metric.visualPremetric` is an ultrametric for all $a \ge 0$. -/
theorem visualPremetric_ultrametric_of_zero (h0 : IsGromovHyperbolicWith 0 X)
    (o : X) {a : ℝ} (ha : 0 ≤ a) (ξ η ζ : GromovBoundary o) :
    visualPremetric o a ξ ζ ≤ max (visualPremetric o a ξ η) (visualPremetric o a η ζ) := by
  simpa using visualPremetric_quasi_ultrametric h0 o ha ξ η ζ

/-- Canonical chain-infimum visual distance on `Metric.GromovBoundary o`:
$d_{o, a}(\xi, \eta) := \inf \sum_{i=0}^{k-1} e^{-a(c_i \mid c_{i+1})_o}$ over finite chains. -/
noncomputable def visualDist (o : X) (a : ℝ) (ξ η : GromovBoundary o) : ℝ :=
  chainInfDist (visualPremetric o a) ξ η

/-- Equational unfolding of `Metric.visualDist`. -/
theorem visualDist_def (o : X) (a : ℝ) (ξ η : GromovBoundary o) :
    visualDist o a ξ η = chainInfDist (visualPremetric o a) ξ η := rfl

/-- `Metric.visualDist` is nonnegative. -/
theorem visualDist_nonneg (o : X) (a : ℝ) (ξ η : GromovBoundary o) :
    0 ≤ visualDist o a ξ η := chainInfDist_nonneg (visualPremetric_nonneg o a) ξ η

/-- `Metric.visualDist` vanishes on the diagonal. -/
@[simp, grind =] theorem visualDist_self (o : X) (a : ℝ) (ξ : GromovBoundary o) :
    visualDist o a ξ ξ = 0 := chainInfDist_self (visualPremetric_nonneg o a) ξ

/-- `Metric.visualDist` is symmetric. -/
theorem visualDist_comm (o : X) (a : ℝ) (ξ η : GromovBoundary o) :
    visualDist o a ξ η = visualDist o a η ξ := chainInfDist_comm (visualPremetric_comm o a) ξ η

/-- `Metric.visualDist` satisfies the triangle inequality. -/
theorem visualDist_triangle (o : X) (a : ℝ) (ξ η ζ : GromovBoundary o) :
    visualDist o a ξ ζ ≤ visualDist o a ξ η + visualDist o a η ζ :=
  chainInfDist_triangle (visualPremetric_nonneg o a) ξ η ζ

/-- `Metric.visualDist` is bounded above by `Metric.visualPremetric`. -/
theorem visualDist_le_visualPremetric (o : X) (a : ℝ) (ξ η : GromovBoundary o) :
    visualDist o a ξ η ≤ visualPremetric o a ξ η :=
  chainInfDist_le (visualPremetric_nonneg o a) ξ η

/-- `Metric.visualDist` is bounded above by $1$ for all $a \ge 0$. -/
theorem visualDist_le_one (o : X) {a : ℝ} (ha : 0 ≤ a) (ξ η : GromovBoundary o) :
    visualDist o a ξ η ≤ 1 :=
  (visualDist_le_visualPremetric o a ξ η).trans (visualPremetric_le_one o ha ξ η)

/-- Frink lower bound: when $X$ is $\delta$-hyperbolic, $a \ge 0$, and $2 a \delta \le \log 2$,
$\frac{1}{4} e^{-a(\xi \mid \eta)_o} \le d_{o, a}(\xi, \eta)$. -/
theorem quarter_mul_visualPremetric_le_visualDist {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 ≤ a) (haδ : 2 * a * δ ≤ Real.log 2) (ξ η : GromovBoundary o) :
    (1 / 4 : ℝ) * visualPremetric o a ξ η ≤ visualDist o a ξ η := by
  have hexp_le : Real.exp (2 * a * δ) ≤ 2 :=
    (Real.exp_le_exp.mpr haδ).trans_eq (Real.exp_log zero_lt_two)
  exact quarter_mul_le_chainInfDist (visualPremetric_nonneg o a) (visualPremetric_self o a)
    (fun u v w ↦ (visualPremetric_quasi_ultrametric hδ o ha u v w).trans
      (mul_le_mul_of_nonneg_right hexp_le (le_max_of_le_left (visualPremetric_nonneg o a u v))))
    ξ η

/-- In a $0$-hyperbolic space, `Metric.visualDist` equals `Metric.visualPremetric` for $a \ge 0$.
-/
theorem visualDist_eq_visualPremetric_of_zero (h0 : IsGromovHyperbolicWith 0 X)
    (o : X) {a : ℝ} (ha : 0 ≤ a) (ξ η : GromovBoundary o) :
    visualDist o a ξ η = visualPremetric o a ξ η :=
  chainInfDist_eq_of_ultrametric (visualPremetric_nonneg o a) (visualPremetric_self o a)
    (visualPremetric_ultrametric_of_zero h0 o ha) ξ η

/-- Distinct boundary points have strictly positive `Metric.visualDist` under $2a\delta \le \log 2$.
-/
theorem visualDist_pos_of_ne {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 ≤ a) (haδ : 2 * a * δ ≤ Real.log 2)
    {ξ η : GromovBoundary o} (hne : ξ ≠ η) : 0 < visualDist o a ξ η :=
  lt_of_lt_of_le (mul_pos (by norm_num) (visualPremetric_pos_of_ne o a hne))
    (quarter_mul_visualPremetric_le_visualDist hδ o ha haδ ξ η)

/-- Under $2a\delta \le \log 2$, `Metric.visualDist` separates points on `Metric.GromovBoundary o`.
-/
theorem visualDist_eq_zero_iff {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 ≤ a) (haδ : 2 * a * δ ≤ Real.log 2) (ξ η : GromovBoundary o) :
    visualDist o a ξ η = 0 ↔ ξ = η :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (visualDist_pos_of_ne hδ o ha haδ hne).ne' h0,
    fun heq ↦ heq ▸ visualDist_self o a ξ⟩

end VisualPremetricAndDist

/-! ### Visual metric predicates and topology compatibility -/

section VisualMetricPredicates

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X]

/-- Explicit-constant visual metric predicate: $d$ is an $a$-visual metric on `GromovBoundary o`
with constants $0 < c_1 \le c_2$ if $a > 0$, $d$ is symmetric and satisfies the triangle
inequality, and $c_1 e^{-a(\xi \mid \eta)_o} \le d(\xi, \eta) \le c_2 e^{-a(\xi \mid \eta)_o}$.
Nonnegativity, diagonal vanishing, separation, and topology compatibility follow automatically. -/
def IsVisualMetricWith (o : X) (a c₁ c₂ : ℝ)
    (d : GromovBoundary o → GromovBoundary o → ℝ) : Prop :=
  0 < a ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ ξ η, d ξ η = d η ξ) ∧ (∀ ξ η ζ, d ξ ζ ≤ d ξ η + d η ζ) ∧
    ∀ ξ η, c₁ * visualPremetric o a ξ η ≤ d ξ η ∧ d ξ η ≤ c₂ * visualPremetric o a ξ η

/-- Equational unfolding of `Metric.IsVisualMetricWith`. -/
theorem isVisualMetricWith_def (o : X) (a c₁ c₂ : ℝ)
    (d : GromovBoundary o → GromovBoundary o → ℝ) :
    IsVisualMetricWith o a c₁ c₂ d =
      (0 < a ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ ξ η, d ξ η = d η ξ) ∧ (∀ ξ η ζ, d ξ ζ ≤ d ξ η + d η ζ) ∧
        ∀ ξ η, c₁ * visualPremetric o a ξ η ≤ d ξ η ∧ d ξ η ≤ c₂ * visualPremetric o a ξ η) := rfl

/-- Logical characterization of `Metric.IsVisualMetricWith`. -/
@[simp, grind =] theorem isVisualMetricWith_iff {o : X} {a c₁ c₂ : ℝ}
    {d : GromovBoundary o → GromovBoundary o → ℝ} :
    IsVisualMetricWith o a c₁ c₂ d ↔
      0 < a ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ ξ η, d ξ η = d η ξ) ∧ (∀ ξ η ζ, d ξ ζ ≤ d ξ η + d η ζ) ∧
        ∀ ξ η, c₁ * visualPremetric o a ξ η ≤ d ξ η ∧ d ξ η ≤ c₂ * visualPremetric o a ξ η :=
  Iff.rfl

/-- Existential visual metric predicate: $d$ is an $a$-visual metric on `GromovBoundary o` if it
satisfies `Metric.IsVisualMetricWith o a c₁ c₂ d` for some $0 < c_1 \le c_2$. -/
def IsVisualMetric (o : X) (a : ℝ) (d : GromovBoundary o → GromovBoundary o → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, IsVisualMetricWith o a c₁ c₂ d

/-- Equational unfolding of `Metric.IsVisualMetric`. -/
theorem isVisualMetric_def (o : X) (a : ℝ) (d : GromovBoundary o → GromovBoundary o → ℝ) :
    IsVisualMetric o a d = ∃ c₁ c₂ : ℝ, IsVisualMetricWith o a c₁ c₂ d := rfl

/-- Logical characterization of `Metric.IsVisualMetric` via `Metric.IsVisualMetricWith`. -/
theorem isVisualMetric_iff {o : X} {a : ℝ}
    {d : GromovBoundary o → GromovBoundary o → ℝ} :
    IsVisualMetric o a d ↔ ∃ c₁ c₂ : ℝ, IsVisualMetricWith o a c₁ c₂ d := Iff.rfl

namespace IsVisualMetricWith

variable {o : X} {a c₁ c₂ : ℝ} {d : GromovBoundary o → GromovBoundary o → ℝ}

lemma pos_param (h : IsVisualMetricWith o a c₁ c₂ d) : 0 < a := h.1

lemma pos_lower (h : IsVisualMetricWith o a c₁ c₂ d) : 0 < c₁ := h.2.1

lemma lower_le_upper (h : IsVisualMetricWith o a c₁ c₂ d) : c₁ ≤ c₂ := h.2.2.1

lemma pos_upper (h : IsVisualMetricWith o a c₁ c₂ d) : 0 < c₂ :=
  h.pos_lower.trans_le h.lower_le_upper

lemma dist_comm (h : IsVisualMetricWith o a c₁ c₂ d) (ξ η : GromovBoundary o) :
    d ξ η = d η ξ := h.2.2.2.1 ξ η

lemma dist_triangle (h : IsVisualMetricWith o a c₁ c₂ d) (ξ η ζ : GromovBoundary o) :
    d ξ ζ ≤ d ξ η + d η ζ := h.2.2.2.2.1 ξ η ζ

lemma lower_le (h : IsVisualMetricWith o a c₁ c₂ d) (ξ η : GromovBoundary o) :
    c₁ * visualPremetric o a ξ η ≤ d ξ η := (h.2.2.2.2.2 ξ η).1

lemma le_upper (h : IsVisualMetricWith o a c₁ c₂ d) (ξ η : GromovBoundary o) :
    d ξ η ≤ c₂ * visualPremetric o a ξ η := (h.2.2.2.2.2 ξ η).2

/-- Forgetting the explicit constants of `Metric.IsVisualMetricWith` yields
`Metric.IsVisualMetric`. -/
theorem isVisualMetric (h : IsVisualMetricWith o a c₁ c₂ d) : IsVisualMetric o a d := ⟨c₁, c₂, h⟩

lemma dist_nonneg (h : IsVisualMetricWith o a c₁ c₂ d) (ξ η : GromovBoundary o) : 0 ≤ d ξ η :=
  (mul_nonneg h.pos_lower.le (visualPremetric_nonneg o a ξ η)).trans (h.lower_le ξ η)

lemma dist_self (h : IsVisualMetricWith o a c₁ c₂ d) (ξ : GromovBoundary o) : d ξ ξ = 0 :=
  le_antisymm (by simpa using h.le_upper ξ ξ) (h.dist_nonneg ξ ξ)

lemma eq_of_dist_eq_zero (h : IsVisualMetricWith o a c₁ c₂ d) {ξ η : GromovBoundary o}
    (h0 : d ξ η = 0) : ξ = η :=
  (visualPremetric_eq_zero_iff o a ξ η).mp <|
    le_antisymm (nonpos_of_mul_nonpos_right (h0 ▸ h.lower_le ξ η) h.pos_lower)
      (visualPremetric_nonneg o a ξ η)

lemma dist_eq_zero_iff (h : IsVisualMetricWith o a c₁ c₂ d) (ξ η : GromovBoundary o) :
    d ξ η = 0 ↔ ξ = η := ⟨h.eq_of_dist_eq_zero, fun heq ↦ heq ▸ h.dist_self ξ⟩

lemma dist_pos_of_ne (h : IsVisualMetricWith o a c₁ c₂ d) {ξ η : GromovBoundary o}
    (hne : ξ ≠ η) : 0 < d ξ η :=
  lt_of_lt_of_le (mul_pos h.pos_lower (visualPremetric_pos_of_ne o a hne)) (h.lower_le ξ η)

lemma le_upper_const (h : IsVisualMetricWith o a c₁ c₂ d) (ξ η : GromovBoundary o) :
    d ξ η ≤ c₂ :=
  (h.le_upper ξ η).trans <| by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (visualPremetric_le_one o h.pos_param.le ξ η) h.pos_upper.le

/-- Monotonicity of `Metric.IsVisualMetricWith` in the constants $(c_1, c_2)$. -/
theorem mono {c₁' c₂' : ℝ} (h : IsVisualMetricWith o a c₁ c₂ d) (hc₁' : 0 < c₁')
    (h1 : c₁' ≤ c₁) (h2 : c₂ ≤ c₂') : IsVisualMetricWith o a c₁' c₂' d :=
  ⟨h.pos_param, hc₁', (h1.trans h.lower_le_upper).trans h2, h.dist_comm, h.dist_triangle,
    fun ξ η ↦ ⟨(mul_le_mul_of_nonneg_right h1 (visualPremetric_nonneg o a ξ η)).trans
      (h.lower_le ξ η), (h.le_upper ξ η).trans
      (mul_le_mul_of_nonneg_right h2 (visualPremetric_nonneg o a ξ η))⟩⟩

/-- Congruence of `Metric.IsVisualMetricWith` under pointwise equality of distance functions. -/
theorem congr {d' : GromovBoundary o → GromovBoundary o → ℝ}
    (h : IsVisualMetricWith o a c₁ c₂ d) (heq : ∀ ξ η, d ξ η = d' ξ η) :
    IsVisualMetricWith o a c₁ c₂ d' :=
  ⟨h.pos_param, h.pos_lower, h.lower_le_upper,
    fun ξ η ↦ by rw [← heq, ← heq]; exact h.dist_comm ξ η,
    fun ξ η ζ ↦ by rw [← heq, ← heq, ← heq]; exact h.dist_triangle ξ η ζ,
    fun ξ η ↦ by rw [← heq]; exact ⟨h.lower_le ξ η, h.le_upper ξ η⟩⟩

/-- Scaling an $a$-visual metric by $k > 0$ multiplies its constants by $k$. -/
theorem scale (h : IsVisualMetricWith o a c₁ c₂ d) {k : ℝ} (hk : 0 < k) :
    IsVisualMetricWith o a (k * c₁) (k * c₂) (fun ξ η ↦ k * d ξ η) :=
  ⟨h.pos_param, mul_pos hk h.pos_lower, mul_le_mul_of_nonneg_left h.lower_le_upper hk.le,
    fun ξ η ↦ congrArg (k * ·) (h.dist_comm ξ η),
    fun ξ η ζ ↦ by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h.dist_triangle ξ η ζ) hk.le,
    fun ξ η ↦ ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.lower_le ξ η) hk.le,
      by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.le_upper ξ η) hk.le⟩⟩

/-- Constructor from an existing `MetricSpace (GromovBoundary o)`. -/
theorem of_metricSpace (m : MetricSpace (GromovBoundary o)) (ha : 0 < a) (hc₁ : 0 < c₁)
    (hc : c₁ ≤ c₂)
    (hbound : ∀ ξ η, c₁ * visualPremetric o a ξ η ≤ @dist _ m.toDist ξ η ∧
      @dist _ m.toDist ξ η ≤ c₂ * visualPremetric o a ξ η) :
    IsVisualMetricWith o a c₁ c₂ (@dist _ m.toDist) :=
  ⟨ha, hc₁, hc, fun ξ η ↦ @_root_.dist_comm _ m.toPseudoMetricSpace ξ η,
    fun ξ η ζ ↦ @_root_.dist_triangle _ m.toPseudoMetricSpace ξ η ζ, hbound⟩

/-- Filter convergence characterization: `ξs → ξ` iff `d (ξs i) ξ → 0`. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} (h : IsVisualMetricWith o a c₁ c₂ d)
    {ξs : ι → GromovBoundary o} {ξ : GromovBoundary o} :
    Tendsto ξs l (𝓝 ξ) ↔ Tendsto (fun i ↦ d (ξs i) ξ) l (𝓝 0) := by
  rw [tendsto_gromovBoundary_iff, ← tendsto_expNegMulENNReal_iff h.pos_param]
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have ht' : Tendsto (fun i ↦ visualPremetric o a (ξs i) ξ) l (𝓝 0) := ht
    exact squeeze_zero (fun i ↦ h.dist_nonneg (ξs i) ξ) (fun i ↦ h.le_upper (ξs i) ξ)
      (by simpa only [mul_zero] using ht'.const_mul c₂)
  · have hle : ∀ i, expNegMulENNReal a (boundaryGromovProduct o (ξs i) ξ) ≤ c₁⁻¹ * d (ξs i) ξ :=
      fun i ↦ (le_inv_mul_iff₀' h.pos_lower).mpr
        (by rw [mul_comm]; exact h.lower_le (ξs i) ξ)
    exact squeeze_zero (fun i ↦ expNegMulENNReal_nonneg a _) hle
      (by simpa only [mul_zero] using ht.const_mul c₁⁻¹)

/-- Neighborhood characterization in `instTopologicalSpaceGromovBoundary` via $d$-balls. -/
theorem mem_nhds_iff (h : IsVisualMetricWith o a c₁ c₂ d) {ξ : GromovBoundary o}
    {s : Set (GromovBoundary o)} : s ∈ 𝓝 ξ ↔ ∃ ε > 0, {η | d ξ η < ε} ⊆ s := by
  rw [(isClosedEmbedding_inr o).isInducing.nhds_eq_comap, Filter.mem_comap]
  constructor
  · rintro ⟨t, ht, hsub⟩; obtain ⟨r, hr⟩ := mem_nhds_inr_iff.mp ht
    refine ⟨c₁ * Real.exp (-a * max r 0), mul_pos h.pos_lower (Real.exp_pos _),
      fun η hη ↦ hsub (hr ?_)⟩
    rw [mem_gromovNbhd_iff, extGromovProduct_inr_inr, boundaryGromovProduct_comm]
    by_contra hle
    have hanti := expNegMulENNReal_anti h.pos_param.le
      ((le_of_not_gt hle).trans (ENNReal.ofReal_le_ofReal (le_max_left r 0)))
    rw [expNegMulENNReal_ofReal a (le_max_right r 0)] at hanti
    exact (lt_of_lt_of_le hη le_rfl).not_ge
      ((mul_le_mul_of_nonneg_left hanti h.pos_lower.le).trans (h.lower_le ξ η))
  · rintro ⟨ε, hε, hsub⟩; let M : ℝ := max 0 (-Real.log (ε / c₂) / a) + 1
    refine ⟨gromovNbhd o ξ M, gromovNbhd_mem_nhds o ξ M, fun η hη ↦ hsub ?_⟩
    rw [Set.mem_preimage, mem_gromovNbhd_iff, extGromovProduct_inr_inr,
      boundaryGromovProduct_comm] at hη
    have hstrict := expNegMulENNReal_strictAnti h.pos_param hη
    rw [expNegMulENNReal_ofReal a (by positivity)] at hstrict
    have hmul : -Real.log (ε / c₂) < a * M := by
      have := mul_lt_mul_of_pos_left
        (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _) : -Real.log (ε / c₂) / a < M) h.pos_param
      rwa [mul_div_cancel₀ _ h.pos_param.ne'] at this
    have hexp : Real.exp (-a * M) < ε / c₂ :=
      (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (div_pos hε h.pos_upper))
    calc d ξ η ≤ c₂ * visualPremetric o a ξ η := h.le_upper ξ η
      _ < c₂ * Real.exp (-a * M) := mul_lt_mul_of_pos_left hstrict h.pos_upper
      _ < c₂ * (ε / c₂) := mul_lt_mul_of_pos_left hexp h.pos_upper
      _ = ε := mul_div_cancel₀ _ h.pos_upper.ne'

/-- Every $a$-visual metric induces the exact Gromov boundary topology. -/
theorem isOpen_iff (h : IsVisualMetricWith o a c₁ c₂ d) (s : Set (GromovBoundary o)) :
    IsOpen s ↔ ∀ ξ ∈ s, ∃ ε > 0, ∀ η, d ξ η < ε → η ∈ s := by
  rw [_root_.isOpen_iff_mem_nhds]; exact forall₂_congr fun _ _ ↦ h.mem_nhds_iff

/-- Canonical `MetricSpace` structure on `GromovBoundary o` with distance `d` and underlying
topology definitionally identical to `instTopologicalSpaceGromovBoundary o`. -/
@[instance_reducible]
noncomputable def toMetricSpace (h : IsVisualMetricWith o a c₁ c₂ d) :
    MetricSpace (GromovBoundary o) :=
  MetricSpace.ofDistTopology d h.dist_self h.dist_comm h.dist_triangle h.isOpen_iff
    fun _ _ ↦ h.eq_of_dist_eq_zero

/-- The distance function of `IsVisualMetricWith.toMetricSpace` is definitionally `d`. -/
theorem dist_toMetricSpace (h : IsVisualMetricWith o a c₁ c₂ d) (ξ η : GromovBoundary o) :
    @dist (GromovBoundary o) h.toMetricSpace.toDist ξ η = d ξ η := rfl

/-- Any `MetricSpace` structure on `GromovBoundary o` whose distance satisfies
`Metric.IsVisualMetricWith` induces the exact topology `instTopologicalSpaceGromovBoundary o`. -/
theorem topologicalSpace_eq_of_metricSpace (m : MetricSpace (GromovBoundary o))
    (h : IsVisualMetricWith o a c₁ c₂ (@dist _ m.toDist)) :
    m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceGromovBoundary o := by
  ext s
  rw [@Metric.isOpen_iff _ m.toPseudoMetricSpace, h.isOpen_iff]
  simp only [Set.subset_def, @Metric.mem_ball _ m.toPseudoMetricSpace]
  exact forall₂_congr fun ξ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun η ↦ by rw [@_root_.dist_comm _ m.toPseudoMetricSpace η ξ]

/-- Every $a$-visual metric makes `GromovBoundary o` a bounded metric space (diameter $\le c_2$). -/
theorem boundedSpace (h : IsVisualMetricWith o a c₁ c₂ d) :
    @BoundedSpace (GromovBoundary o) h.toMetricSpace.toPseudoMetricSpace.toBornology := by
  let _ : MetricSpace (GromovBoundary o) := h.toMetricSpace
  exact boundedSpace_iff.mpr ⟨c₂, fun ξ η ↦ h.le_upper_const ξ η⟩

end IsVisualMetricWith

/-- Symmetric-constant characterization ($C \ge 1$) of `Metric.IsVisualMetric`. -/
theorem isVisualMetric_iff_exists_ge_one {o : X} {a : ℝ}
    {d : GromovBoundary o → GromovBoundary o → ℝ} :
    IsVisualMetric o a d ↔
      0 < a ∧ (∀ ξ η, d ξ η = d η ξ) ∧ (∀ ξ η ζ, d ξ ζ ≤ d ξ η + d η ζ) ∧
        ∃ C : ℝ, 1 ≤ C ∧ ∀ ξ η,
          C⁻¹ * visualPremetric o a ξ η ≤ d ξ η ∧ d ξ η ≤ C * visualPremetric o a ξ η := by
  refine ⟨fun ⟨c₁, c₂, h⟩ ↦ ⟨h.pos_param, h.dist_comm, h.dist_triangle,
    max (max c₁⁻¹ c₂) 1, le_max_right _ _, fun ξ η ↦ ?_⟩,
    fun ⟨ha, hcomm, htri, C, hC, hbound⟩ ↦
      ⟨C⁻¹, C, ha, inv_pos.mpr (lt_of_lt_of_le zero_lt_one hC),
        (inv_le_one_of_one_le₀ hC).trans hC, hcomm, htri, hbound⟩⟩
  have hinv : (max (max c₁⁻¹ c₂) 1)⁻¹ ≤ c₁ :=
    (inv_anti₀ (inv_pos.mpr h.pos_lower) ((le_max_left _ _).trans (le_max_left _ _))).trans_eq
      (inv_inv c₁)
  exact ⟨(mul_le_mul_of_nonneg_right hinv (visualPremetric_nonneg o a ξ η)).trans (h.lower_le ξ η),
    (h.le_upper ξ η).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (visualPremetric_nonneg o a ξ η))⟩

/-- Strict symmetric-constant characterization ($C > 1$) of `Metric.IsVisualMetric`. -/
theorem isVisualMetric_iff_exists_gt_one {o : X} {a : ℝ}
    {d : GromovBoundary o → GromovBoundary o → ℝ} :
    IsVisualMetric o a d ↔
      0 < a ∧ (∀ ξ η, d ξ η = d η ξ) ∧ (∀ ξ η ζ, d ξ ζ ≤ d ξ η + d η ζ) ∧
        ∃ C : ℝ, 1 < C ∧ ∀ ξ η,
          C⁻¹ * visualPremetric o a ξ η ≤ d ξ η ∧ d ξ η ≤ C * visualPremetric o a ξ η := by
  rw [isVisualMetric_iff_exists_ge_one]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C + 1, by linarith, fun ξ η ↦
      ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith))
        (visualPremetric_nonneg o a ξ η)).trans (hb ξ η).1,
      (hb ξ η).2.trans (mul_le_mul_of_nonneg_right (by linarith)
        (visualPremetric_nonneg o a ξ η))⟩⟩, fun ⟨C, hC, hb⟩ ↦ ⟨C, hC.le, hb⟩⟩

namespace IsVisualMetric

variable {o : X} {a : ℝ} {d : GromovBoundary o → GromovBoundary o → ℝ}

lemma pos_param (h : IsVisualMetric o a d) : 0 < a := let ⟨_, _, hw⟩ := h; hw.pos_param

lemma dist_nonneg (h : IsVisualMetric o a d) (ξ η : GromovBoundary o) : 0 ≤ d ξ η :=
  let ⟨_, _, hw⟩ := h; hw.dist_nonneg ξ η

lemma dist_self (h : IsVisualMetric o a d) (ξ : GromovBoundary o) : d ξ ξ = 0 :=
  let ⟨_, _, hw⟩ := h; hw.dist_self ξ

lemma dist_comm (h : IsVisualMetric o a d) (ξ η : GromovBoundary o) : d ξ η = d η ξ :=
  let ⟨_, _, hw⟩ := h; hw.dist_comm ξ η

lemma dist_triangle (h : IsVisualMetric o a d) (ξ η ζ : GromovBoundary o) :
    d ξ ζ ≤ d ξ η + d η ζ := let ⟨_, _, hw⟩ := h; hw.dist_triangle ξ η ζ

lemma eq_of_dist_eq_zero (h : IsVisualMetric o a d) {ξ η : GromovBoundary o} (h0 : d ξ η = 0) :
    ξ = η := let ⟨_, _, hw⟩ := h; hw.eq_of_dist_eq_zero h0

lemma dist_eq_zero_iff (h : IsVisualMetric o a d) (ξ η : GromovBoundary o) :
    d ξ η = 0 ↔ ξ = η := let ⟨_, _, hw⟩ := h; hw.dist_eq_zero_iff ξ η

lemma dist_pos_of_ne (h : IsVisualMetric o a d) {ξ η : GromovBoundary o} (hne : ξ ≠ η) :
    0 < d ξ η := let ⟨_, _, hw⟩ := h; hw.dist_pos_of_ne hne

/-- Filter convergence characterization for an $a$-visual metric. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} (h : IsVisualMetric o a d)
    {ξs : ι → GromovBoundary o} {ξ : GromovBoundary o} :
    Tendsto ξs l (𝓝 ξ) ↔ Tendsto (fun i ↦ d (ξs i) ξ) l (𝓝 0) :=
  let ⟨_, _, hw⟩ := h; hw.tendsto_iff

/-- Open-set characterization of `instTopologicalSpaceGromovBoundary o` via $d$-balls. -/
theorem isOpen_iff (h : IsVisualMetric o a d) (s : Set (GromovBoundary o)) :
    IsOpen s ↔ ∀ ξ ∈ s, ∃ ε > 0, ∀ η, d ξ η < ε → η ∈ s := let ⟨_, _, hw⟩ := h; hw.isOpen_iff s

/-- Canonical `MetricSpace` structure on `GromovBoundary o` associated with an $a$-visual metric,
sharing the exact topology `instTopologicalSpaceGromovBoundary o`. -/
@[instance_reducible]
noncomputable def toMetricSpace (h : IsVisualMetric o a d) : MetricSpace (GromovBoundary o) :=
  MetricSpace.ofDistTopology d h.dist_self h.dist_comm h.dist_triangle h.isOpen_iff
    fun _ _ ↦ h.eq_of_dist_eq_zero

/-- The distance function of `IsVisualMetric.toMetricSpace` is definitionally `d`. -/
theorem dist_toMetricSpace (h : IsVisualMetric o a d) (ξ η : GromovBoundary o) :
    @dist (GromovBoundary o) h.toMetricSpace.toDist ξ η = d ξ η := rfl

/-- Any `MetricSpace` whose distance satisfies `Metric.IsVisualMetric` induces
`instTopologicalSpaceGromovBoundary o`. -/
theorem topologicalSpace_eq_of_metricSpace (m : MetricSpace (GromovBoundary o))
    (h : IsVisualMetric o a (@dist _ m.toDist)) :
    m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceGromovBoundary o :=
  let ⟨_, _, hw⟩ := h; hw.topologicalSpace_eq_of_metricSpace m

/-- Every qualitative $a$-visual metric makes `GromovBoundary o` a bounded metric space. -/
theorem boundedSpace (h : IsVisualMetric o a d) :
    @BoundedSpace (GromovBoundary o) h.toMetricSpace.toPseudoMetricSpace.toBornology := by
  have ⟨_, c₂, hw⟩ := h
  let _ : MetricSpace (GromovBoundary o) := h.toMetricSpace
  exact boundedSpace_iff.mpr ⟨c₂, fun ξ η ↦ hw.le_upper_const ξ η⟩

end IsVisualMetric

/-- Existence of the canonical chain-infimum visual metric with constants $(1/4, 1)$ whenever
$X$ is $\delta$-hyperbolic, $a > 0$, and $2 a \delta \le \log 2$. -/
theorem isVisualMetricWith_visualDist {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2) :
    IsVisualMetricWith o a (1 / 4) 1 (visualDist o a) :=
  ⟨ha, by norm_num, by norm_num, visualDist_comm o a, visualDist_triangle o a,
    fun ξ η ↦ ⟨quarter_mul_visualPremetric_le_visualDist hδ o ha.le haδ ξ η,
      by simpa only [one_mul] using visualDist_le_visualPremetric o a ξ η⟩⟩

/-- In a $0$-hyperbolic space, `visualDist o a` is an exact $(1, 1)$ $a$-visual metric for $a > 0$.
-/
theorem isVisualMetricWith_visualDist_of_zero (h0 : IsGromovHyperbolicWith 0 X)
    (o : X) {a : ℝ} (ha : 0 < a) : IsVisualMetricWith o a 1 1 (visualDist o a) :=
  ⟨ha, zero_lt_one, le_rfl, visualDist_comm o a, visualDist_triangle o a, fun ξ η ↦ by
    rw [visualDist_eq_visualPremetric_of_zero h0 o ha.le, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩

/-- Qualitative visual metric witness for `Metric.visualDist o a` under $2a\delta \le \log 2$. -/
theorem isVisualMetric_visualDist {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2) :
    IsVisualMetric o a (visualDist o a) :=
  (isVisualMetricWith_visualDist hδ o ha haδ).isVisualMetric

/-- Canonical `MetricSpace` on `GromovBoundary o` equipped with `visualDist o a` under
$2 a \delta \le \log 2$, sharing `instTopologicalSpaceGromovBoundary o` definitionally. -/
@[instance_reducible]
noncomputable def metricSpaceOfVisualDist {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2) :
    MetricSpace (GromovBoundary o) :=
  (isVisualMetricWith_visualDist hδ o ha haδ).toMetricSpace

/-- The distance function of `Metric.metricSpaceOfVisualDist` is definitionally
`Metric.visualDist o a`. -/
theorem dist_metricSpaceOfVisualDist {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2) (ξ η : GromovBoundary o) :
    @dist (GromovBoundary o) (metricSpaceOfVisualDist hδ o ha haδ).toDist ξ η =
      visualDist o a ξ η := rfl

/-- For every Gromov hyperbolic space $X$ and basepoint $o \in X$, there exists $a_0 > 0$ such
that `Metric.visualDist o a` is a $(1/4, 1)$ $a$-visual metric for all $a \in (0, a_0]$. -/
theorem exists_visualParam_visualDist (o : X) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      IsVisualMetricWith o a (1 / 4) 1 (visualDist o a) := by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  have hden : 0 < 2 * δ + 1 := by linarith [hδ.nonneg]
  refine ⟨Real.log 2 / (2 * δ + 1), div_pos (Real.log_pos one_lt_two) hden, fun a ha ha_le ↦ ?_⟩
  have hmul : a * (2 * δ + 1) ≤ Real.log 2 := (le_div_iff₀ hden).mp ha_le
  exact isVisualMetricWith_visualDist hδ o ha (by nlinarith [hδ.nonneg])

/-- Every Gromov hyperbolic space admits an $a$-visual metric on `Metric.GromovBoundary o`. -/
theorem exists_visualMetric (o : X) :
    ∃ (a : ℝ) (d : GromovBoundary o → GromovBoundary o → ℝ), IsVisualMetric o a d := by
  obtain ⟨a₀, ha₀, h⟩ := exists_visualParam_visualDist o
  exact ⟨a₀, visualDist o a₀, (h a₀ ha₀ le_rfl).isVisualMetric⟩

end VisualMetricPredicates

/-! ### Bi-Lipschitz equivalence, snowflake equivalence, pullback, and basepoint change -/

section BasepointShiftBasic

variable {X : Type*} [PseudoMetricSpace X]

/-- Changing the basepoint $o \mapsto o'$ shifts the Gromov product by at most
$\mathrm{dist}(o, o')$. -/
theorem abs_gromovProduct_sub_le_dist (o o' x y : X) :
    |gromovProduct o x y - gromovProduct o' x y| ≤ dist o o' := by
  rw [abs_le]
  have h1 := dist_triangle o o' x; have h2 := dist_triangle o o' y
  have h3 : dist o' x ≤ dist o o' + dist o x := by rw [dist_comm o o']; exact dist_triangle o' o x
  have h4 : dist o' y ≤ dist o o' + dist o y := by rw [dist_comm o o']; exact dist_triangle o' o y
  exact ⟨by linarith [gromovProduct_eq o x y, gromovProduct_eq o' x y],
    by linarith [gromovProduct_eq o x y, gromovProduct_eq o' x y]⟩

/-- Changing the basepoint preserves Gromov-sequence equivalence. -/
theorem GromovSeqEquiv.changeBasepoint {o : X} (o' : X) {u v : ℕ → X}
    (h : GromovSeqEquiv o u v) : GromovSeqEquiv o' u v := fun M ↦
  let ⟨N, hN⟩ := h (M + dist o o')
  ⟨N, fun m hm n hn ↦ by
    linarith [hN m hm n hn, (abs_le.mp (abs_gromovProduct_sub_le_dist o o' (u m) (v n))).2]⟩

/-- Changing the basepoint preserves Gromov-convergent sequences. -/
theorem IsGromovSeq.changeBasepoint {o : X} (o' : X) {u : ℕ → X}
    (h : IsGromovSeq o u) : IsGromovSeq o' u := GromovSeqEquiv.changeBasepoint o' h

private lemma seqPairLiminf_changeBasepoint (o o' : X) (u v : ℕ → X) :
    seqPairLiminf o u v ≤ seqPairLiminf o' u v + ENNReal.ofReal (dist o o') :=
  le_of_forall_lt_imp_le_of_dense fun _ hs ↦ by
    obtain ⟨N, hN⟩ := exists_nat_of_lt_seqPairLiminf hs
    refine tsub_le_iff_right.mp (le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦
      tsub_le_iff_right.mpr ((hN m hm n hn).le.trans ?_)⟩)
    rw [← ENNReal.ofReal_add (gromovProduct_nonneg o' (u m) (v n)) dist_nonneg]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [(abs_le.mp (abs_gromovProduct_sub_le_dist o o' (u m) (v n))).2])

end BasepointShiftBasic

section EquivalenceAndTransport

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X]

/-- Explicit bi-Lipschitz comparison between two $a$-visual metrics with the same parameter $a$. -/
theorem IsVisualMetricWith.biLipschitz_le {o : X} {a c₁ c₂ c₁' c₂' : ℝ}
    {d₁ d₂ : GromovBoundary o → GromovBoundary o → ℝ}
    (h₁ : IsVisualMetricWith o a c₁ c₂ d₁) (h₂ : IsVisualMetricWith o a c₁' c₂' d₂)
    (ξ η : GromovBoundary o) :
    (c₁' / c₂) * d₁ ξ η ≤ d₂ ξ η ∧ d₂ ξ η ≤ (c₂' / c₁) * d₁ ξ η :=
  ⟨calc (c₁' / c₂) * d₁ ξ η ≤ (c₁' / c₂) * (c₂ * visualPremetric o a ξ η) :=
          mul_le_mul_of_nonneg_left (h₁.le_upper ξ η) (div_pos h₂.pos_lower h₁.pos_upper).le
      _ = c₁' * visualPremetric o a ξ η := by field_simp [h₁.pos_upper.ne']
      _ ≤ d₂ ξ η := h₂.lower_le ξ η,
   calc d₂ ξ η ≤ c₂' * visualPremetric o a ξ η := h₂.le_upper ξ η
      _ = (c₂' / c₁) * (c₁ * visualPremetric o a ξ η) := by field_simp [h₁.pos_lower.ne']
      _ ≤ (c₂' / c₁) * d₁ ξ η :=
          mul_le_mul_of_nonneg_left (h₁.lower_le ξ η) (div_pos h₂.pos_upper h₁.pos_lower).le⟩

/-- Any two $a$-visual metrics with the same parameter $a$ are bi-Lipschitz equivalent. -/
theorem IsVisualMetric.exists_biLipschitz {o : X} {a : ℝ}
    {d₁ d₂ : GromovBoundary o → GromovBoundary o → ℝ}
    (h₁ : IsVisualMetric o a d₁) (h₂ : IsVisualMetric o a d₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ξ η : GromovBoundary o,
      C⁻¹ * d₁ ξ η ≤ d₂ ξ η ∧ d₂ ξ η ≤ C * d₁ ξ η := by
  obtain ⟨c₁, c₂, hw₁⟩ := h₁; obtain ⟨c₁', c₂', hw₂⟩ := h₂
  refine ⟨max (max (c₂ / c₁') (c₂' / c₁)) 1, le_max_right _ _, fun ξ η ↦ ?_⟩
  have hcmp := hw₁.biLipschitz_le hw₂ ξ η
  have h1 : (max (max (c₂ / c₁') (c₂' / c₁)) 1)⁻¹ ≤ c₁' / c₂ :=
    (inv_anti₀ (div_pos hw₁.pos_upper hw₂.pos_lower)
      ((le_max_left _ _).trans (le_max_left _ _))).trans_eq (inv_div c₂ c₁')
  exact ⟨(mul_le_mul_of_nonneg_right h1 (hw₁.dist_nonneg ξ η)).trans hcmp.1,
    hcmp.2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (hw₁.dist_nonneg ξ η))⟩

/-- Explicit Hölder/snowflake comparison between an $a_1$-visual metric and an $a_2$-visual metric:
$d_2(\xi, \eta) \asymp d_1(\xi, \eta)^{a_2 / a_1}$. -/
theorem IsVisualMetricWith.snowflake_le {o : X} {a₁ a₂ c₁ c₂ c₁' c₂' : ℝ}
    {d₁ d₂ : GromovBoundary o → GromovBoundary o → ℝ}
    (h₁ : IsVisualMetricWith o a₁ c₁ c₂ d₁) (h₂ : IsVisualMetricWith o a₂ c₁' c₂' d₂)
    (ξ η : GromovBoundary o) :
    (c₁' / c₂ ^ (a₂ / a₁)) * (d₁ ξ η) ^ (a₂ / a₁) ≤ d₂ ξ η ∧
      d₂ ξ η ≤ (c₂' / c₁ ^ (a₂ / a₁)) * (d₁ ξ η) ^ (a₂ / a₁) := by
  let p : ℝ := a₂ / a₁; have hp : 0 < p := div_pos h₂.pos_param h₁.pos_param
  have hc₁p : 0 < c₁ ^ p := Real.rpow_pos_of_pos h₁.pos_lower p
  have hc₂p : 0 < c₂ ^ p := Real.rpow_pos_of_pos h₁.pos_upper p
  have hv := visualPremetric_rpow_div o h₁.pos_param h₂.pos_param ξ η
  have hv0 := visualPremetric_nonneg o a₁ ξ η
  have hd_lo : c₁ ^ p * visualPremetric o a₂ ξ η ≤ (d₁ ξ η) ^ p := by
    rw [← hv, ← Real.mul_rpow h₁.pos_lower.le hv0]
    exact Real.rpow_le_rpow (mul_nonneg h₁.pos_lower.le hv0) (h₁.lower_le ξ η) hp.le
  have hd_hi : (d₁ ξ η) ^ p ≤ c₂ ^ p * visualPremetric o a₂ ξ η := by
    rw [← hv, ← Real.mul_rpow h₁.pos_upper.le hv0]
    exact Real.rpow_le_rpow (h₁.dist_nonneg ξ η) (h₁.le_upper ξ η) hp.le
  exact ⟨calc (c₁' / c₂ ^ p) * (d₁ ξ η) ^ p
        ≤ (c₁' / c₂ ^ p) * (c₂ ^ p * visualPremetric o a₂ ξ η) :=
          mul_le_mul_of_nonneg_left hd_hi (div_pos h₂.pos_lower hc₂p).le
      _ = c₁' * visualPremetric o a₂ ξ η := by field_simp [hc₂p.ne']
      _ ≤ d₂ ξ η := h₂.lower_le ξ η,
    calc d₂ ξ η ≤ c₂' * visualPremetric o a₂ ξ η := h₂.le_upper ξ η
      _ = (c₂' / c₁ ^ p) * (c₁ ^ p * visualPremetric o a₂ ξ η) := by field_simp [hc₁p.ne']
      _ ≤ (c₂' / c₁ ^ p) * (d₁ ξ η) ^ p :=
          mul_le_mul_of_nonneg_left hd_lo (div_pos h₂.pos_upper hc₁p).le⟩

/-- Any two visual metrics with parameters $a_1, a_2 > 0$ are Hölder/snowflake equivalent with
exponent $a_2 / a_1$. -/
theorem IsVisualMetric.exists_snowflake {o : X} {a₁ a₂ : ℝ}
    {d₁ d₂ : GromovBoundary o → GromovBoundary o → ℝ}
    (h₁ : IsVisualMetric o a₁ d₁) (h₂ : IsVisualMetric o a₂ d₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ξ η : GromovBoundary o,
      C⁻¹ * (d₁ ξ η) ^ (a₂ / a₁) ≤ d₂ ξ η ∧ d₂ ξ η ≤ C * (d₁ ξ η) ^ (a₂ / a₁) := by
  obtain ⟨c₁, c₂, hw₁⟩ := h₁; obtain ⟨c₁', c₂', hw₂⟩ := h₂
  let p : ℝ := a₂ / a₁; have hc₂p : 0 < c₂ ^ p := Real.rpow_pos_of_pos hw₁.pos_upper p
  refine ⟨max (max (c₂ ^ p / c₁') (c₂' / c₁ ^ p)) 1, le_max_right _ _, fun ξ η ↦ ?_⟩
  have hcmp := hw₁.snowflake_le hw₂ ξ η
  have hpow0 : 0 ≤ (d₁ ξ η) ^ p := Real.rpow_nonneg (hw₁.dist_nonneg ξ η) p
  have h1 : (max (max (c₂ ^ p / c₁') (c₂' / c₁ ^ p)) 1)⁻¹ ≤ c₁' / c₂ ^ p :=
    (inv_anti₀ (div_pos hc₂p hw₂.pos_lower)
      ((le_max_left _ _).trans (le_max_left _ _))).trans_eq (inv_div _ _)
  exact ⟨(mul_le_mul_of_nonneg_right h1 hpow0).trans hcmp.1,
    hcmp.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hpow0)⟩

/-- If $e : \partial_\infty X \simeq_t Y$ is a homeomorphism and $d_Y$ pulls back to an
$a$-visual metric, then $d_Y$ characterizes the open sets of $Y$. -/
theorem IsVisualMetric.isOpen_iff_of_homeomorph {Y : Type*} [TopologicalSpace Y] {o : X} {a : ℝ}
    (e : GromovBoundary o ≃ₜ Y) {dY : Y → Y → ℝ}
    (h : IsVisualMetric o a (fun ξ η ↦ dY (e ξ) (e η))) (s : Set Y) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dY x y < ε → y ∈ s := by
  have hpre : IsOpen s ↔ IsOpen (e ⁻¹' s) :=
    ⟨fun hs ↦ hs.preimage e.continuous, fun hs ↦ by
      have himg : e.symm ⁻¹' (e ⁻¹' s) = s := by ext x; simp
      exact himg ▸ hs.preimage e.symm.continuous⟩
  rw [hpre, h.isOpen_iff]
  refine ⟨fun ho x hx ↦ ?_, fun ho ξ hξ ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := ho (e.symm x) (by simpa using hx)
    exact ⟨ε, hε, fun y hy ↦ by simpa using hball (e.symm y) (by simpa using hy)⟩
  · obtain ⟨ε, hε, hball⟩ := ho (e ξ) hξ; exact ⟨ε, hε, fun η hη ↦ hball (e η) hη⟩

/-- Equip a topological space $Y$ homeomorphic to `GromovBoundary o` with the `MetricSpace`
structure of a pushed-forward $a$-visual metric $d_Y$, preserving the ambient topology of $Y$
definitionally. -/
@[instance_reducible]
noncomputable def IsVisualMetric.toMetricSpaceOfHomeomorph {Y : Type*} [TopologicalSpace Y]
    {o : X} {a : ℝ} (e : GromovBoundary o ≃ₜ Y) {dY : Y → Y → ℝ}
    (h : IsVisualMetric o a (fun ξ η ↦ dY (e ξ) (e η))) : MetricSpace Y :=
  MetricSpace.ofDistTopology dY
    (fun x ↦ by simpa using h.dist_self (e.symm x))
    (fun x y ↦ by simpa using h.dist_comm (e.symm x) (e.symm y))
    (fun x y z ↦ by simpa using h.dist_triangle (e.symm x) (e.symm y) (e.symm z))
    (h.isOpen_iff_of_homeomorph e)
    (fun x y h0 ↦ e.symm.injective (h.eq_of_dist_eq_zero (by simpa using h0)))

/-- The distance function of `Metric.IsVisualMetric.toMetricSpaceOfHomeomorph` is
definitionally `dY`. -/
theorem IsVisualMetric.dist_toMetricSpaceOfHomeomorph {Y : Type*} [TopologicalSpace Y]
    {o : X} {a : ℝ} (e : GromovBoundary o ≃ₜ Y) {dY : Y → Y → ℝ}
    (h : IsVisualMetric o a (fun ξ η ↦ dY (e ξ) (e η))) (x y : Y) :
    @dist Y (h.toMetricSpaceOfHomeomorph e).toDist x y = dY x y := rfl

/-- Explicit-constant variant of `Metric.IsVisualMetric.toMetricSpaceOfHomeomorph`. -/
@[instance_reducible]
noncomputable def IsVisualMetricWith.toMetricSpaceOfHomeomorph {Y : Type*} [TopologicalSpace Y]
    {o : X} {a c₁ c₂ : ℝ} (e : GromovBoundary o ≃ₜ Y) {dY : Y → Y → ℝ}
    (h : IsVisualMetricWith o a c₁ c₂ (fun ξ η ↦ dY (e ξ) (e η))) : MetricSpace Y :=
  h.isVisualMetric.toMetricSpaceOfHomeomorph e

/-- The distance function of `Metric.IsVisualMetricWith.toMetricSpaceOfHomeomorph` is
definitionally `dY`. -/
theorem IsVisualMetricWith.dist_toMetricSpaceOfHomeomorph {Y : Type*} [TopologicalSpace Y]
    {o : X} {a c₁ c₂ : ℝ} (e : GromovBoundary o ≃ₜ Y) {dY : Y → Y → ℝ}
    (h : IsVisualMetricWith o a c₁ c₂ (fun ξ η ↦ dY (e ξ) (e η))) (x y : Y) :
    @dist Y (h.toMetricSpaceOfHomeomorph e).toDist x y = dY x y := rfl

/-- Basepoint-change map on `Metric.GromovBoundary` sending each Gromov-convergent sequence to its
own equivalence class at basepoint $o'$. -/
def gromovBoundaryChangeBasepointMap (o o' : X) : GromovBoundary o → GromovBoundary o' :=
  Quotient.lift (fun a ↦ GromovBoundary.mk a.val (a.property.changeBasepoint o')) fun _ _ hab ↦
    (GromovBoundary.mk_eq_mk_iff _ _).mpr (hab.changeBasepoint o')

private lemma boundaryGromovProduct_changeBasepointMap_le (o o' : X) (ξ η : GromovBoundary o) :
    boundaryGromovProduct o ξ η ≤
      boundaryGromovProduct o' (gromovBoundaryChangeBasepointMap o o' ξ)
        (gromovBoundaryChangeBasepointMap o o' η) + ENNReal.ofReal (dist o o') := by
  rw [boundaryGromovProduct_def]
  refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hξ ↦
    iSup_le fun v ↦ iSup_le fun hv ↦ iSup_le fun hη ↦ ?_
  subst hξ; subst hη
  exact (seqPairLiminf_changeBasepoint o o' u v).trans
    (add_le_add (seqPairLiminf_le_boundaryGromovProduct (hu.changeBasepoint o')
      (hv.changeBasepoint o')) le_rfl)

/-- Continuity of `Metric.gromovBoundaryChangeBasepointMap`. -/
theorem continuous_gromovBoundaryChangeBasepointMap (o o' : X) :
    Continuous (gromovBoundaryChangeBasepointMap o o') := by
  refine continuous_iff_continuousAt.mpr fun ξ ↦ ?_
  rw [ContinuousAt, tendsto_gromovBoundary_iff, ENNReal.tendsto_nhds_top_iff_nnreal]; intro r
  have hcont : Tendsto (fun η : GromovBoundary o ↦ boundaryGromovProduct o η ξ) (𝓝 ξ) (𝓝 ⊤) :=
    tendsto_gromovBoundary_iff.mp tendsto_id
  let r' : NNReal := ⟨(r : ℝ) + dist o o', by positivity⟩
  filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.mp hcont r'] with η hη
  refine (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal (dist o o'))
    ENNReal.ofReal_ne_top).mp ?_
  have hr' : ENNReal.ofReal ((r : ℝ) + dist o o') = (r' : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg r) dist_nonneg, hr']
  exact lt_of_lt_of_le hη (boundaryGromovProduct_changeBasepointMap_le o o' η ξ)

/-- Canonical basepoint-change homeomorphism
$\partial_\infty(X, o) \simeq_t \partial_\infty(X, o')$. -/
def gromovBoundaryChangeBasepoint (o o' : X) : GromovBoundary o ≃ₜ GromovBoundary o' where
  toFun := gromovBoundaryChangeBasepointMap o o'
  invFun := gromovBoundaryChangeBasepointMap o' o
  left_inv ξ := by
    induction ξ using GromovBoundary.ind with
    | h _ hu => exact (GromovBoundary.mk_eq_mk_iff _ _).mpr hu
  right_inv ξ := by
    induction ξ using GromovBoundary.ind with
    | h _ hu => exact (GromovBoundary.mk_eq_mk_iff _ _).mpr hu
  continuous_toFun := continuous_gromovBoundaryChangeBasepointMap o o'
  continuous_invFun := continuous_gromovBoundaryChangeBasepointMap o' o

/-- Evaluation of `Metric.gromovBoundaryChangeBasepoint` in terms of
`Metric.gromovBoundaryChangeBasepointMap`. -/
theorem gromovBoundaryChangeBasepoint_apply (o o' : X) (ξ : GromovBoundary o) :
    gromovBoundaryChangeBasepoint o o' ξ = gromovBoundaryChangeBasepointMap o o' ξ := rfl

/-- Action of `Metric.gromovBoundaryChangeBasepoint` on equivalence-class representatives. -/
@[simp] theorem gromovBoundaryChangeBasepoint_mk (o o' : X) {u : ℕ → X} (hu : IsGromovSeq o u) :
    gromovBoundaryChangeBasepoint o o' (GromovBoundary.mk u hu) =
      GromovBoundary.mk u (hu.changeBasepoint o') := rfl

/-- The inverse of `Metric.gromovBoundaryChangeBasepoint o o'` is basepoint change from $o'$ to
$o$. -/
@[simp] theorem gromovBoundaryChangeBasepoint_symm (o o' : X) :
    (gromovBoundaryChangeBasepoint o o').symm = gromovBoundaryChangeBasepoint o' o := rfl

/-- Basepoint change from $o$ to $o$ is the identity homeomorphism. -/
@[simp] theorem gromovBoundaryChangeBasepoint_self (o : X) :
    gromovBoundaryChangeBasepoint o o = Homeomorph.refl (GromovBoundary o) := by
  ext ξ; induction ξ using GromovBoundary.ind with
  | h _ hu => exact (GromovBoundary.mk_eq_mk_iff _ _).mpr hu

/-- Basepoint-change homeomorphisms compose functorially. -/
@[simp] theorem gromovBoundaryChangeBasepoint_trans (o o' o'' : X) :
    (gromovBoundaryChangeBasepoint o o').trans (gromovBoundaryChangeBasepoint o' o'') =
      gromovBoundaryChangeBasepoint o o'' := by
  ext ξ; induction ξ using GromovBoundary.ind with
  | h _ hu => exact (GromovBoundary.mk_eq_mk_iff _ _).mpr (hu.changeBasepoint o'')

/-- Boundary Gromov product shifts by at most `ENNReal.ofReal (dist o o')` under basepoint change.
-/
theorem boundaryGromovProduct_le_changeBasepoint (o o' : X) (ξ η : GromovBoundary o) :
    boundaryGromovProduct o ξ η ≤
      boundaryGromovProduct o' (gromovBoundaryChangeBasepoint o o' ξ)
        (gromovBoundaryChangeBasepoint o o' η) + ENNReal.ofReal (dist o o') :=
  boundaryGromovProduct_changeBasepointMap_le o o' ξ η

/-- Multiplicative comparison of `Metric.visualPremetric` under basepoint change for $a \ge 0$. -/
theorem visualPremetric_changeBasepoint_le (o o' : X) {a : ℝ} (ha : 0 ≤ a)
    (ξ η : GromovBoundary o) :
    Real.exp (-a * dist o o') * visualPremetric o a ξ η ≤
      visualPremetric o' a (gromovBoundaryChangeBasepoint o o' ξ)
        (gromovBoundaryChangeBasepoint o o' η) ∧
    visualPremetric o' a (gromovBoundaryChangeBasepoint o o' ξ)
        (gromovBoundaryChangeBasepoint o o' η) ≤
      Real.exp (a * dist o o') * visualPremetric o a ξ η := by
  have h1 := expNegMulENNReal_anti ha (boundaryGromovProduct_le_changeBasepoint o o' ξ η)
  rw [expNegMulENNReal_add_ofReal a _ dist_nonneg] at h1
  have h2 := expNegMulENNReal_anti ha
    (boundaryGromovProduct_le_changeBasepoint o' o
      (gromovBoundaryChangeBasepoint o o' ξ) (gromovBoundaryChangeBasepoint o o' η))
  rw [expNegMulENNReal_add_ofReal a _ dist_nonneg, _root_.dist_comm o' o] at h2
  have hsymm : ∀ ζ : GromovBoundary o,
      gromovBoundaryChangeBasepoint o' o (gromovBoundaryChangeBasepoint o o' ζ) = ζ :=
    fun ζ ↦ (gromovBoundaryChangeBasepoint o o').symm_apply_apply ζ
  rw [hsymm ξ, hsymm η] at h2
  have hexp : Real.exp (a * dist o o') * Real.exp (-a * dist o o') = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  constructor
  · exact h2
  · calc visualPremetric o' a (gromovBoundaryChangeBasepoint o o' ξ)
            (gromovBoundaryChangeBasepoint o o' η)
        = Real.exp (a * dist o o') * (Real.exp (-a * dist o o') *
            visualPremetric o' a (gromovBoundaryChangeBasepoint o o' ξ)
              (gromovBoundaryChangeBasepoint o o' η)) := by rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp (a * dist o o') * visualPremetric o a ξ η :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- Quantitative invariance of `Metric.IsVisualMetricWith` under change of basepoint. -/
theorem IsVisualMetricWith.changeBasepoint {o : X} (o' : X) {a c₁ c₂ : ℝ}
    {d : GromovBoundary o → GromovBoundary o → ℝ} (h : IsVisualMetricWith o a c₁ c₂ d) :
    IsVisualMetricWith o' a (c₁ * Real.exp (-a * dist o o')) (c₂ * Real.exp (a * dist o o'))
      (fun ξ η ↦ d (gromovBoundaryChangeBasepoint o' o ξ)
        (gromovBoundaryChangeBasepoint o' o η)) := by
  have hexp_le : Real.exp (-a * dist o o') ≤ Real.exp (a * dist o o') :=
    Real.exp_le_exp.mpr (by nlinarith [h.pos_param, _root_.dist_nonneg (x := o) (y := o')])
  refine ⟨h.pos_param, mul_pos h.pos_lower (Real.exp_pos _),
    mul_le_mul h.lower_le_upper hexp_le (Real.exp_pos _).le h.pos_upper.le,
    fun _ _ ↦ h.dist_comm _ _, fun _ _ _ ↦ h.dist_triangle _ _ _, fun ξ η ↦ ?_⟩
  have hcmp := visualPremetric_changeBasepoint_le o' o h.pos_param.le ξ η
  rw [_root_.dist_comm o' o] at hcmp
  exact ⟨by
    calc c₁ * Real.exp (-a * dist o o') * visualPremetric o' a ξ η
        = c₁ * (Real.exp (-a * dist o o') * visualPremetric o' a ξ η) := by ring
      _ ≤ c₁ * visualPremetric o a (gromovBoundaryChangeBasepoint o' o ξ)
            (gromovBoundaryChangeBasepoint o' o η) :=
          mul_le_mul_of_nonneg_left hcmp.1 h.pos_lower.le
      _ ≤ d _ _ := h.lower_le _ _,
    by
    calc d (gromovBoundaryChangeBasepoint o' o ξ) (gromovBoundaryChangeBasepoint o' o η)
        ≤ c₂ * visualPremetric o a (gromovBoundaryChangeBasepoint o' o ξ)
            (gromovBoundaryChangeBasepoint o' o η) := h.le_upper _ _
      _ ≤ c₂ * (Real.exp (a * dist o o') * visualPremetric o' a ξ η) :=
          mul_le_mul_of_nonneg_left hcmp.2 h.pos_upper.le
      _ = c₂ * Real.exp (a * dist o o') * visualPremetric o' a ξ η := by ring⟩

/-- The property of being an $a$-visual metric is independent of the choice of basepoint. -/
theorem isVisualMetric_changeBasepoint_iff (o o' : X) {a : ℝ}
    (d : GromovBoundary o → GromovBoundary o → ℝ) :
    IsVisualMetric o a d ↔
      IsVisualMetric o' a (fun ξ η ↦ d (gromovBoundaryChangeBasepoint o' o ξ)
        (gromovBoundaryChangeBasepoint o' o η)) := by
  refine ⟨fun ⟨_, _, h⟩ ↦ (h.changeBasepoint o').isVisualMetric, fun ⟨_, _, h⟩ ↦ ?_⟩
  refine ((h.changeBasepoint o).congr fun ξ η ↦ ?_).isVisualMetric
  have h1 : gromovBoundaryChangeBasepoint o' o (gromovBoundaryChangeBasepoint o o' ξ) = ξ :=
    (gromovBoundaryChangeBasepoint o o').symm_apply_apply ξ
  have h2 : gromovBoundaryChangeBasepoint o' o (gromovBoundaryChangeBasepoint o o' η) = η :=
    (gromovBoundaryChangeBasepoint o o').symm_apply_apply η
  change d _ _ = d ξ η; rw [h1, h2]

end EquivalenceAndTransport

/-! ### Completeness, complete metrizability, and compactness -/

section CompletenessAndCompactness

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X]

private lemma ofReal_lt_extGromovProduct_of_min {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {z w t : GromovCompactification o} {r : ℝ} (hr : 0 ≤ r)
    (h1 : ENNReal.ofReal (r + 2 * δ) < extGromovProduct o z w)
    (h2 : ENNReal.ofReal (r + 2 * δ) < extGromovProduct o w t) :
    ENNReal.ofReal r < extGromovProduct o z t := by
  refine (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal (2 * δ))
    ENNReal.ofReal_ne_top).mp ?_
  rw [← ENNReal.ofReal_add hr (by linarith [hδ.nonneg])]
  exact lt_of_lt_of_le (lt_min h1 h2) (min_extGromovProduct_le hδ o z w t)

/-- Every $a$-visual metric on `Metric.GromovBoundary o` is automatically complete, without any
properness, geodesic, or completeness assumption on $X$. -/
theorem IsVisualMetricWith.completeSpace {o : X} {a c₁ c₂ : ℝ}
    {d : GromovBoundary o → GromovBoundary o → ℝ} (h : IsVisualMetricWith o a c₁ c₂ d) :
    @CompleteSpace (GromovBoundary o) h.toMetricSpace.toUniformSpace := by
  let _ : MetricSpace (GromovBoundary o) := h.toMetricSpace
  refine Metric.complete_of_cauchySeq_tendsto fun ξ hcauchy ↦ ?_
  classical
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  have hgp_cauchy : ∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ENNReal.ofReal M < boundaryGromovProduct o (ξ m) (ξ n) := fun M ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy _
      (mul_pos h.pos_lower (Real.exp_pos (-a * max M 0)))
    refine ⟨N, fun m hm n hn ↦ by_contra fun hle ↦ ?_⟩
    have hanti := expNegMulENNReal_anti h.pos_param.le
      ((le_of_not_gt hle).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
    rw [expNegMulENNReal_ofReal a (le_max_right M 0)] at hanti
    exact (hN m hm n hn).not_ge
      ((mul_le_mul_of_nonneg_left hanti h.pos_lower.le).trans (h.lower_le _ _))
  have hex : ∀ n : ℕ, ∃ x : X, ENNReal.ofReal (n : ℝ) <
      extGromovProduct o (.inl o x) (.inr o (ξ n)) := fun n ↦ by
    obtain ⟨u, hu, hrep⟩ := (ξ n).exists_rep
    obtain ⟨k, hk⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_top_iff_nat.mp
      (tendsto_inr_iff.mp (hrep ▸ tendsto_inl_mk hu)) n)
    exact ⟨u k, by simpa only [ENNReal.ofReal_natCast] using hk k le_rfl⟩
  let x : ℕ → X := fun n ↦ Classical.choose (hex n)
  have hx := fun n ↦ Classical.choose_spec (hex n)
  have hx_seq : IsGromovSeq o x := fun M ↦ by
    let M0 : ℝ := max M 0
    obtain ⟨N₁, hN₁⟩ := hgp_cauchy (M0 + 1 + 2 * δ + 2 * δ)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (M0 + 1 + 2 * δ + 2 * δ)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm1 := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
      (hN₂.trans (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hm)))) (hx m)
    have hmn : ENNReal.ofReal (M0 + 1 + 2 * δ + 2 * δ) <
        extGromovProduct o (.inr o (ξ m)) (.inr o (ξ n)) := by
      rw [extGromovProduct_inr_inr]
      exact hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have hn1 : ENNReal.ofReal (M0 + 1 + 2 * δ + 2 * δ) <
        extGromovProduct o (.inr o (ξ n)) (.inl o (x n)) := by
      rw [extGromovProduct_comm]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
        (hN₂.trans (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)))) (hx n)
    have hmid := ofReal_lt_extGromovProduct_of_min hδ
      (by linarith [le_max_right M 0, hδ.nonneg]) hm1 hmn
    have hfin := ofReal_lt_extGromovProduct_of_min hδ
      (by linarith [le_max_right M 0]) hmid
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])) hn1)
    rw [extGromovProduct_inl_inl] at hfin
    exact by_contra fun hlt ↦ hfin.not_ge
      (ENNReal.ofReal_le_ofReal (by linarith [le_of_not_ge hlt, le_max_left M 0]))
  refine ⟨GromovBoundary.mk x hx_seq, tendsto_gromovBoundary_iff.mpr
    (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_)⟩
  let r' : NNReal := ⟨(r : ℝ) + 1 + 2 * δ, by linarith [NNReal.coe_nonneg r, hδ.nonneg]⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (tendsto_inr_iff.mp (tendsto_inl_mk hx_seq))) r')
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((r : ℝ) + 1 + 2 * δ)
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : ENNReal.ofReal ((r : ℝ) + 1 + 2 * δ) <
      extGromovProduct o (.inl o (x n)) (.inr o (GromovBoundary.mk x hx_seq)) := by
    have h' := hN₁ n ((le_max_left _ _).trans hn); change (r' : ℝ≥0∞) < _ at h'
    rwa [← ENNReal.ofReal_coe_nnreal (p := r')] at h'
  have h2 : ENNReal.ofReal ((r : ℝ) + 1 + 2 * δ) <
      extGromovProduct o (.inr o (ξ n)) (.inl o (x n)) := by
    rw [extGromovProduct_comm]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
      (hN₂.trans (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)))) (hx n)
  have hlt := ofReal_lt_extGromovProduct_of_min hδ (by linarith [NNReal.coe_nonneg r]) h2 h1
  rw [extGromovProduct_inr_inr] at hlt
  refine lt_trans ?_ hlt
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [NNReal.coe_nonneg r])).mpr (by linarith)

/-- Every qualitative $a$-visual metric on `Metric.GromovBoundary o` is complete. -/
theorem IsVisualMetric.completeSpace {o : X} {a : ℝ}
    {d : GromovBoundary o → GromovBoundary o → ℝ} (h : IsVisualMetric o a d) :
    @CompleteSpace (GromovBoundary o) h.toMetricSpace.toUniformSpace := by
  have ⟨_, _, hw⟩ := h
  have hm : hw.toMetricSpace = h.toMetricSpace := MetricSpace.ext rfl
  exact hm ▸ hw.completeSpace

/-- The Gromov boundary of every Gromov hyperbolic pseudometric space is completely metrizable. -/
instance instIsCompletelyMetrizableSpaceGromovBoundary (o : X) :
    IsCompletelyMetrizableSpace (GromovBoundary o) := by
  obtain ⟨a₀, ha₀, h⟩ := exists_visualParam_visualDist o
  exact ⟨(h a₀ ha₀ le_rfl).toMetricSpace, rfl, (h a₀ ha₀ le_rfl).completeSpace⟩

/-- The Gromov boundary of every Gromov hyperbolic pseudometric space is metrizable. -/
instance instMetrizableSpaceGromovBoundary (o : X) : MetrizableSpace (GromovBoundary o) :=
  inferInstance

/-- Compactness of `Metric.GromovBoundary o` for proper, roughly star-geodesic Gromov hyperbolic
spaces (obtained by combining metrizability with sequential compactness). -/
theorem compactSpace_gromovBoundary [ProperSpace X] {o : X} {c : ℝ}
    (hc : IsRoughlyGeodesicFromWith o c) : CompactSpace (GromovBoundary o) :=
  compactSpace_iff_seqCompactSpace.mpr (seqCompactSpace_gromovBoundary hc)

/-- Compactness instance for `Metric.GromovBoundary` under properness and rough radial geodesics
from $o$. -/
instance instCompactSpaceGromovBoundary [ProperSpace X] (o : X) [IsRoughlyGeodesicFrom o] :
    CompactSpace (GromovBoundary o) :=
  compactSpace_iff_seqCompactSpace.mpr (instSeqCompactSpaceGromovBoundary o)

end CompletenessAndCompactness

/-! ### Nontrivial witnesses and contrast examples -/

section Examples

/-- The positive-infinity point $+\infty$ in `Metric.GromovBoundary (0 : ℝ)`. -/
def posInfReal : GromovBoundary (0 : ℝ) :=
  GromovBoundary.mk (fun n : ℕ ↦ (n : ℝ)) isGromovSeq_nat_real

/-- The negative-infinity point $-\infty$ in `Metric.GromovBoundary (0 : ℝ)`. -/
def negInfReal : GromovBoundary (0 : ℝ) :=
  GromovBoundary.mk (fun n : ℕ ↦ -(n : ℝ)) isGromovSeq_neg_nat_real

/-- The two boundary points $+\infty$ and $-\infty$ of $\mathbb{R}$ are distinct. -/
theorem posInfReal_ne_negInfReal : posInfReal ≠ negInfReal :=
  fun h ↦ not_gromovSeqEquiv_nat_neg_nat_real ((GromovBoundary.mk_eq_mk_iff _ _).mp h)

/-- The boundary Gromov product between $+\infty$ and $-\infty$ in $\mathbb{R}$ is $0$. -/
@[simp] theorem boundaryGromovProduct_posInfReal_negInfReal :
    boundaryGromovProduct (0 : ℝ) posInfReal negInfReal = 0 := by
  have hle := boundaryGromovProduct_le_seqPairLiminf_add isGromovHyperbolicWith_zero_real
    isGromovSeq_nat_real isGromovSeq_neg_nat_real
  have hgp : ∀ m n : ℕ, gromovProduct (0 : ℝ) (m : ℝ) (-(n : ℝ)) = 0 := fun m n ↦ by
    simp only [gromovProduct_eq, Real.dist_eq, zero_sub, sub_neg_eq_add, zero_add, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + (n : ℝ))]
    ring
  have h0 : seqPairLiminf (0 : ℝ) (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ -(n : ℝ)) = 0 :=
    le_antisymm (iSup_le fun N ↦ (iInf_le_of_le N (iInf_le _ le_rfl)).trans <|
      (iInf_le_of_le N (iInf_le _ le_rfl)).trans (by simp [hgp N N])) bot_le
  change boundaryGromovProduct (0 : ℝ) posInfReal negInfReal ≤ _ at hle
  rw [h0, mul_zero, ENNReal.ofReal_zero, add_zero] at hle
  exact le_antisymm hle bot_le

/-- The visual premetric between $+\infty$ and $-\infty$ in $\mathbb{R}$ equals $1$. -/
@[simp] theorem visualPremetric_posInfReal_negInfReal (a : ℝ) :
    visualPremetric (0 : ℝ) a posInfReal negInfReal = 1 := by simp [visualPremetric]

/-- On $\mathbb{R}$, the canonical visual distance between $+\infty$ and $-\infty$ equals $1$ for
every $a \ge 0$ (nontrivial positive-distance witness). -/
theorem visualDist_posInfReal_negInfReal {a : ℝ} (ha : 0 ≤ a) :
    visualDist (0 : ℝ) a posInfReal negInfReal = 1 := by
  rw [visualDist_eq_visualPremetric_of_zero isGromovHyperbolicWith_zero_real 0 ha,
    visualPremetric_posInfReal_negInfReal]

/-- Positive witness: on $\mathbb{R}$, `Metric.visualDist 0 a` is an exact $(1, 1)$ $a$-visual
metric for every $a > 0$. -/
theorem isVisualMetricWith_visualDist_real {a : ℝ} (ha : 0 < a) :
    IsVisualMetricWith (0 : ℝ) a 1 1 (visualDist (0 : ℝ) a) :=
  isVisualMetricWith_visualDist_of_zero isGromovHyperbolicWith_zero_real 0 ha

/-- Negative witness on $\mathbb{R}$: the zero function is never an $a$-visual metric. -/
theorem not_isVisualMetric_zero_real (a : ℝ) :
    ¬ IsVisualMetric (0 : ℝ) a (fun _ _ ↦ 0) := fun h ↦
  posInfReal_ne_negInfReal (h.eq_of_dist_eq_zero rfl)

/-- Negative parameter witness: no function on `GromovBoundary (0 : ℝ)` is an $a$-visual metric
for $a \le 0$. -/
theorem not_isVisualMetric_nonpos_real {a : ℝ} (ha : a ≤ 0)
    (d : GromovBoundary (0 : ℝ) → GromovBoundary (0 : ℝ) → ℝ) :
    ¬ IsVisualMetric (0 : ℝ) a d := fun h ↦ ha.not_gt h.pos_param

/-- Negative symmetry witness on $\mathbb{R}$: a function satisfying $\rho \le d \le 2\rho$ can
fail `Metric.IsVisualMetric` if it is not symmetric. -/
theorem exists_asymmetric_sandwich_not_isVisualMetric_real (a : ℝ) :
    ∃ d : GromovBoundary (0 : ℝ) → GromovBoundary (0 : ℝ) → ℝ,
      (∀ ξ η, visualPremetric (0 : ℝ) a ξ η ≤ d ξ η ∧
        d ξ η ≤ 2 * visualPremetric (0 : ℝ) a ξ η) ∧
      ¬ IsVisualMetric (0 : ℝ) a d := by
  classical
  let d : GromovBoundary (0 : ℝ) → GromovBoundary (0 : ℝ) → ℝ := fun ξ η ↦
    if ξ = posInfReal ∧ η = negInfReal then 2 else visualPremetric (0 : ℝ) a ξ η
  refine ⟨d, fun ξ η ↦ ?_, fun h ↦ ?_⟩
  · dsimp only [d]; split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩; rw [visualPremetric_posInfReal_negInfReal]; norm_num
    · exact ⟨le_rfl, by linarith [visualPremetric_nonneg (0 : ℝ) a ξ η]⟩
  · have hcomm := h.dist_comm posInfReal negInfReal
    have h1 : d posInfReal negInfReal = 2 := by simp [d]
    have h2 : d negInfReal posInfReal = 1 := by
      rw [show d negInfReal posInfReal = visualPremetric (0 : ℝ) a negInfReal posInfReal by
        simp [d, posInfReal_ne_negInfReal.symm], visualPremetric_comm,
        visualPremetric_posInfReal_negInfReal]
    linarith

/-- Contrast witness on the bounded discrete metric space `Bool`: because `GromovBoundary false`
is empty, even the identically zero function vacuously satisfies `Metric.IsVisualMetricWith` for
every $a > 0$. -/
theorem exists_metricSpace_bool_isVisualMetric_zero {a : ℝ} (ha : 0 < a) :
    ∃ (m : MetricSpace Bool) (h : @IsGromovHyperbolic Bool m.toPseudoMetricSpace),
      @IsVisualMetricWith Bool m.toPseudoMetricSpace h false a 1 1 (fun _ _ ↦ 0) := by
  obtain ⟨m, h, hempty⟩ := exists_metricSpace_bool_isEmpty_gromovBoundary
  let _ : MetricSpace Bool := m
  exact ⟨m, h, ha, zero_lt_one, le_rfl, fun ξ ↦ hempty.elim ξ, fun ξ ↦ hempty.elim ξ,
    fun ξ ↦ hempty.elim ξ⟩

end Examples

end Metric
