module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countable Sum F-Metrics, Cofinal Seminorm Towers, and Topological Vector Space Structure

Given a countable family of pseudometrics `d : ℕ → X → X → ℝ` separating points of `X`, the
Fréchet–Urysohn bounded-sum distance
`countableSumDist d x y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (d n x y / (1 + d n x y))`
endows `X` with a canonical metric `countableSumMetricSpace` of diameter at most `1` whose
convergence, Cauchy sequences, completeness, and topological vector space operations are governed
termwise by `d`:

1. **Scalar helper and bounded-sum metric**: `div_one_add_le_div_one_add_add` establishes the
   triangle inequality for `t ↦ t / (1 + t)` on `[0, ∞)`, yielding nonnegativity, `[0, 1]`
   bounds, symmetry, point-separation, the triangle inequality, and the `@[instance_reducible]`
   metric structure `countableSumMetricSpace` (kept non-instance to avoid typeclass diamonds).
2. **Convergence, cofinal towers, and completeness**: `tendsto_countableSumMetric_iff`
   characterizes filter convergence as `d n (u i) x → 0` for all `n`,
   `tendsto_countableSumMetric_of_cofinal` extends this to monotone preorder-indexed families
   `M : ι → X → X → ℝ` along any cofinal sequence `p : ℕ → ι`,
   `countableSumMetricSpace_uniformSpace_eq_of_cofinal` and
   `countableSumMetricSpace_topologicalSpace_eq_of_cofinal` show that any two cofinal sequences
   induce the same uniform and topological structures, and `cauchySeq_countableSumMetric_iff` and
   `completeSpace_countableSumMetric` characterize Cauchy sequences and completeness.
3. **Topological vector space structure**: under translation invariance
   `d n (x + z) (y + z) = d n x y`, `isTopologicalAddGroup_countableSumMetric` and
   `continuousAdd_countableSumMetric` establish continuous addition and negation, and
   `continuousSMul_countableSumMetric` establishes `ContinuousSMul` over any `NormedField 𝕜`
   from continuity of `d n (c • x) 0` at `(0, 0)`, along `c → 0`, and along `x → 0`.
4. **Witnesses**: on `ℕ → ℝ` with `d n x y = |x n - y n|`, `countableSumMetricSpace` is complete
   and forms a topological vector space over `ℝ`, while on `ℝ × ℝ` with `d _ x y = |x.1 - y.1|`,
   distinct points have `countableSumDist d x y = 0` without `hd_eq`.

## Main declarations

- `Metric.div_one_add_le_div_one_add_add`.
- `Metric.countableSumDist`, `Metric.countableSumDist_def`, `Metric.countableSumDist_summable`,
  `Metric.countableSumDist_self`, `Metric.countableSumDist_nonneg`,
  `Metric.countableSumDist_le_one`, `Metric.countableSumDist_comm`,
  `Metric.term_le_countableSumDist`, `Metric.countableSumDist_eq_zero_iff`,
  `Metric.countableSumDist_triangle`, `Metric.countableSumDist_le_add_pow`.
- `Metric.countableSumMetricSpace`, `Metric.countableSumMetricSpace_def`,
  `Metric.countableSumMetricSpace_dist_eq`.
- `Metric.tendsto_countableSumMetric_iff`, `Metric.eq_of_cofinal_eq_zero`,
  `Metric.tendsto_countableSumMetric_of_cofinal`,
  `Metric.countableSumMetricSpace_uniformSpace_eq_of_cofinal`,
  `Metric.countableSumMetricSpace_topologicalSpace_eq_of_cofinal`.
- `Metric.cauchySeq_countableSumMetric_iff`, `Metric.completeSpace_countableSumMetric`.
- `Metric.isTopologicalAddGroup_countableSumMetric`, `Metric.continuousAdd_countableSumMetric`,
  `Metric.continuousSMul_countableSumMetric`.
- `Metric.completeSpace_countableSumMetric_piReal`,
  `Metric.continuousAdd_countableSumMetric_piReal`,
  `Metric.continuousSMul_countableSumMetric_piReal`, `Metric.exists_ne_countableSumDist_eq_zero`.

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology Uniformity

namespace Metric

/-! ### Scalar helper and bounded-sum metric -/

section CountableSumDist

/-- Subadditivity of `t ↦ t / (1 + t)` on `[0, ∞)`: if `0 ≤ a, b, c` and `a ≤ b + c`, then
`a / (1 + a) ≤ b / (1 + b) + c / (1 + c)`. -/
theorem div_one_add_le_div_one_add_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ b + c) : a / (1 + a) ≤ b / (1 + b) + c / (1 + c) := by
  have h1 : a / (1 + a) ≤ (b + c) / (1 + (b + c)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc
    a / (1 + a) ≤ (b + c) / (1 + (b + c)) := h1
    _ = b / (1 + (b + c)) + c / (1 + (b + c)) := add_div b c (1 + (b + c))
    _ ≤ b / (1 + b) + c / (1 + c) := add_le_add
      (div_le_div_of_nonneg_left hb (by linarith) (by linarith))
      (div_le_div_of_nonneg_left hc (by linarith) (by linarith))

private lemma div_one_add_lt_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (1 + a) < b / (1 + b) ↔ a < b := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

private lemma summable_half_pow : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  simp only [pow_succ', tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma sum_range_half_pow_le_one (N : ℕ) :
    (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1)) ≤ 1 :=
  (summable_half_pow.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)).trans_eq
    tsum_half_pow

/-- The Fréchet–Urysohn bounded countable-sum distance induced by a sequence of real-valued
functions `d : ℕ → X → X → ℝ`. -/
noncomputable def countableSumDist {X : Type*} (d : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (d n x y / (1 + d n x y))

/-- Definitional unfolding of `Metric.countableSumDist`. -/
theorem countableSumDist_def {X : Type*} (d : ℕ → X → X → ℝ) (x y : X) :
    countableSumDist d x y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (d n x y / (1 + d n x y)) :=
  rfl

/-- Summability of the defining series of `Metric.countableSumDist`. -/
theorem countableSumDist_summable {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (x y : X) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (d n x y / (1 + d n x y)) :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (div_nonneg (hd_nn n x y) (by linarith [hd_nn n x y])))
    (fun n ↦ mul_le_of_le_one_right (by positivity)
      (div_le_one_of_le₀ (by linarith [hd_nn n x y]) (by linarith [hd_nn n x y])))
    summable_half_pow

@[simp, grind =]
theorem countableSumDist_self {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_self : ∀ n x, d n x x = 0) (x : X) :
    countableSumDist d x x = 0 := by
  simp only [countableSumDist_def, hd_self, zero_div, mul_zero, tsum_zero]

/-- Nonnegativity of `Metric.countableSumDist`. -/
theorem countableSumDist_nonneg {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (x y : X) :
    0 ≤ countableSumDist d x y :=
  tsum_nonneg fun n ↦
    mul_nonneg (by positivity) (div_nonneg (hd_nn n x y) (by linarith [hd_nn n x y]))

/-- `Metric.countableSumDist` is bounded above by `1`. -/
theorem countableSumDist_le_one {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (x y : X) :
    countableSumDist d x y ≤ 1 := by
  calc
    countableSumDist d x y ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
      (countableSumDist_summable d hd_nn x y).tsum_le_tsum (fun n ↦
        mul_le_of_le_one_right (by positivity)
          (div_le_one_of_le₀ (by linarith [hd_nn n x y]) (by linarith [hd_nn n x y])))
        summable_half_pow
    _ = 1 := tsum_half_pow

/-- Symmetry of `Metric.countableSumDist`. -/
theorem countableSumDist_comm {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_symm : ∀ n x y, d n x y = d n y x) (x y : X) :
    countableSumDist d x y = countableSumDist d y x := by
  simp only [countableSumDist_def, hd_symm]

/-- Each weighted term `(1 / 2) ^ (n + 1) * (d n x y / (1 + d n x y))` is bounded above by
`Metric.countableSumDist d x y`. -/
theorem term_le_countableSumDist {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (n : ℕ) (x y : X) :
    (1 / 2 : ℝ) ^ (n + 1) * (d n x y / (1 + d n x y)) ≤ countableSumDist d x y :=
  (countableSumDist_summable d hd_nn x y).le_tsum n fun k _ ↦
    mul_nonneg (by positivity) (div_nonneg (hd_nn k x y) (by linarith [hd_nn k x y]))

/-- Separation of points for `Metric.countableSumDist`. -/
theorem countableSumDist_eq_zero_iff {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y) {x y : X} :
    countableSumDist d x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ hd_eq x y fun n ↦ ?_, fun h ↦ h ▸ countableSumDist_self d hd_self x⟩
  have hterm : (1 / 2 : ℝ) ^ (n + 1) * (d n x y / (1 + d n x y)) = 0 :=
    le_antisymm ((term_le_countableSumDist d hd_nn n x y).trans_eq h)
      (mul_nonneg (by positivity) (div_nonneg (hd_nn n x y) (by linarith [hd_nn n x y])))
  rcases mul_eq_zero.mp hterm with hpow | hdiv
  · exact absurd hpow (by positivity)
  · rcases div_eq_zero_iff.mp hdiv with hd0 | hden
    · exact hd0
    · linarith [hd_nn n x y]

/-- Triangle inequality for `Metric.countableSumDist`. -/
theorem countableSumDist_triangle {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (x y z : X) :
    countableSumDist d x z ≤ countableSumDist d x y + countableSumDist d y z := by
  rw [countableSumDist_def, countableSumDist_def, countableSumDist_def,
    ← (countableSumDist_summable d hd_nn x y).tsum_add (countableSumDist_summable d hd_nn y z)]
  refine (countableSumDist_summable d hd_nn x z).tsum_le_tsum (fun n ↦ ?_)
    ((countableSumDist_summable d hd_nn x y).add (countableSumDist_summable d hd_nn y z))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (div_one_add_le_div_one_add_add (hd_nn n x z) (hd_nn n x y) (hd_nn n y z) (hd_tri n x y z))
    (by positivity)

/-- Prefix bound for `Metric.countableSumDist`: if `d n x y ≤ δ` for all `n < N` (with `0 ≤ δ`),
then `countableSumDist d x y ≤ δ + (1 / 2) ^ N`. -/
theorem countableSumDist_le_add_pow {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (x y : X)
    (h : ∀ n < N, d n x y ≤ δ) :
    countableSumDist d x y ≤ δ + (1 / 2 : ℝ) ^ N := by
  have hs := countableSumDist_summable d hd_nn x y
  rw [countableSumDist_def, ← hs.sum_add_tsum_nat_add N]
  have hhead :
      ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * (d n x y / (1 + d n x y)) ≤ δ := by
    calc
      ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * (d n x y / (1 + d n x y))
          ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * δ :=
        Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
          ((div_le_self (hd_nn n x y) (by linarith [hd_nn n x y])).trans
            (h n (Finset.mem_range.mp hn))) (by positivity)
      _ = (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1)) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (sum_range_half_pow_le_one N) hδ
      _ = δ := one_mul δ
  have htail :
      (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) * (d (k + N) x y / (1 + d (k + N) x y))) ≤
        (1 / 2 : ℝ) ^ N := by
    calc
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) * (d (k + N) x y / (1 + d (k + N) x y))
          ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) := by
        refine ((summable_nat_add_iff N).2 hs).tsum_le_tsum (fun k ↦ ?_)
          (summable_half_pow.mul_left _)
        have hpow_eq : (1 / 2 : ℝ) ^ (k + N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_eq]
        exact mul_le_of_le_one_right (by positivity)
          (div_le_one_of_le₀ (by linarith [hd_nn (k + N) x y]) (by linarith [hd_nn (k + N) x y]))
      _ = (1 / 2 : ℝ) ^ N * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := tsum_mul_left
      _ = (1 / 2 : ℝ) ^ N := by rw [tsum_half_pow, mul_one]
  exact add_le_add hhead htail

end CountableSumDist

/-! ### Metric space structure, convergence, cofinality, and completeness -/

section CountableSumMetric

/-- The `MetricSpace` structure on `X` induced by `Metric.countableSumDist d`. Kept as a
non-instance definition so callers can avoid global typeclass diamonds. -/
@[instance_reducible]
noncomputable def countableSumMetricSpace {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_symm : ∀ n x y, d n x y = d n y x)
    (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y) : MetricSpace X where
  dist := countableSumDist d
  dist_self := countableSumDist_self d hd_self
  dist_comm := countableSumDist_comm d hd_symm
  dist_triangle := countableSumDist_triangle d hd_nn hd_tri
  eq_of_dist_eq_zero := (countableSumDist_eq_zero_iff d hd_nn hd_self hd_eq).mp

/-- Definitional unfolding of `Metric.countableSumMetricSpace`. -/
theorem countableSumMetricSpace_def {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_symm : ∀ n x y, d n x y = d n y x)
    (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y) :
    countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri hd_eq =
      { dist := countableSumDist d
        dist_self := countableSumDist_self d hd_self
        dist_comm := countableSumDist_comm d hd_symm
        dist_triangle := countableSumDist_triangle d hd_nn hd_tri
        eq_of_dist_eq_zero := (countableSumDist_eq_zero_iff d hd_nn hd_self hd_eq).mp } :=
  rfl

@[simp]
theorem countableSumMetricSpace_dist_eq {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_symm : ∀ n x y, d n x y = d n y x)
    (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y) (x y : X) :
    @dist X (countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri hd_eq).toDist x y =
      countableSumDist d x y :=
  rfl

private lemma lt_of_countableSumDist_lt {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x y : X}
    (h : countableSumDist d x y < (1 / 2 : ℝ) ^ (n + 1) * (ε / (1 + ε))) :
    d n x y < ε := by
  have hterm :
      (1 / 2 : ℝ) ^ (n + 1) * (d n x y / (1 + d n x y)) <
        (1 / 2 : ℝ) ^ (n + 1) * (ε / (1 + ε)) :=
    (term_le_countableSumDist d hd_nn n x y).trans_lt h
  exact (div_one_add_lt_iff (hd_nn n x y) hε.le).1 (lt_of_mul_lt_mul_left hterm (by positivity))

/-- Filter convergence in `Metric.countableSumMetricSpace` is equivalent to coordinatewise
convergence `d n (u i) x → 0` for every `n : ℕ`. -/
theorem tendsto_countableSumMetric_iff {X ι : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_symm : ∀ n x y, d n x y = d n y x)
    (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y)
    {u : ι → X} {l : Filter ι} {x : X} :
    Filter.Tendsto u l
        (@nhds X
          (countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri
            hd_eq).toUniformSpace.toTopologicalSpace x) ↔
      ∀ n : ℕ, Filter.Tendsto (fun i ↦ d n (u i) x) l (𝓝 0) := by
  let _ : MetricSpace X := countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri hd_eq
  rw [Metric.tendsto_nhds]
  constructor
  · intro hu n
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine (hu _ (by positivity : 0 < (1 / 2 : ℝ) ^ (n + 1) * (ε / (1 + ε)))).mono fun i hi ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn n (u i) x)]
    exact lt_of_countableSumDist_lt d hd_nn hε hi
  · intro hu ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hfin : ∀ᶠ i in l, ∀ n ∈ Finset.range N, d n (u i) x < ε / 2 := by
      refine Filter.eventually_all_finset (Finset.range N) |>.mpr fun n _ ↦ ?_
      refine (Metric.tendsto_nhds.mp (hu n) (ε / 2) (half_pos hε)).mono fun i hi ↦ ?_
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn n (u i) x)] at hi
    refine hfin.mono fun i hi ↦ ?_
    have hle : countableSumDist d (u i) x ≤ ε / 2 + (1 / 2 : ℝ) ^ N :=
      countableSumDist_le_add_pow d hd_nn (half_pos hε).le (u i) x
        (fun n hn ↦ (hi n (Finset.mem_range.mpr hn)).le)
    exact hle.trans_lt (by linarith)

/-- Point separation for a cofinal subsequence of a monotone family `M : ι → X → X → ℝ`. -/
theorem eq_of_cofinal_eq_zero {X ι : Type*} [Preorder ι] (M : ι → X → X → ℝ)
    (hM_nn : ∀ i x y, 0 ≤ M i x y) (hM_eq : ∀ x y, (∀ i, M i x y = 0) → x = y)
    (hM_mono : ∀ {i j : ι}, i ≤ j → ∀ ε > 0, ∃ δ > 0, ∀ x y, M j x y < δ → M i x y < ε)
    {p : ℕ → ι} (hp : ∀ i : ι, ∃ n : ℕ, i ≤ p n)
    {x y : X} (h : ∀ n : ℕ, M (p n) x y = 0) : x = y := by
  refine hM_eq x y fun i ↦ ?_
  obtain ⟨n, hn⟩ := hp i
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hM_nn i x y)
  obtain ⟨δ, hδ, hstep⟩ := hM_mono hn ε hε
  linarith [hstep x y (by simpa only [h n] using hδ)]

/-- Convergence along a cofinal sequence `p : ℕ → ι` in `Metric.countableSumMetricSpace` is
equivalent to convergence `M i (u k) x → 0` for every `i : ι`. -/
theorem tendsto_countableSumMetric_of_cofinal {X ι α : Type*} [Preorder ι] (M : ι → X → X → ℝ)
    (hM_nn : ∀ i x y, 0 ≤ M i x y) (hM_self : ∀ i x, M i x x = 0)
    (hM_symm : ∀ i x y, M i x y = M i y x)
    (hM_tri : ∀ i x y z, M i x z ≤ M i x y + M i y z)
    (hM_mono : ∀ {i j : ι}, i ≤ j → ∀ ε > 0, ∃ δ > 0, ∀ x y, M j x y < δ → M i x y < ε)
    {p : ℕ → ι} (hp : ∀ i : ι, ∃ n : ℕ, i ≤ p n)
    (hp_eq : ∀ x y, (∀ n, M (p n) x y = 0) → x = y)
    {u : α → X} {l : Filter α} {x : X} :
    Filter.Tendsto u l
        (@nhds X (countableSumMetricSpace (fun n ↦ M (p n))
          (fun n ↦ hM_nn (p n)) (fun n ↦ hM_self (p n)) (fun n ↦ hM_symm (p n))
          (fun n ↦ hM_tri (p n)) hp_eq).toUniformSpace.toTopologicalSpace x) ↔
      ∀ i : ι, Filter.Tendsto (fun k ↦ M i (u k) x) l (𝓝 0) := by
  rw [tendsto_countableSumMetric_iff]
  refine ⟨fun hpn i ↦ ?_, fun hi n ↦ hi (p n)⟩
  obtain ⟨n, hn⟩ := hp i
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := hM_mono hn ε hε
  refine (Metric.tendsto_nhds.mp (hpn n) δ hδ).mono fun k hk ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nn (p n) (u k) x)] at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nn i (u k) x)]
  exact hstep (u k) x hk

private lemma countableSumDist_cofinal_le_uniform {X ι : Type*} [Preorder ι] (M : ι → X → X → ℝ)
    (hM_nn : ∀ i x y, 0 ≤ M i x y)
    (hM_mono : ∀ {i j : ι}, i ≤ j → ∀ ε > 0, ∃ δ > 0, ∀ x y, M j x y < δ → M i x y < ε)
    {p q : ℕ → ι} (hq : ∀ i : ι, ∃ n : ℕ, i ≤ q n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X,
      countableSumDist (fun n ↦ M (q n)) x y < δ →
        countableSumDist (fun n ↦ M (p n)) x y < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  choose k hk using fun n ↦ hq (p n)
  choose η hη_pos hη using fun n ↦ hM_mono (hk n) (ε / 2) (half_pos hε)
  let δn : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (k n + 1) * (η n / (1 + η n))
  have hδn_pos (n : ℕ) : 0 < δn n := by have := hη_pos n; positivity
  let δ : ℝ := if hN0 : (Finset.range N).Nonempty then (Finset.range N).inf' hN0 δn else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hN0
    · exact (Finset.lt_inf'_iff hN0).mpr fun n _ ↦ hδn_pos n
    · exact zero_lt_one
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  have hbound : ∀ n < N, M (p n) x y ≤ ε / 2 := fun n hn ↦ by
    have hn_mem : n ∈ Finset.range N := Finset.mem_range.mpr hn
    have hδ_le : δ ≤ δn n := by
      dsimp only [δ]; rw [dite_eq_left ⟨n, hn_mem⟩]; exact Finset.inf'_le δn hn_mem
    exact (hη n x y (lt_of_countableSumDist_lt (fun m ↦ M (q m)) (fun m ↦ hM_nn (q m))
      (hη_pos n) (hxy.trans_le hδ_le))).le
  exact (countableSumDist_le_add_pow (fun n ↦ M (p n)) (fun n ↦ hM_nn (p n))
    (half_pos hε).le x y hbound).trans_lt (by linarith)

/-- Any two cofinal sequences in a monotone family `M : ι → X → X → ℝ` induce the same
`UniformSpace` structure via `Metric.countableSumMetricSpace`. -/
theorem countableSumMetricSpace_uniformSpace_eq_of_cofinal
    {X ι : Type*} [Preorder ι] (M : ι → X → X → ℝ)
    (hM_nn : ∀ i x y, 0 ≤ M i x y) (hM_self : ∀ i x, M i x x = 0)
    (hM_symm : ∀ i x y, M i x y = M i y x)
    (hM_tri : ∀ i x y z, M i x z ≤ M i x y + M i y z)
    (hM_mono : ∀ {i j : ι}, i ≤ j → ∀ ε > 0, ∃ δ > 0, ∀ x y, M j x y < δ → M i x y < ε)
    {p q : ℕ → ι} (hp : ∀ i : ι, ∃ n : ℕ, i ≤ p n) (hq : ∀ i : ι, ∃ n : ℕ, i ≤ q n)
    (hp_eq : ∀ x y, (∀ n, M (p n) x y = 0) → x = y)
    (hq_eq : ∀ x y, (∀ n, M (q n) x y = 0) → x = y) :
    (countableSumMetricSpace (fun n ↦ M (p n))
      (fun n ↦ hM_nn (p n)) (fun n ↦ hM_self (p n)) (fun n ↦ hM_symm (p n))
      (fun n ↦ hM_tri (p n)) hp_eq).toUniformSpace =
    (countableSumMetricSpace (fun n ↦ M (q n))
      (fun n ↦ hM_nn (q n)) (fun n ↦ hM_self (q n)) (fun n ↦ hM_symm (q n))
      (fun n ↦ hM_tri (q n)) hq_eq).toUniformSpace := by
  let mp := countableSumMetricSpace (fun n ↦ M (p n))
    (fun n ↦ hM_nn (p n)) (fun n ↦ hM_self (p n)) (fun n ↦ hM_symm (p n))
    (fun n ↦ hM_tri (p n)) hp_eq
  let mq := countableSumMetricSpace (fun n ↦ M (q n))
    (fun n ↦ hM_nn (q n)) (fun n ↦ hM_self (q n)) (fun n ↦ hM_symm (q n))
    (fun n ↦ hM_tri (q n)) hq_eq
  refine UniformSpace.ext (le_antisymm ?_ ?_)
  · intro s hs
    obtain ⟨ε, hε, hsub⟩ := (@Metric.mem_uniformity_dist X mq.toPseudoMetricSpace s).1 hs
    obtain ⟨δ, hδ, hle⟩ := countableSumDist_cofinal_le_uniform M hM_nn hM_mono hp hε
    exact (@Metric.mem_uniformity_dist X mp.toPseudoMetricSpace s).2
      ⟨δ, hδ, fun {a b} hab ↦ hsub (hle a b hab)⟩
  · intro s hs
    obtain ⟨ε, hε, hsub⟩ := (@Metric.mem_uniformity_dist X mp.toPseudoMetricSpace s).1 hs
    obtain ⟨δ, hδ, hle⟩ := countableSumDist_cofinal_le_uniform M hM_nn hM_mono hq hε
    exact (@Metric.mem_uniformity_dist X mq.toPseudoMetricSpace s).2
      ⟨δ, hδ, fun {a b} hab ↦ hsub (hle a b hab)⟩

/-- Any two cofinal sequences in a monotone family `M : ι → X → X → ℝ` induce the same
`TopologicalSpace` structure via `Metric.countableSumMetricSpace`. -/
theorem countableSumMetricSpace_topologicalSpace_eq_of_cofinal
    {X ι : Type*} [Preorder ι] (M : ι → X → X → ℝ)
    (hM_nn : ∀ i x y, 0 ≤ M i x y) (hM_self : ∀ i x, M i x x = 0)
    (hM_symm : ∀ i x y, M i x y = M i y x)
    (hM_tri : ∀ i x y z, M i x z ≤ M i x y + M i y z)
    (hM_mono : ∀ {i j : ι}, i ≤ j → ∀ ε > 0, ∃ δ > 0, ∀ x y, M j x y < δ → M i x y < ε)
    {p q : ℕ → ι} (hp : ∀ i : ι, ∃ n : ℕ, i ≤ p n) (hq : ∀ i : ι, ∃ n : ℕ, i ≤ q n)
    (hp_eq : ∀ x y, (∀ n, M (p n) x y = 0) → x = y)
    (hq_eq : ∀ x y, (∀ n, M (q n) x y = 0) → x = y) :
    (countableSumMetricSpace (fun n ↦ M (p n))
      (fun n ↦ hM_nn (p n)) (fun n ↦ hM_self (p n)) (fun n ↦ hM_symm (p n))
      (fun n ↦ hM_tri (p n)) hp_eq).toUniformSpace.toTopologicalSpace =
    (countableSumMetricSpace (fun n ↦ M (q n))
      (fun n ↦ hM_nn (q n)) (fun n ↦ hM_self (q n)) (fun n ↦ hM_symm (q n))
      (fun n ↦ hM_tri (q n)) hq_eq).toUniformSpace.toTopologicalSpace :=
  congrArg (fun u : UniformSpace X ↦ u.toTopologicalSpace)
    (countableSumMetricSpace_uniformSpace_eq_of_cofinal M hM_nn hM_self hM_symm hM_tri hM_mono
      hp hq hp_eq hq_eq)

/-- Cauchy sequences in `Metric.countableSumMetricSpace` are precisely jointly `d`-Cauchy
sequences. -/
theorem cauchySeq_countableSumMetric_iff {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_symm : ∀ n x y, d n x y = d n y x)
    (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y)
    {u : ℕ → X} :
    @CauchySeq X ℕ (countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri hd_eq).toUniformSpace
        _ u ↔
      ∀ n : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, d n (u i) (u j) < ε := by
  let _ : MetricSpace X := countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri hd_eq
  rw [Metric.cauchySeq_iff]
  constructor
  · intro hu n ε hε
    obtain ⟨N, hN⟩ := hu _ (by positivity : 0 < (1 / 2 : ℝ) ^ (n + 1) * (ε / (1 + ε)))
    exact ⟨N, fun i hi j hj ↦ lt_of_countableSumDist_lt d hd_nn hε (hN i hi j hj)⟩
  · intro hu ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    choose M hM using fun n : ℕ ↦ hu n (ε / 2) (half_pos hε)
    refine ⟨(Finset.range N).sup M, fun i hi j hj ↦ ?_⟩
    have hbound : ∀ n < N, d n (u i) (u j) ≤ ε / 2 := fun n hn ↦ by
      have hMn := Finset.le_sup (f := M) (Finset.mem_range.mpr hn)
      exact (hM n i (hMn.trans hi) j (hMn.trans hj)).le
    exact (countableSumDist_le_add_pow d hd_nn (half_pos hε).le (u i) (u j) hbound).trans_lt
      (by linarith)

/-- `Metric.countableSumMetricSpace` is complete whenever every jointly `d`-Cauchy sequence in `X`
converges to some point `x : X` in every `d n`. -/
theorem completeSpace_countableSumMetric {X : Type*} (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_symm : ∀ n x y, d n x y = d n y x)
    (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y)
    (hcomplete : ∀ u : ℕ → X,
      (∀ n : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, d n (u i) (u j) < ε) →
        ∃ x : X, ∀ n : ℕ, Filter.Tendsto (fun i ↦ d n (u i) x) atTop (𝓝 0)) :
    @CompleteSpace X
      (countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri hd_eq).toUniformSpace := by
  let _ : MetricSpace X := countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri hd_eq
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hx⟩ :=
    hcomplete u ((cauchySeq_countableSumMetric_iff d hd_nn hd_self hd_symm hd_tri hd_eq).1 hu)
  exact ⟨x, (tendsto_countableSumMetric_iff d hd_nn hd_self hd_symm hd_tri hd_eq).2 hx⟩

end CountableSumMetric

/-! ### Topological group and vector space structure -/

section TopologicalVectorSpace

/-- Under translation invariance `d n (x + z) (y + z) = d n x y` on an `AddCommGroup X`,
`Metric.countableSumMetricSpace` turns `X` into a topological additive group. -/
theorem isTopologicalAddGroup_countableSumMetric {X : Type*} [AddCommGroup X]
    (d : ℕ → X → X → ℝ) (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_symm : ∀ n x y, d n x y = d n y x)
    (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y)
    (hd_trans : ∀ n x y z, d n (x + z) (y + z) = d n x y) :
    @IsTopologicalAddGroup X
      (countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri
        hd_eq).toUniformSpace.toTopologicalSpace _ := by
  let m : MetricSpace X := countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri hd_eq
  have hsum_trans (x y z : X) : countableSumDist d (x + z) (y + z) = countableSumDist d x y := by
    simp only [countableSumDist_def, hd_trans]
  have hadd : Continuous fun p : X × X ↦ p.1 + p.2 := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    calc
      countableSumDist d (q.1 + q.2) (p.1 + p.2)
          ≤ countableSumDist d (q.1 + q.2) (p.1 + q.2) +
            countableSumDist d (p.1 + q.2) (p.1 + p.2) :=
        countableSumDist_triangle d hd_nn hd_tri _ _ _
      _ = countableSumDist d q.1 p.1 + countableSumDist d (q.2 + p.1) (p.2 + p.1) := by
        rw [hsum_trans, add_comm p.1 q.2, add_comm p.1 p.2]
      _ = countableSumDist d q.1 p.1 + countableSumDist d q.2 p.2 := by rw [hsum_trans]
      _ < ε / 2 + ε / 2 := add_lt_add hq.1 hq.2
      _ = ε := add_halves ε
  have hneg : Continuous fun x : X ↦ -x := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    change countableSumDist d (-y) (-x) < ε
    change countableSumDist d y x < ε at hy
    calc
      countableSumDist d (-y) (-x)
          = countableSumDist d (-y + (y + x)) (-x + (y + x)) := (hsum_trans _ _ _).symm
      _ = countableSumDist d x y := by
        rw [neg_add_cancel_left, add_comm y x, neg_add_cancel_left]
      _ = countableSumDist d y x := countableSumDist_comm d hd_symm x y
      _ < ε := hy
  exact @IsTopologicalAddGroup.mk X m.toUniformSpace.toTopologicalSpace _ ⟨hadd⟩ ⟨hneg⟩

/-- Under translation invariance on an `AddCommGroup X`, addition is continuous in
`Metric.countableSumMetricSpace`. -/
theorem continuousAdd_countableSumMetric {X : Type*} [AddCommGroup X]
    (d : ℕ → X → X → ℝ) (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_symm : ∀ n x y, d n x y = d n y x)
    (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y)
    (hd_trans : ∀ n x y z, d n (x + z) (y + z) = d n x y) :
    @ContinuousAdd X
      (countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri
        hd_eq).toUniformSpace.toTopologicalSpace _ :=
  (@isTopologicalAddGroup_countableSumMetric X _ d hd_nn hd_self hd_symm hd_tri hd_eq
    hd_trans).toContinuousAdd

/-- Continuity of scalar multiplication in `Metric.countableSumMetricSpace` over a `NormedField 𝕜`
from translation invariance and zero-continuity of `d n (c • x) 0` jointly at `(0, 0)`, along
`c → 0`, and along `x → 0`. -/
theorem continuousSMul_countableSumMetric {𝕜 X : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (d : ℕ → X → X → ℝ)
    (hd_nn : ∀ n x y, 0 ≤ d n x y) (hd_self : ∀ n x, d n x x = 0)
    (hd_symm : ∀ n x y, d n x y = d n y x)
    (hd_tri : ∀ n x y z, d n x z ≤ d n x y + d n y z)
    (hd_eq : ∀ x y, (∀ n, d n x y = 0) → x = y)
    (hd_trans : ∀ n x y z, d n (x + z) (y + z) = d n x y)
    (hsmul_zero : ∀ n : ℕ, ∀ ε > 0, ∃ r > 0, ∃ k : ℕ, ∃ δ > 0,
      ∀ (c : 𝕜) (x : X), ‖c‖ < r → d k x 0 < δ → d n (c • x) 0 < ε)
    (hsmul_left : ∀ (n : ℕ) (x : X), Filter.Tendsto (fun c : 𝕜 ↦ d n (c • x) 0) (𝓝 0) (𝓝 0))
    (hsmul_right : ∀ (c : 𝕜) (n : ℕ) (ε : ℝ), 0 < ε →
      ∃ k : ℕ, ∃ δ > 0, ∀ x : X, d k x 0 < δ → d n (c • x) 0 < ε) :
    @ContinuousSMul 𝕜 X _ _
      (countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri
        hd_eq).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace X := countableSumMetricSpace d hd_nn hd_self hd_symm hd_tri hd_eq
  let _ : IsTopologicalAddGroup X :=
    isTopologicalAddGroup_countableSumMetric d hd_nn hd_self hd_symm hd_tri hd_eq hd_trans
  have hmem_nhds (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : {x : X | d k x 0 < δ} ∈ 𝓝 (0 : X) :=
    ((tendsto_countableSumMetric_iff d hd_nn hd_self hd_symm hd_tri hd_eq).1 tendsto_id k)
      (Iio_mem_nhds hδ)
  refine ContinuousSMul.of_nhds_zero ?_ ?_ ?_
  · rw [tendsto_countableSumMetric_iff]
    intro n
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r, hr, k, δ, hδ, hstep⟩ := hsmul_zero n ε hε
    have hball_k : {c : 𝕜 | ‖c‖ < r} ∈ 𝓝 (0 : 𝕜) := by
      simpa only [Metric.ball, dist_zero_right] using Metric.ball_mem_nhds (0 : 𝕜) hr
    refine Filter.mem_of_superset (Filter.prod_mem_prod hball_k (hmem_nhds k hδ)) fun p hp ↦ ?_
    change dist (d n (p.1 • p.2) 0) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn n (p.1 • p.2) 0)]
    exact hstep p.1 p.2 hp.1 hp.2
  · exact fun x ↦ (tendsto_countableSumMetric_iff d hd_nn hd_self hd_symm hd_tri hd_eq).2
      fun n ↦ hsmul_left n x
  · intro c
    rw [tendsto_countableSumMetric_iff]
    intro n
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, δ, hδ, hstep⟩ := hsmul_right c n ε hε
    refine Filter.mem_of_superset (hmem_nhds k hδ) fun x hx ↦ ?_
    change dist (d n (c • x) 0) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn n (c • x) 0)]
    exact hstep x hx

end TopologicalVectorSpace

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness on `ℕ → ℝ`: `Metric.countableSumMetricSpace` for `d n x y = |x n - y n|`
is complete. -/
theorem completeSpace_countableSumMetric_piReal :
    @CompleteSpace (ℕ → ℝ)
      (countableSumMetricSpace (fun n (x y : ℕ → ℝ) ↦ |x n - y n|)
        (fun _ _ _ ↦ abs_nonneg _) (fun _ _ ↦ by simp) (fun _ _ _ ↦ abs_sub_comm _ _)
        (fun _ _ _ _ ↦ abs_sub_le _ _ _)
        (fun _ _ h ↦ funext fun n ↦ sub_eq_zero.1 (abs_eq_zero.1 (h n)))).toUniformSpace := by
  refine completeSpace_countableSumMetric (fun n (x y : ℕ → ℝ) ↦ |x n - y n|)
    _ _ _ _ _ fun u hu ↦ ?_
  choose x hx using fun n : ℕ ↦
    cauchySeq_tendsto_of_complete (u := fun i ↦ u i n)
      (Metric.cauchySeq_iff.2 fun ε hε ↦ by simpa only [Real.dist_eq] using hu n ε hε)
  exact ⟨x, fun n ↦ by simpa only [Real.dist_eq] using (tendsto_iff_dist_tendsto_zero.1 (hx n))⟩

/-- Positive witness on `ℕ → ℝ`: addition is continuous in `Metric.countableSumMetricSpace` for
`d n x y = |x n - y n|`. -/
theorem continuousAdd_countableSumMetric_piReal :
    @ContinuousAdd (ℕ → ℝ)
      (countableSumMetricSpace (fun n (x y : ℕ → ℝ) ↦ |x n - y n|)
        (fun _ _ _ ↦ abs_nonneg _) (fun _ _ ↦ by simp) (fun _ _ _ ↦ abs_sub_comm _ _)
        (fun _ _ _ _ ↦ abs_sub_le _ _ _)
        (fun _ _ h ↦ funext fun n ↦
          sub_eq_zero.1 (abs_eq_zero.1 (h n)))).toUniformSpace.toTopologicalSpace _ :=
  continuousAdd_countableSumMetric (fun n (x y : ℕ → ℝ) ↦ |x n - y n|)
    _ _ _ _ _ fun n x y z ↦ by simp [add_sub_add_right_eq_sub]

/-- Positive witness on `ℕ → ℝ`: scalar multiplication by `ℝ` is continuous in
`Metric.countableSumMetricSpace` for `d n x y = |x n - y n|`. -/
theorem continuousSMul_countableSumMetric_piReal :
    @ContinuousSMul ℝ (ℕ → ℝ) _ _
      (countableSumMetricSpace (fun n (x y : ℕ → ℝ) ↦ |x n - y n|)
        (fun _ _ _ ↦ abs_nonneg _) (fun _ _ ↦ by simp) (fun _ _ _ ↦ abs_sub_comm _ _)
        (fun _ _ _ _ ↦ abs_sub_le _ _ _)
        (fun _ _ h ↦ funext fun n ↦
          sub_eq_zero.1 (abs_eq_zero.1 (h n)))).toUniformSpace.toTopologicalSpace := by
  refine continuousSMul_countableSumMetric (𝕜 := ℝ) (fun n (x y : ℕ → ℝ) ↦ |x n - y n|)
    _ _ _ _ _ (fun n x y z ↦ by simp [add_sub_add_right_eq_sub]) ?_ ?_ ?_
  · intro n ε hε
    refine ⟨1, zero_lt_one, n, ε, hε, fun c x hc hx ↦ ?_⟩
    simp only [Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
      at hc hx ⊢
    exact (mul_le_mul_of_nonneg_right hc.le (abs_nonneg _)).trans_lt (by rwa [one_mul])
  · intro n x
    have hcont : Continuous (fun c : ℝ ↦ |c * x n - 0|) :=
      (continuous_id.mul continuous_const |>.sub continuous_const).abs
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, sub_zero, abs_zero] using
      hcont.tendsto 0
  · intro c n ε hε
    refine ⟨n, ε / (|c| + 1), div_pos hε (by positivity), fun x hx ↦ ?_⟩
    simp only [Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul, abs_mul] at hx ⊢
    calc
      |c| * |x n| ≤ (|c| + 1) * |x n| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Negative witness: without the separation condition `hd_eq`, distinct points can have
`Metric.countableSumDist d x y = 0`. -/
theorem exists_ne_countableSumDist_eq_zero :
    ∃ (d : ℕ → (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      (∀ n x y, 0 ≤ d n x y) ∧ (∀ n x, d n x x = 0) ∧
      (∀ n x y, d n x y = d n y x) ∧ (∀ n x y z, d n x z ≤ d n x y + d n y z) ∧
      ∃ x y : ℝ × ℝ, x ≠ y ∧ countableSumDist d x y = 0 := by
  refine ⟨fun _ x y ↦ |x.1 - y.1|, fun _ _ _ ↦ abs_nonneg _, fun _ _ ↦ by simp,
    fun _ _ _ ↦ abs_sub_comm _ _, fun _ _ _ _ ↦ abs_sub_le _ _ _,
    (0, 0), (0, 1), by simp, ?_⟩
  simp [countableSumDist_def]

end Witnesses

end Metric
