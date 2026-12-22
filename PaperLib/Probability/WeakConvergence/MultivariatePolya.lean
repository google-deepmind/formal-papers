module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Probability.FunctionalLimit.ContinuousMapping
public import PaperLib.Probability.WeakConvergence.MultivariateCdf

import PaperLib.Probability.Cdf.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Multivariate Kolmogorov Distance and the Multivariate Pólya Theorem

This module develops the multivariate Kolmogorov supremum metric and the multivariate Pólya theorem
under standard Lean axioms:

1. **Multivariate Kolmogorov supremum distance and marginal continuity**: the joint supremum
   distance `ProbabilityTheory.multivariateKolmogorovDist` on `EuclideanSpace ℝ (Fin d) → ℝ`,
   its order and triangle-inequality API, the exact equivalence
   `ProbabilityTheory.continuous_multivariateCdf_iff_forall_coord_null` between global continuity
   of `multivariateCdf μ` and atomlessness of all univariate coordinate marginals, and the
   marginal-increment bound `ProbabilityTheory.abs_multivariateCdf_sub_le_sum_coord`.
2. **Multivariate Pólya theorem and non-degenerate Gaussian specializations**: uniform convergence
   `multivariateKolmogorovDist → 0` of joint cumulative distribution functions along weakly
   convergent probability measures and random vectors whose limit has atomless coordinate
   marginals, two-sequence triangle-inequality comparisons, and specializations to
   `ProbabilityTheory.multivariateGaussian m S` when `S.PosSemidef` and `∀ j, 0 < S j j`.
3. **Sharpness counterexamples**: a degenerate zero-covariance Gaussian limit (`d ≥ 1`)
   where `multivariateKolmogorovDist = 1` identically, and a jointly atomless rank-one bivariate
   Gaussian limit (`d = 2`) proving that `NullSingletonClass` alone does not suffice.

## Main declarations

* `ProbabilityTheory.multivariateKolmogorovDist`,
  `ProbabilityTheory.multivariateKolmogorovDist_def`,
  `ProbabilityTheory.multivariateKolmogorovDist_nonneg`,
  `ProbabilityTheory.multivariateKolmogorovDist_self`,
  `ProbabilityTheory.multivariateKolmogorovDist_comm`,
  `ProbabilityTheory.bddAbove_range_abs_multivariateCdf_sub`,
  `ProbabilityTheory.abs_sub_le_multivariateKolmogorovDist`,
  `ProbabilityTheory.abs_multivariateCdf_sub_le_multivariateKolmogorovDist`,
  `ProbabilityTheory.multivariateKolmogorovDist_le_iff`,
  `ProbabilityTheory.multivariateKolmogorovDist_multivariateCdf_le_iff`,
  `ProbabilityTheory.multivariateKolmogorovDist_multivariateCdf_le_one`,
  `ProbabilityTheory.multivariateKolmogorovDist_triangle`,
  `ProbabilityTheory.multivariateKolmogorovDist_multivariateCdf_triangle`,
  `ProbabilityTheory.continuous_multivariateCdf_iff_forall_coord_null`,
  `ProbabilityTheory.abs_multivariateCdf_sub_le_sum_coord`: multivariate Kolmogorov metric,
  coordinate-null continuity equivalence, and marginal-increment bound.
* `MeasureTheory.ProbabilityMeasure.tendsto_multivariateKolmogorovDist_of_tendsto`,
  `MeasureTheory.ProbabilityMeasure.tendsto_multivariateKolmogorovDist_same`,
  `MeasureTheory.TendstoInDistribution.tendsto_multivariateKolmogorovDist`,
  `MeasureTheory.TendstoInDistribution.tendsto_multivariateKolmogorovDist_same`: multivariate Pólya
  theorem and two-sequence comparison.
* `ProbabilityTheory.coord_null_multivariateGaussian`,
  `ProbabilityTheory.continuous_multivariateCdf_multivariateGaussian`,
  `ProbabilityTheory.tendsto_multivariateKolmogorovDist_multivariateGaussian`,
  `ProbabilityTheory.tendsto_multivariateKolmogorovDist_same_multivariateGaussian`,
  `MeasureTheory.TendstoInDistribution.tendsto_multivariateKolmogorovDist_gaussian`,
  `ProbabilityTheory.tendsto_multivariateKolmogorovDist_same_gaussian_law`: positive-diagonal
  `ProbabilityTheory.multivariateGaussian` specializations.
* `ProbabilityTheory.not_tendsto_multivariateKolmogorovDist_dirac_zero`,
  `ProbabilityTheory.not_tendsto_multivariateKolmogorovDist_rank_one_gaussian`: hypothesis
  sharpness counterexamples.

## References

* Polina Arsenteva, Mohamed Amine Benadjaoud, Hervé Cardot, *Bootstrap inference for linear
  regression between variables that are never jointly observed: application in in vivo
  experiments*, arXiv:2403.00140 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Multivariate Kolmogorov supremum distance and marginal continuity -/

namespace ProbabilityTheory

/-- Functional multivariate Kolmogorov supremum distance
`sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ |F x - G x|)` between two real-valued
functions on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def multivariateKolmogorovDist {d : ℕ}
    (F G : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ |F x - G x|)

/-- Unfolding identity for `ProbabilityTheory.multivariateKolmogorovDist`. -/
theorem multivariateKolmogorovDist_def {d : ℕ} (F G : EuclideanSpace ℝ (Fin d) → ℝ) :
    multivariateKolmogorovDist F G =
      sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ |F x - G x|) := by rfl

/-- Nonnegativity of `ProbabilityTheory.multivariateKolmogorovDist`. -/
theorem multivariateKolmogorovDist_nonneg {d : ℕ} (F G : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ multivariateKolmogorovDist F G := by
  rw [multivariateKolmogorovDist_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)

/-- `ProbabilityTheory.multivariateKolmogorovDist` vanishes on identical functions. -/
@[simp]
theorem multivariateKolmogorovDist_self {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    multivariateKolmogorovDist F F = 0 := by
  rw [multivariateKolmogorovDist_def]
  simp [Set.range_const]

/-- Symmetry of `ProbabilityTheory.multivariateKolmogorovDist`. -/
theorem multivariateKolmogorovDist_comm {d : ℕ} (F G : EuclideanSpace ℝ (Fin d) → ℝ) :
    multivariateKolmogorovDist F G = multivariateKolmogorovDist G F := by
  simp_rw [multivariateKolmogorovDist_def, abs_sub_comm]

/-- For any two finite Borel measures `μ` and `ν` on `EuclideanSpace ℝ (Fin d)`, the pointwise
discrepancy range `Set.range (fun x ↦ |multivariateCdf μ x - multivariateCdf ν x|)` is bounded
above. -/
theorem bddAbove_range_abs_multivariateCdf_sub {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
      |multivariateCdf μ x - multivariateCdf ν x|) := by
  refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hμ0 : 0 ≤ multivariateCdf μ x := multivariateCdf_nonneg μ x
  have hν0 : 0 ≤ multivariateCdf ν x := multivariateCdf_nonneg ν x
  have hμ1 : multivariateCdf μ x ≤ μ.real Set.univ := by
    rw [multivariateCdf_def]; exact measureReal_mono (subset_univ _)
  have hν1 : multivariateCdf ν x ≤ ν.real Set.univ := by
    rw [multivariateCdf_def]; exact measureReal_mono (subset_univ _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Pointwise bound `|F x - G x| ≤ multivariateKolmogorovDist F G` whenever the pointwise
discrepancy range is bounded above. -/
theorem abs_sub_le_multivariateKolmogorovDist {d : ℕ} {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ |F y - G y|))
    (x : EuclideanSpace ℝ (Fin d)) :
    |F x - G x| ≤ multivariateKolmogorovDist F G := by
  rw [multivariateKolmogorovDist_def]
  exact le_csSup hbdd ⟨x, rfl⟩

/-- Pointwise bound for joint cumulative distribution functions of finite measures under
`ProbabilityTheory.multivariateKolmogorovDist`. -/
theorem abs_multivariateCdf_sub_le_multivariateKolmogorovDist {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) :
    |multivariateCdf μ x - multivariateCdf ν x| ≤
      multivariateKolmogorovDist (multivariateCdf μ) (multivariateCdf ν) :=
  abs_sub_le_multivariateKolmogorovDist (bddAbove_range_abs_multivariateCdf_sub μ ν) x

/-- Least-upper-bound characterization of `ProbabilityTheory.multivariateKolmogorovDist` when the
pointwise discrepancy range is bounded above. -/
theorem multivariateKolmogorovDist_le_iff {d : ℕ} {F G : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hbdd : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ |F x - G x|)) :
    multivariateKolmogorovDist F G ≤ c ↔ ∀ x : EuclideanSpace ℝ (Fin d), |F x - G x| ≤ c := by
  refine ⟨fun h x ↦ (abs_sub_le_multivariateKolmogorovDist hbdd x).trans h, fun h ↦ ?_⟩
  rw [multivariateKolmogorovDist_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

/-- Least-upper-bound characterization of `ProbabilityTheory.multivariateKolmogorovDist` between
joint cumulative distribution functions of finite measures. -/
theorem multivariateKolmogorovDist_multivariateCdf_le_iff {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ} :
    multivariateKolmogorovDist (multivariateCdf μ) (multivariateCdf ν) ≤ c ↔
      ∀ x : EuclideanSpace ℝ (Fin d), |multivariateCdf μ x - multivariateCdf ν x| ≤ c :=
  multivariateKolmogorovDist_le_iff (bddAbove_range_abs_multivariateCdf_sub μ ν)

/-- For probability measures `μ` and `ν` on `EuclideanSpace ℝ (Fin d)`, their multivariate
Kolmogorov distance is at most `1`. -/
theorem multivariateKolmogorovDist_multivariateCdf_le_one {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    multivariateKolmogorovDist (multivariateCdf μ) (multivariateCdf ν) ≤ 1 := by
  rw [multivariateKolmogorovDist_multivariateCdf_le_iff]
  intro x
  have hμ := multivariateCdf_mem_Icc μ x
  have hν := multivariateCdf_mem_Icc ν x
  exact abs_sub_le_iff.mpr ⟨by linarith [hμ.2, hν.1], by linarith [hν.2, hμ.1]⟩

/-- Triangle inequality for `ProbabilityTheory.multivariateKolmogorovDist` whenever the two
intermediate discrepancy ranges are bounded above. -/
theorem multivariateKolmogorovDist_triangle {d : ℕ} (F G H : EuclideanSpace ℝ (Fin d) → ℝ)
    (hFG : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ |F x - G x|))
    (hGH : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ |G x - H x|)) :
    multivariateKolmogorovDist F H ≤
      multivariateKolmogorovDist F G + multivariateKolmogorovDist G H := by
  have hFH : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ |F x - H x|) := by
    rcases hFG with ⟨M₁, hM₁⟩
    rcases hGH with ⟨M₂, hM₂⟩
    refine ⟨M₁ + M₂, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_sub_le (F x) (G x) (H x)).trans (add_le_add (hM₁ ⟨x, rfl⟩) (hM₂ ⟨x, rfl⟩))
  rw [multivariateKolmogorovDist_le_iff hFH]
  intro x
  exact (abs_sub_le (F x) (G x) (H x)).trans
    (add_le_add (abs_sub_le_multivariateKolmogorovDist hFG x)
      (abs_sub_le_multivariateKolmogorovDist hGH x))

/-- Triangle inequality for `ProbabilityTheory.multivariateKolmogorovDist` on joint cumulative
distribution functions of finite measures. -/
theorem multivariateKolmogorovDist_multivariateCdf_triangle {d : ℕ}
    (μ ν ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] :
    multivariateKolmogorovDist (multivariateCdf μ) (multivariateCdf ρ) ≤
      multivariateKolmogorovDist (multivariateCdf μ) (multivariateCdf ν) +
        multivariateKolmogorovDist (multivariateCdf ν) (multivariateCdf ρ) :=
  multivariateKolmogorovDist_triangle _ _ _
    (bddAbove_range_abs_multivariateCdf_sub μ ν)
    (bddAbove_range_abs_multivariateCdf_sub ν ρ)

/-- For a finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)`, global continuity of
`multivariateCdf μ` is equivalent to the vanishing of `μ` on every axis-parallel coordinate
hyperplane `{y | y j = t}` (that is, atomlessness of every univariate coordinate marginal). -/
theorem continuous_multivariateCdf_iff_forall_coord_null {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Continuous (multivariateCdf μ) ↔
      ∀ j : Fin d, ∀ t : ℝ, μ {y | y j = t} = 0 := by
  refine ⟨fun hcont j t ↦ ?_, fun hnull ↦
    continuous_iff_continuousAt.mpr fun x ↦
      continuousAt_multivariateCdf_of_forall_coord_null μ fun j ↦ hnull j (x j)⟩
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun M ↦ {y | y j = t ∧ ∀ k : Fin d, k ≠ j → y k ≤ (M : ℝ)}
  have hA_null (M : ℕ) : μ (A M) = 0 := by
    let xM : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ if k = j then t else (M : ℝ)
    have hfront : μ (frontier (lowerOrthant xM)) = 0 :=
      measure_frontier_lowerOrthant_eq_zero_of_continuousAt_multivariateCdf μ hcont.continuousAt
    refine measure_mono_null (fun y hy ↦ ?_) hfront
    rw [frontier_lowerOrthant_eq_setOf_exists_eq]
    refine ⟨mem_lowerOrthant_iff.mpr fun k ↦ ?_, j, by simp [xM, hy.1]⟩
    by_cases hkj : k = j
    · subst hkj; simp [xM, hy.1]
    · simpa [xM, hkj] using hy.2 k hkj
  have hcover : {y : EuclideanSpace ℝ (Fin d) | y j = t} = ⋃ M : ℕ, A M := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, A]
    refine ⟨fun hyj ↦ ?_, fun ⟨_, hyj, _⟩ ↦ hyj⟩
    refine ⟨Finset.univ.sup fun k : Fin d ↦ ⌈max (y k) 0⌉₊, hyj, fun k _ ↦ ?_⟩
    have hle_ceil : y k ≤ (⌈max (y k) 0⌉₊ : ℝ) :=
      (le_max_left (y k) 0).trans (Nat.le_ceil _)
    have hsup : ⌈max (y k) 0⌉₊ ≤ Finset.univ.sup fun i : Fin d ↦ ⌈max (y i) 0⌉₊ :=
      Finset.le_sup (f := fun i : Fin d ↦ ⌈max (y i) 0⌉₊) (Finset.mem_univ k)
    exact hle_ceil.trans (Nat.cast_le.mpr hsup)
  rw [hcover]
  exact measure_iUnion_null hA_null

/-- Universal coordinate-marginal Lipschitz bound for joint cumulative distribution functions: for
any finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` and any `x, z`, the difference
`|multivariateCdf μ x - multivariateCdf μ z|` is bounded by the sum over coordinates `j : Fin d`
of `|μ.real {y | y j ≤ x j} - μ.real {y | y j ≤ z j}|`. -/
theorem abs_multivariateCdf_sub_le_sum_coord {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (x z : EuclideanSpace ℝ (Fin d)) :
    |multivariateCdf μ x - multivariateCdf μ z| ≤
      ∑ j : Fin d, |μ.real {y | y j ≤ x j} - μ.real {y | y j ≤ z j}| := by
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ min (x j) (z j)
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ max (x j) (z j)
  have hax := multivariateCdf_mono μ (x := a) (y := x) fun j ↦ min_le_left (x j) (z j)
  have hxb := multivariateCdf_mono μ (x := x) (y := b) fun j ↦ le_max_left (x j) (z j)
  have haz := multivariateCdf_mono μ (x := a) (y := z) fun j ↦ min_le_right (x j) (z j)
  have hzb := multivariateCdf_mono μ (x := z) (y := b) fun j ↦ le_max_right (x j) (z j)
  have hab_diff : |multivariateCdf μ x - multivariateCdf μ z| ≤
      multivariateCdf μ b - multivariateCdf μ a :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsub_orth : lowerOrthant a ⊆ lowerOrthant b :=
    lowerOrthant_mono fun j ↦ (min_le_left (x j) (z j)).trans (le_max_left (x j) (z j))
  have horth_diff :
      multivariateCdf μ b - multivariateCdf μ a = μ.real (lowerOrthant b \ lowerOrthant a) := by
    rw [multivariateCdf_def, multivariateCdf_def,
      ← measureReal_sdiff hsub_orth (measurableSet_lowerOrthant a)]
  have hcov :
      lowerOrthant b \ lowerOrthant a ⊆
        ⋃ j : Fin d, ({y : EuclideanSpace ℝ (Fin d) | y j ≤ b j} \ {y | y j ≤ a j}) := by
    rintro y ⟨hyb, hnya⟩
    rw [mem_lowerOrthant_iff] at hyb hnya
    push Not at hnya
    obtain ⟨j, haj⟩ := hnya
    exact mem_iUnion.mpr ⟨j, hyb j, not_le.mpr haj⟩
  have hcoord_eq (j : Fin d) :
      μ.real ({y : EuclideanSpace ℝ (Fin d) | y j ≤ b j} \ {y | y j ≤ a j}) =
        |μ.real {y | y j ≤ x j} - μ.real {y | y j ≤ z j}| := by
    have hmeas_a : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | y j ≤ a j} :=
      measurableSet_le (PiLp.continuous_apply 2 _ j).measurable measurable_const
    have hsub_j : {y : EuclideanSpace ℝ (Fin d) | y j ≤ a j} ⊆ {y | y j ≤ b j} := fun y hy ↦
      hy.trans ((min_le_left (x j) (z j)).trans (le_max_left (x j) (z j)))
    rw [measureReal_sdiff hsub_j hmeas_a]
    rcases le_total (x j) (z j) with hxz | hzx
    · have ha_eq : a j = x j := min_eq_left hxz
      have hb_eq : b j = z j := max_eq_right hxz
      have hle_m : μ.real {y : EuclideanSpace ℝ (Fin d) | y j ≤ x j} ≤ μ.real {y | y j ≤ z j} :=
        measureReal_mono fun y (hy : y j ≤ x j) ↦ hy.trans hxz
      rw [ha_eq, hb_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_m)]
    · have ha_eq : a j = z j := min_eq_right hzx
      have hb_eq : b j = x j := max_eq_left hzx
      have hle_m : μ.real {y : EuclideanSpace ℝ (Fin d) | y j ≤ z j} ≤ μ.real {y | y j ≤ x j} :=
        measureReal_mono fun y (hy : y j ≤ z j) ↦ hy.trans hzx
      rw [ha_eq, hb_eq, abs_of_nonneg (sub_nonneg.mpr hle_m)]
  calc
    |multivariateCdf μ x - multivariateCdf μ z|
        ≤ multivariateCdf μ b - multivariateCdf μ a := hab_diff
    _ = μ.real (lowerOrthant b \ lowerOrthant a) := horth_diff
    _ ≤ μ.real (⋃ j : Fin d, ({y : EuclideanSpace ℝ (Fin d) | y j ≤ b j} \ {y | y j ≤ a j})) :=
        measureReal_mono hcov
    _ ≤ ∑ j : Fin d,
          μ.real ({y : EuclideanSpace ℝ (Fin d) | y j ≤ b j} \ {y | y j ≤ a j}) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ j : Fin d, |μ.real {y | y j ≤ x j} - μ.real {y | y j ≤ z j}| := by simp_rw [hcoord_eq]

/-- Univariate quantile-grid helper: given `m : ℕ` with `1 / (m + 2) ≤ η` and a continuous `IsCdf`
function `H`, the `(m + 1)`-point quantile grid `g r = genInvCdf H ((r + 1) / (m + 2))` satisfies
`H (g 0) ≤ η` and approximates every `x ≥ g 0` within `η` under `H` and within `3 * η` under any
monotone `[0, 1]`-valued `F` that is `η`-close to `H` on `g`. -/
private lemma exists_cdf_quantile_grid_step (m : ℕ) {η : ℝ}
    (hm : 1 / ((m : ℝ) + 2) ≤ η) {H : ℝ → ℝ} (hH : IsCdf H) (hcont : Continuous H) :
    ∃ g : Fin (m + 1) → ℝ,
      H (g 0) ≤ η ∧
      ∀ x : ℝ, g 0 ≤ x → ∃ r : Fin (m + 1),
        |H x - H (g r)| ≤ η ∧
        ∀ F : ℝ → ℝ, Monotone F → (∀ t, F t ∈ Icc (0 : ℝ) 1) →
          (∀ k, |F (g k) - H (g k)| ≤ η) → |F x - F (g r)| ≤ 3 * η := by
  let D : ℝ := (m : ℝ) + 2
  have hD_pos : 0 < D := by positivity
  have hmD : 1 / D ≤ η := hm
  let g : Fin (m + 1) → ℝ := fun r ↦ genInvCdf H (((r : ℕ) + 1 : ℝ) / D)
  have hg_val (r : Fin (m + 1)) : H (g r) = (((r : ℕ) + 1 : ℝ) / D) := by
    have hr_lt : ((r : ℕ) : ℝ) < (m : ℝ) + 1 := by exact_mod_cast r.isLt
    have hu0 : 0 < (((r : ℕ) + 1 : ℝ) / D) := by positivity
    have hu1 : (((r : ℕ) + 1 : ℝ) / D) < 1 := (div_lt_one hD_pos).mpr (by dsimp [D]; linarith)
    exact hH.apply_genInvCdf hcont hu0 hu1
  refine ⟨g, ?_, fun x hx0 ↦ ?_⟩
  · rw [hg_val 0]; simpa [D] using hm
  · let S : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦ g r ≤ x
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx0⟩⟩
    let r : Fin (m + 1) := S.max' hS_ne
    have hgr_le : g r ≤ x := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    refine ⟨r, ?_, fun F hF_mono hF_bdd hF_grid ↦ ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (hH.monotone hgr_le))]
      by_cases hlt : (r : ℕ) + 1 < m + 1
      · let r' : Fin (m + 1) := ⟨(r : ℕ) + 1, hlt⟩
        have hr'_not : r' ∉ S := fun hmem ↦ Nat.not_succ_le_self (r : ℕ) (S.le_max' r' hmem)
        have hxr' : x < g r' := by simpa [S] using hr'_not
        have hle' : H x ≤ H (g r') := hH.monotone hxr'.le
        have hstep : H (g r') - H (g r) = 1 / D := by
          rw [hg_val r', hg_val r]
          have : ((r' : ℕ) : ℝ) = ((r : ℕ) : ℝ) + 1 := by simp [r']
          rw [this]; ring
        linarith
      · have hlast : (r : ℕ) = m := by omega
        have hval : H (g r) = 1 - 1 / D := by
          rw [hg_val r, hlast]; dsimp [D]; field_simp [hD_pos.ne']; ring
        linarith [hH.le_one x]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono hgr_le))]
      have hFr := (abs_sub_le_iff.mp (hF_grid r)).2
      have h1D_pos : 0 < 1 / D := by positivity
      by_cases hlt : (r : ℕ) + 1 < m + 1
      · let r' : Fin (m + 1) := ⟨(r : ℕ) + 1, hlt⟩
        have hr'_not : r' ∉ S := fun hmem ↦ Nat.not_succ_le_self (r : ℕ) (S.le_max' r' hmem)
        have hxr' : x < g r' := by simpa [S] using hr'_not
        have hle' : F x ≤ F (g r') := hF_mono hxr'.le
        have hFr' := (abs_sub_le_iff.mp (hF_grid r')).1
        have hstep : H (g r') - H (g r) = 1 / D := by
          rw [hg_val r', hg_val r]
          have : ((r' : ℕ) : ℝ) = ((r : ℕ) : ℝ) + 1 := by simp [r']
          rw [this]; ring
        linarith
      · have hlast : (r : ℕ) = m := by omega
        have hval : H (g r) = 1 - 1 / D := by
          rw [hg_val r, hlast]; dsimp [D]; field_simp [hD_pos.ne']; ring
        linarith [(hF_bdd x).2]

end ProbabilityTheory

/-! ### Multivariate Pólya theorem and non-degenerate Gaussian specializations -/

namespace MeasureTheory.ProbabilityMeasure

/-- **Multivariate Pólya theorem** for `ProbabilityMeasure`s on `EuclideanSpace ℝ (Fin d)`: if
`μs` converges weakly to `μ` along an arbitrary filter `l` and every coordinate hyperplane
`{y | y j = t}` has `μ`-measure zero, then `multivariateCdf (μs i)` converges uniformly on
`EuclideanSpace ℝ (Fin d)` to `multivariateCdf μ` in `multivariateKolmogorovDist`. -/
theorem tendsto_multivariateKolmogorovDist_of_tendsto {d : ℕ} {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμs : Tendsto μs l (𝓝 μ))
    (hatom : ∀ j : Fin d, ∀ t : ℝ, (μ : Measure (EuclideanSpace ℝ (Fin d))) {y | y j = t} = 0) :
    Tendsto (fun i ↦ multivariateKolmogorovDist
      (multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))))
      (multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))))) l (𝓝 0) := by
  by_cases hd : d = 0
  · subst hd
    have hzero (i : ι) :
        multivariateKolmogorovDist
          (multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin 0))))
          (multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin 0)))) = 0 := by
      refine le_antisymm ?_ (multivariateKolmogorovDist_nonneg _ _)
      rw [multivariateKolmogorovDist_multivariateCdf_le_iff]
      intro x; simp [multivariateCdf_fin_zero]
    simp_rw [hzero]; exact tendsto_const_nhds
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := ε / (8 * (d : ℝ))
    have hη : 0 < η := by positivity
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / η)
    have hm_le : 1 / ((m : ℝ) + 2) ≤ η := by
      have hm2_pos : 0 < (m : ℝ) + 2 := by positivity
      have hgt : 1 / η < (m : ℝ) + 2 := hm_gt.trans (by linarith)
      rw [div_le_iff₀ hm2_pos]
      have := (div_lt_iff₀ hη).mp hgt
      linarith
    let proj (j : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y j
    have hproj_cont (j : Fin d) : Continuous (proj j) := PiLp.continuous_apply 2 _ j
    let μj (j : Fin d) : ProbabilityMeasure ℝ := μ.map (proj j)
    let μsj (i : ι) (j : Fin d) : ProbabilityMeasure ℝ := (μs i).map (proj j)
    have hHj_cont (j : Fin d) : Continuous (cdf (μj j : Measure ℝ)) := by
      have hNo : NullSingletonClass (μj j : Measure ℝ) := ⟨fun t ↦ by
        change ((μ.map (proj j) : ProbabilityMeasure ℝ) : Measure ℝ) {t} = 0
        rw [μ.map_apply' (hproj_cont j).aemeasurable (measurableSet_singleton t)]
        exact hatom j t⟩
      exact Measure.continuous_cdf_of_noAtoms (μj j : Measure ℝ)
    obtain ⟨g, hg_spec⟩ := Classical.axiomOfChoice fun j : Fin d ↦
      ProbabilityTheory.exists_cdf_quantile_grid_step m hm_le
        (isCdf_cdf (μj j : Measure ℝ)) (hHj_cont j)
    let q (α : Fin d → Fin (m + 1)) : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j ↦ g j (α j)
    have hev_grid : ∀ᶠ i in l, ∀ α : Fin d → Fin (m + 1),
        |multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) (q α) -
          multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) (q α)| ≤ ε / 4 := by
      rw [eventually_all]; intro α
      have hcont_q := continuousAt_multivariateCdf_of_forall_coord_null
        (μ : Measure (EuclideanSpace ℝ (Fin d))) fun j ↦ hatom j (q α j)
      have ht := tendsto_multivariateCdf_of_tendsto_of_continuousAt hμs hcont_q
      have hball := Metric.closedBall_mem_nhds
        (multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) (q α))
        (by positivity : 0 < ε / 4)
      filter_upwards [ht.eventually hball] with i hi
      rwa [Real.dist_eq] at hi
    have hev_1d : ∀ᶠ i in l, ∀ (j : Fin d) (r : Fin (m + 1)),
        |cdf (μsj i j : Measure ℝ) (g j r) - cdf (μj j : Measure ℝ) (g j r)| ≤ η := by
      rw [eventually_all]; intro j; rw [eventually_all]; intro r
      have ht_map := tendsto_map_of_tendsto_of_continuous μs μ hμs (hproj_cont j)
      have ht_cdf :=
        tendsto_cdf_of_tendsto_of_continuousAt ht_map (hHj_cont j).continuousAt (x := g j r)
      have hball := Metric.closedBall_mem_nhds (cdf (μj j : Measure ℝ) (g j r)) hη
      filter_upwards [ht_cdf.eventually hball] with i hi
      rwa [Real.dist_eq] at hi
    have hcdf_proj (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (j : Fin d) (t : ℝ) :
        cdf (ν.map (proj j) : Measure ℝ) t =
          (ν : Measure (EuclideanSpace ℝ (Fin d))).real {y | y j ≤ t} := by
      change cdf ((ν : Measure _).map (proj j)) t = _
      exact Measure.cdf_map (ν : Measure _) (proj j) (hproj_cont j).aemeasurable t
    filter_upwards [hev_grid, hev_1d] with i hi_grid hi_1d
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (multivariateKolmogorovDist_nonneg _ _)]
    suffices hle :
        multivariateKolmogorovDist
          (multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))))
          (multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d)))) ≤ 3 * ε / 4 by linarith
    rw [multivariateKolmogorovDist_multivariateCdf_le_iff]
    intro x
    by_cases hlow : ∃ j : Fin d, x j < g j 0
    · obtain ⟨j, hj⟩ := hlow
      have hsub_x : lowerOrthant x ⊆ {y : EuclideanSpace ℝ (Fin d) | y j ≤ x j} :=
        fun y hy ↦ mem_lowerOrthant_iff.mp hy j
      have hμ_le : multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) x ≤ η := by
        calc
          multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) x
              ≤ (μ : Measure (EuclideanSpace ℝ (Fin d))).real {y | y j ≤ x j} := by
                rw [multivariateCdf_def]; exact measureReal_mono hsub_x
          _ = cdf (μj j : Measure ℝ) (x j) := (hcdf_proj μ j (x j)).symm
          _ ≤ cdf (μj j : Measure ℝ) (g j 0) := monotone_cdf (μj j : Measure ℝ) hj.le
          _ ≤ η := (hg_spec j).1
      have hμs_le : multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) x ≤ 2 * η := by
        have h1d := (abs_sub_le_iff.mp (hi_1d j 0)).1
        calc
          multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) x
              ≤ (μs i : Measure (EuclideanSpace ℝ (Fin d))).real {y | y j ≤ x j} := by
                rw [multivariateCdf_def]; exact measureReal_mono hsub_x
          _ = cdf (μsj i j : Measure ℝ) (x j) := (hcdf_proj (μs i) j (x j)).symm
          _ ≤ cdf (μsj i j : Measure ℝ) (g j 0) := monotone_cdf (μsj i j : Measure ℝ) hj.le
          _ ≤ cdf (μj j : Measure ℝ) (g j 0) + η := by linarith
          _ ≤ 2 * η := by linarith [(hg_spec j).1]
      have h0_μ := multivariateCdf_nonneg (μ : Measure (EuclideanSpace ℝ (Fin d))) x
      have h0_μs := multivariateCdf_nonneg (μs i : Measure (EuclideanSpace ℝ (Fin d))) x
      have h2η : 2 * η ≤ 3 * ε / 4 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
        have : 2 * η ≤ ε / 4 := by
          have : 2 * η = ε / (4 * (d : ℝ)) := by dsimp [η]; ring
          rw [this]
          exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
        linarith
      exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans h2η
    · push Not at hlow
      obtain ⟨α, hα_spec⟩ := Classical.axiomOfChoice fun j : Fin d ↦
        (hg_spec j).2 (x j) (hlow j)
      have hF_inc (j : Fin d) :
          |cdf (μsj i j : Measure ℝ) (x j) - cdf (μsj i j : Measure ℝ) (g j (α j))| ≤ 3 * η :=
        (hα_spec j).2 _ (monotone_cdf (μsj i j : Measure ℝ))
          (isCdf_cdf (μsj i j : Measure ℝ)).mem_Icc (hi_1d j)
      have hterm_μ (j : Fin d) :
          |(μ : Measure (EuclideanSpace ℝ (Fin d))).real {y | y j ≤ x j} -
            (μ : Measure (EuclideanSpace ℝ (Fin d))).real {y | y j ≤ (q α) j}| ≤ η := by
        have hqj : (q α) j = g j (α j) := rfl
        rw [hqj, ← hcdf_proj μ j (x j), ← hcdf_proj μ j (g j (α j))]
        exact (hα_spec j).1
      have hterm_μs (j : Fin d) :
          |(μs i : Measure (EuclideanSpace ℝ (Fin d))).real {y | y j ≤ x j} -
            (μs i : Measure (EuclideanSpace ℝ (Fin d))).real {y | y j ≤ (q α) j}| ≤ 3 * η := by
        have hqj : (q α) j = g j (α j) := rfl
        rw [hqj, ← hcdf_proj (μs i) j (x j), ← hcdf_proj (μs i) j (g j (α j))]
        exact hF_inc j
      have hμ_diff :
          |multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) x -
            multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) (q α)| ≤ (d : ℝ) * η :=
        (abs_multivariateCdf_sub_le_sum_coord _ x (q α)).trans
          ((Finset.sum_le_sum fun j _ ↦ hterm_μ j).trans_eq (by simp))
      have hμs_diff :
          |multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) x -
            multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) (q α)| ≤
            (d : ℝ) * (3 * η) :=
        (abs_multivariateCdf_sub_le_sum_coord _ x (q α)).trans
          ((Finset.sum_le_sum fun j _ ↦ hterm_μs j).trans_eq (by simp))
      have htri :
          |multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) x -
            multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) x| ≤
            |multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) x -
              multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) (q α)| +
              |multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) (q α) -
                multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) (q α)| +
              |multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) x -
                multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) (q α)| := by
        have h1 := abs_sub_le
          (multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) x)
          (multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) (q α))
          (multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) x)
        have h2 := abs_sub_le
          (multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))) (q α))
          (multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) (q α))
          (multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) x)
        rw [abs_sub_comm (multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) (q α))] at h2
        linarith
      have hgrid_α := hi_grid α
      have hη_eq : (d : ℝ) * (3 * η) + ε / 4 + (d : ℝ) * η = 3 * ε / 4 := by
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        dsimp [η]; field_simp [hd_ne]; ring
      linarith

/-- Two-sequence comparison under `ProbabilityTheory.multivariateKolmogorovDist`: if two families
`μs` and `νs` of probability measures on `EuclideanSpace ℝ (Fin d)` converge weakly along `l` to
the same limit `μ` having atomless coordinate marginals, then the multivariate Kolmogorov distance
between `multivariateCdf (μs i)` and `multivariateCdf (νs i)` converges to `0`. -/
theorem tendsto_multivariateKolmogorovDist_same {d : ℕ} {ι : Type*} {l : Filter ι}
    {μs νs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμs : Tendsto μs l (𝓝 μ)) (hνs : Tendsto νs l (𝓝 μ))
    (hatom : ∀ j : Fin d, ∀ t : ℝ, (μ : Measure (EuclideanSpace ℝ (Fin d))) {y | y j = t} = 0) :
    Tendsto (fun i ↦ multivariateKolmogorovDist
      (multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))))
      (multivariateCdf (νs i : Measure (EuclideanSpace ℝ (Fin d))))) l (𝓝 0) := by
  have h1 := tendsto_multivariateKolmogorovDist_of_tendsto hμs hatom
  have h2 := tendsto_multivariateKolmogorovDist_of_tendsto hνs hatom
  refine squeeze_zero (fun _ ↦ multivariateKolmogorovDist_nonneg _ _) (fun i ↦ ?_)
    (by simpa using h1.add h2)
  refine (multivariateKolmogorovDist_multivariateCdf_triangle
    (μs i : Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (νs i : Measure (EuclideanSpace ℝ (Fin d)))).trans_eq ?_
  rw [multivariateKolmogorovDist_comm
    (multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))))
    (multivariateCdf (νs i : Measure (EuclideanSpace ℝ (Fin d))))]

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.TendstoInDistribution

/-- **Multivariate Pólya theorem** for `MeasureTheory.TendstoInDistribution`: if random vectors
`X i` on `EuclideanSpace ℝ (Fin d)` converge in distribution along `l` to `Z` and every coordinate
`Z · j` is atomless under `μ'`, then `multivariateKolmogorovDist` between the laws of `X i` and `Z`
tends to `0` along `l`. -/
theorem tendsto_multivariateKolmogorovDist {d : ℕ} {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}
    {X : (i : ι) → Ω i → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (h : TendstoInDistribution X l Z μ μ')
    (hatom : ∀ j : Fin d, ∀ t : ℝ, μ' {ω | Z ω j = t} = 0) :
    Tendsto (fun i ↦ multivariateKolmogorovDist
      (multivariateCdf ((μ i).map (X i))) (multivariateCdf (μ'.map Z))) l (𝓝 0) := by
  refine ProbabilityMeasure.tendsto_multivariateKolmogorovDist_of_tendsto h.tendsto fun j t ↦ ?_
  change (μ'.map Z) {y : EuclideanSpace ℝ (Fin d) | y j = t} = 0
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | y j = t} :=
    measurableSet_eq_fun (PiLp.continuous_apply 2 _ j).measurable measurable_const
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hmeas]
  exact hatom j t

/-- Two-sequence comparison for `MeasureTheory.TendstoInDistribution`: if two families `X` and `Y`
converge in distribution along `l` to `Z` whose coordinates are atomless under `μ'`, then the
multivariate Kolmogorov distance between their joint cumulative distribution functions tends to
`0`. -/
theorem tendsto_multivariateKolmogorovDist_same {d : ℕ} {ι Ω' : Type*}
    {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {μ₁ : (i : ι) → Measure (Ω₁ i)} {μ₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}
    {X : (i : ι) → Ω₁ i → EuclideanSpace ℝ (Fin d)}
    {Y : (i : ι) → Ω₂ i → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hX : TendstoInDistribution X l Z μ₁ μ') (hY : TendstoInDistribution Y l Z μ₂ μ')
    (hatom : ∀ j : Fin d, ∀ t : ℝ, μ' {ω | Z ω j = t} = 0) :
    Tendsto (fun i ↦ multivariateKolmogorovDist
      (multivariateCdf ((μ₁ i).map (X i))) (multivariateCdf ((μ₂ i).map (Y i)))) l (𝓝 0) := by
  have h1 := hX.tendsto_multivariateKolmogorovDist hatom
  have h2 := hY.tendsto_multivariateKolmogorovDist hatom
  refine squeeze_zero (fun _ ↦ multivariateKolmogorovDist_nonneg _ _) (fun i ↦ ?_)
    (by simpa using h1.add h2)
  have hP₁ : IsProbabilityMeasure ((μ₁ i).map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.forall_aemeasurable i)).mpr inferInstance
  have hP₂ : IsProbabilityMeasure ((μ₂ i).map (Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (hY.forall_aemeasurable i)).mpr inferInstance
  have hPZ : IsProbabilityMeasure (μ'.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable_limit).mpr inferInstance
  refine (multivariateKolmogorovDist_multivariateCdf_triangle
    ((μ₁ i).map (X i)) (μ'.map Z) ((μ₂ i).map (Y i))).trans_eq ?_
  rw [multivariateKolmogorovDist_comm (multivariateCdf (μ'.map Z))
    (multivariateCdf ((μ₂ i).map (Y i)))]

end MeasureTheory.TendstoInDistribution

namespace ProbabilityTheory

/-- Every coordinate hyperplane `{y | y j = t}` has measure zero under
`multivariateGaussian m S` whenever `S` is positive semidefinite with strictly positive diagonal
entries `∀ j, 0 < S j j`. -/
theorem coord_null_multivariateGaussian {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) (hdiag : ∀ j : Fin d, 0 < S j j)
    (j : Fin d) (t : ℝ) :
    multivariateGaussian m S {y | y j = t} = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hS (i := j)
  have hv_ne : (S j j).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (hdiag j))
  have hNoAtoms : NullSingletonClass (gaussianReal (m j) (S j j).toNNReal) :=
    nullSingletonClass_gaussianReal hv_ne
  have hpre : {y : EuclideanSpace ℝ (Fin d) | y j = t} = (fun y ↦ y j) ⁻¹' ({t} : Set ℝ) := rfl
  rw [hpre, ← Measure.map_apply hmp.measurable (measurableSet_singleton t), hmp.map_eq]
  exact measure_singleton t

/-- Global continuity of `multivariateCdf (multivariateGaussian m S)` when `S.PosSemidef` and
`∀ j, 0 < S j j`. -/
theorem continuous_multivariateCdf_multivariateGaussian {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) (hdiag : ∀ j : Fin d, 0 < S j j) :
    Continuous (multivariateCdf (multivariateGaussian m S)) :=
  (continuous_multivariateCdf_iff_forall_coord_null _).mpr
    (coord_null_multivariateGaussian m S hS hdiag)

/-- **Multivariate Pólya theorem** specialized to a positive-diagonal multivariate Gaussian limit
`multivariateGaussian m S`. -/
theorem tendsto_multivariateKolmogorovDist_multivariateGaussian {d : ℕ} {ι : Type*}
    {l : Filter ι} {μs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (hdiag : ∀ j : Fin d, 0 < S j j)
    (hμs : Tendsto μs l (𝓝 (multivariateGaussian m S).toProbabilityMeasure)) :
    Tendsto (fun i ↦ multivariateKolmogorovDist
      (multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))))
      (multivariateCdf (multivariateGaussian m S))) l (𝓝 0) :=
  ProbabilityMeasure.tendsto_multivariateKolmogorovDist_of_tendsto hμs
    (coord_null_multivariateGaussian m S hS hdiag)

/-- Triangle-inequality comparison of two families of probability measures converging weakly to the
same positive-diagonal multivariate Gaussian limit `multivariateGaussian m S`. -/
theorem tendsto_multivariateKolmogorovDist_same_multivariateGaussian {d : ℕ} {ι : Type*}
    {l : Filter ι} {μs νs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (hdiag : ∀ j : Fin d, 0 < S j j)
    (hμs : Tendsto μs l (𝓝 (multivariateGaussian m S).toProbabilityMeasure))
    (hνs : Tendsto νs l (𝓝 (multivariateGaussian m S).toProbabilityMeasure)) :
    Tendsto (fun i ↦ multivariateKolmogorovDist
      (multivariateCdf (μs i : Measure (EuclideanSpace ℝ (Fin d))))
      (multivariateCdf (νs i : Measure (EuclideanSpace ℝ (Fin d))))) l (𝓝 0) :=
  ProbabilityMeasure.tendsto_multivariateKolmogorovDist_same hμs hνs
    (coord_null_multivariateGaussian m S hS hdiag)

end ProbabilityTheory

namespace MeasureTheory.TendstoInDistribution

/-- **Multivariate Pólya theorem** for random vectors converging in distribution to a limit `Z`
with positive-diagonal Gaussian law `μ'.map Z = multivariateGaussian m S`. -/
theorem tendsto_multivariateKolmogorovDist_gaussian {d : ℕ} {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}
    {X : (i : ι) → Ω i → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (h : TendstoInDistribution X l Z μ μ')
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hlaw : μ'.map Z = multivariateGaussian m S)
    (hS : S.PosSemidef) (hdiag : ∀ j : Fin d, 0 < S j j) :
    Tendsto (fun i ↦ multivariateKolmogorovDist
      (multivariateCdf ((μ i).map (X i)))
      (multivariateCdf (multivariateGaussian m S))) l (𝓝 0) := by
  rw [← hlaw]
  refine h.tendsto_multivariateKolmogorovDist fun j t ↦ ?_
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | y j = t} :=
    measurableSet_eq_fun (PiLp.continuous_apply 2 _ j).measurable measurable_const
  change μ' (Z ⁻¹' {y : EuclideanSpace ℝ (Fin d) | y j = t}) = 0
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable_limit hmeas, hlaw]
  exact coord_null_multivariateGaussian m S hS hdiag j t

end MeasureTheory.TendstoInDistribution

namespace ProbabilityTheory

/-- Triangle-inequality comparison for two families of random vectors converging in distribution to
limits sharing the same positive-diagonal Gaussian law `multivariateGaussian m S`. -/
theorem tendsto_multivariateKolmogorovDist_same_gaussian_law {d : ℕ} {ι Ω₁' Ω₂' : Type*}
    {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {μ₁ : (i : ι) → Measure (Ω₁ i)} {μ₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)]
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂'] {μ₁' : Measure Ω₁'} {μ₂' : Measure Ω₂'}
    [IsProbabilityMeasure μ₁'] [IsProbabilityMeasure μ₂'] {l : Filter ι}
    {X : (i : ι) → Ω₁ i → EuclideanSpace ℝ (Fin d)}
    {Y : (i : ι) → Ω₂ i → EuclideanSpace ℝ (Fin d)}
    {Z₁ : Ω₁' → EuclideanSpace ℝ (Fin d)} {Z₂ : Ω₂' → EuclideanSpace ℝ (Fin d)}
    (hX : TendstoInDistribution X l Z₁ μ₁ μ₁') (hY : TendstoInDistribution Y l Z₂ μ₂ μ₂')
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hlaw₁ : μ₁'.map Z₁ = multivariateGaussian m S)
    (hlaw₂ : μ₂'.map Z₂ = multivariateGaussian m S)
    (hS : S.PosSemidef) (hdiag : ∀ j : Fin d, 0 < S j j) :
    Tendsto (fun i ↦ multivariateKolmogorovDist
      (multivariateCdf ((μ₁ i).map (X i))) (multivariateCdf ((μ₂ i).map (Y i)))) l (𝓝 0) := by
  have h1 := hX.tendsto_multivariateKolmogorovDist_gaussian hlaw₁ hS hdiag
  have h2 := hY.tendsto_multivariateKolmogorovDist_gaussian hlaw₂ hS hdiag
  refine squeeze_zero (fun _ ↦ multivariateKolmogorovDist_nonneg _ _) (fun i ↦ ?_)
    (by simpa using h1.add h2)
  have hP₁ : IsProbabilityMeasure ((μ₁ i).map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.forall_aemeasurable i)).mpr inferInstance
  have hP₂ : IsProbabilityMeasure ((μ₂ i).map (Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (hY.forall_aemeasurable i)).mpr inferInstance
  refine (multivariateKolmogorovDist_multivariateCdf_triangle
    ((μ₁ i).map (X i)) (multivariateGaussian m S) ((μ₂ i).map (Y i))).trans_eq ?_
  rw [multivariateKolmogorovDist_comm (multivariateCdf (multivariateGaussian m S))
    (multivariateCdf ((μ₂ i).map (Y i)))]

/-! ### Sharpness of marginal-atomlessness hypotheses -/

/-- **Sharpness of the positive-diagonal hypothesis in the multivariate Pólya theorem (`d ≥ 1`)**:
for `S = 0`, `S.PosSemidef` holds and the Dirac sequence at `(n + 1)⁻¹ • 1` converges weakly to
`multivariateGaussian 0 0`, yet `multivariateKolmogorovDist` equals `1` for every `n : ℕ` and
fails to converge to `0`. -/
theorem not_tendsto_multivariateKolmogorovDist_dirac_zero {d : ℕ} (hd : 1 ≤ d) :
    let S : Matrix (Fin d) (Fin d) ℝ := 0
    let z : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun n ↦ WithLp.toLp 2 fun _ ↦ 1 / ((n : ℝ) + 1)
    let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      fun n ↦ (Measure.dirac (z n)).toProbabilityMeasure
    S.PosSemidef ∧
      Tendsto μs atTop (𝓝 (multivariateGaussian 0 S).toProbabilityMeasure) ∧
      (∀ n : ℕ, multivariateKolmogorovDist
        (multivariateCdf (μs n : Measure (EuclideanSpace ℝ (Fin d))))
        (multivariateCdf (multivariateGaussian 0 S)) = 1) ∧
      ¬ Tendsto (fun n ↦ multivariateKolmogorovDist
        (multivariateCdf (μs n : Measure (EuclideanSpace ℝ (Fin d))))
        (multivariateCdf (multivariateGaussian 0 S))) atTop (𝓝 0) := by
  intro S z μs
  have hS : S.PosSemidef := Matrix.PosSemidef.zero
  have hgauss_zero : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S = Measure.dirac 0 := by
    simp [multivariateGaussian, S]
  have hz_lim : Tendsto z atTop (𝓝 (0 : EuclideanSpace ℝ (Fin d))) := by
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) =
        (EuclideanSpace.equiv (Fin d) ℝ).symm (0 : Fin d → ℝ) := rfl
    rw [h0]
    exact (((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).tendsto 0).comp
      (tendsto_pi_nhds.mpr fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat)
  have hweak : Tendsto μs atTop (𝓝 (multivariateGaussian 0 S).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
    intro f
    have hf_meas : Measurable fun x ↦ (f x : ℝ≥0∞) :=
      (ENNReal.continuous_coe.comp f.continuous).measurable
    simp_rw [μs, hgauss_zero, Measure.coe_toProbabilityMeasure, lintegral_dirac' _ hf_meas]
    exact ((ENNReal.continuous_coe.comp f.continuous).tendsto 0).comp hz_lim
  have hdist_one (n : ℕ) :
      multivariateKolmogorovDist
        (multivariateCdf (μs n : Measure (EuclideanSpace ℝ (Fin d))))
        (multivariateCdf (multivariateGaussian 0 S)) = 1 := by
    refine le_antisymm (multivariateKolmogorovDist_multivariateCdf_le_one _ _) ?_
    have hzn_not : z n ∉ lowerOrthant (0 : EuclideanSpace ℝ (Fin d)) := by
      rw [mem_lowerOrthant_iff]
      push Not
      refine ⟨⟨0, hd⟩, ?_⟩
      change (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity
    have hcdf_n :
        multivariateCdf (μs n : Measure (EuclideanSpace ℝ (Fin d))) 0 = 0 := by
      simp [multivariateCdf_def, μs, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_lowerOrthant 0), Set.indicator_of_notMem hzn_not]
    have hcdf_0 : multivariateCdf (multivariateGaussian 0 S) 0 = 1 := by
      simp [multivariateCdf_def, hgauss_zero, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_lowerOrthant 0)]
    have hle := abs_multivariateCdf_sub_le_multivariateKolmogorovDist
      (μs n : Measure (EuclideanSpace ℝ (Fin d))) (multivariateGaussian 0 S) 0
    rw [hcdf_n, hcdf_0] at hle
    norm_num at hle
    exact hle
  refine ⟨hS, hweak, hdist_one, fun hlim ↦ ?_⟩
  simp_rw [hdist_one] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **Planar rank-one Gaussian sharpness counterexample (`d = 2`)**: the covariance matrix
`S = Matrix.diagonal ![0, 1]` is positive semidefinite with `0 < S 1 1 = 1` and `S 0 0 = 0`, and
`γ = multivariateGaussian 0 S` is jointly atomless (`NullSingletonClass γ`), yet shifting along
the first coordinate by `(n + 1)⁻¹` produces random vectors converging everywhere (and in
distribution) to `id` under `γ` whose `multivariateKolmogorovDist` is bounded below by `1 / 2`
for all `n : ℕ`. Thus joint point-atomlessness does not suffice for multivariate Pólya in
dimension `d ≥ 2` without atomlessness of every coordinate marginal. -/
theorem not_tendsto_multivariateKolmogorovDist_rank_one_gaussian :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let γ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S
    let X : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun n y ↦ y + WithLp.toLp 2 ![1 / ((n : ℝ) + 1), 0]
    S.PosSemidef ∧ 0 < S 1 1 ∧ S 0 0 = 0 ∧ NullSingletonClass γ ∧
      TendstoInDistribution X atTop id (fun _ ↦ γ) γ ∧
      (∀ n : ℕ, (1 / 2 : ℝ) ≤
        multivariateKolmogorovDist (multivariateCdf (γ.map (X n))) (multivariateCdf γ)) ∧
      ¬ Tendsto (fun n ↦
        multivariateKolmogorovDist (multivariateCdf (γ.map (X n))) (multivariateCdf γ))
        atTop (𝓝 0) := by
  intro S γ X
  have hS : S.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hS11 : 0 < S 1 1 := by simp [S]
  have hS00 : S 0 0 = 0 := by simp [S]
  have hmp0 := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := (0 : Fin 2))
  have hmp1 := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := (1 : Fin 2))
  have hmap0 : γ.map (fun y ↦ y 0) = Measure.dirac 0 := by
    simpa [γ, S, gaussianReal_zero_var] using hmp0.map_eq
  have hmap1 : γ.map (fun y ↦ y 1) = gaussianReal 0 1 := by
    simpa [γ, S] using hmp1.map_eq
  have hNoAtoms : NullSingletonClass γ := by
    refine ⟨fun z ↦ ?_⟩
    have h1_no : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    have hsub : ({z} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (fun y ↦ y 1) ⁻¹' {z 1} :=
      fun y hy ↦ by rw [mem_singleton_iff.mp hy]; rfl
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply hmp1.measurable (measurableSet_singleton (z 1)), hmap1]
    exact measure_singleton (z 1)
  have hX_meas (n : ℕ) : Measurable (X n) := measurable_id.add measurable_const
  have hX_lim (y : EuclideanSpace ℝ (Fin 2)) : Tendsto (fun n ↦ X n y) atTop (𝓝 y) := by
    have hshift : Tendsto (fun n : ℕ ↦ WithLp.toLp 2 ![(1 : ℝ) / ((n : ℝ) + 1), 0])
        atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm (0 : Fin 2 → ℝ) := rfl
      rw [h0]
      refine (((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).tendsto 0).comp
        (tendsto_pi_nhds.mpr fun i ↦ ?_)
      fin_cases i
      · exact tendsto_one_div_add_atTop_nhds_zero_nat
      · exact tendsto_const_nhds
    simpa [X] using tendsto_const_nhds.add hshift
  have hX_dist : TendstoInDistribution X atTop id (fun _ ↦ γ) γ :=
    tendstoInDistribution_of_ae_tendsto (fun n ↦ (hX_meas n).aemeasurable) aemeasurable_id
      (Eventually.of_forall hX_lim)
  have hae_y0 : ∀ᵐ y ∂γ, y 0 = 0 := by
    rw [ae_iff]
    have hpre : {y : EuclideanSpace ℝ (Fin 2) | y 0 ≠ 0} = (fun y ↦ y 0) ⁻¹' ({0}ᶜ : Set ℝ) :=
      rfl
    rw [hpre, ← Measure.map_apply hmp0.measurable (measurableSet_singleton 0).compl, hmap0]
    simp
  have hcdf_Xn (n : ℕ) : multivariateCdf (γ.map (X n)) 0 = 0 := by
    rw [multivariateCdf_map (hX_meas n).aemeasurable 0]
    have hsub_null : {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, X n y i ≤ 0} ⊆
        {y | y 0 ≠ 0} := by
      intro y hy hy0
      have h0 : X n y 0 ≤ 0 := hy 0
      have hpos : (0 : ℝ) < X n y 0 := by
        change (0 : ℝ) < y 0 + 1 / ((n : ℝ) + 1)
        rw [hy0, zero_add]; positivity
      exact not_lt_of_ge h0 hpos
    have hnull : γ {y | ∀ i : Fin 2, X n y i ≤ 0} = 0 :=
      measure_mono_null hsub_null (ae_iff.mp hae_y0)
    simp only [PiLp.zero_apply]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hcdf_γ : multivariateCdf γ 0 = 1 / 2 := by
    rw [multivariateCdf_def]
    have hae_eq : (lowerOrthant (0 : EuclideanSpace ℝ (Fin 2)) : Set _) =ᵐ[γ]
        {y : EuclideanSpace ℝ (Fin 2) | y 1 ≤ 0} := by
      filter_upwards [hae_y0] with y hy0
      simp only [mem_lowerOrthant_iff, PiLp.zero_apply]
      refine ⟨fun h ↦ h 1, fun h1 i ↦ ?_⟩
      fin_cases i
      · exact hy0.le
      · exact h1
    rw [measureReal_congr hae_eq]
    have hcdf1 := Measure.cdf_map γ (fun y ↦ y 1) hmp1.measurable.aemeasurable 0
    change γ.real ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ⁻¹' Iic 0) = 1 / 2
    rw [← hcdf1, hmap1]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hhalf_le (n : ℕ) :
      (1 / 2 : ℝ) ≤
        multivariateKolmogorovDist (multivariateCdf (γ.map (X n))) (multivariateCdf γ) := by
    have hP_Xn : IsProbabilityMeasure (γ.map (X n)) :=
      (Measure.isProbabilityMeasure_map_iff (hX_meas n).aemeasurable).mpr inferInstance
    have hle := abs_multivariateCdf_sub_le_multivariateKolmogorovDist (γ.map (X n)) γ 0
    rw [hcdf_Xn n, hcdf_γ] at hle
    norm_num at hle
    exact hle
  refine ⟨hS, hS11, hS00, hNoAtoms, hX_dist, hhalf_le, fun hlim ↦ ?_⟩
  have hle0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' hlim hhalf_le
  norm_num at hle0

end ProbabilityTheory
