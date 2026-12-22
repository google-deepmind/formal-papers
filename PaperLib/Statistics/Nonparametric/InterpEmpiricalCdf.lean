/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Linearly Interpolated Empirical Distribution Functions and Convex Jensen Monotonicity

This module develops the piecewise-linearly interpolated empirical cumulative distribution function
`ProbabilityTheory.interpEmpiricalCdf` of a finite real sample `x : Fin n → ℝ`, built directly on
`TauCeti.orderStatistic` and compared uniformly against `ProbabilityTheory.empiricalCdfOfFintype`.
On samples with distinct entries, `interpEmpiricalCdf x` interpolates linearly between adjacent
order statistics `(x_{(k)}, (k + 1) / n)` and `(x_{(k + 1)}, (k + 2) / n)`, equals `0` strictly
below the sample minimum, and equals `1` at and above the sample maximum. On arbitrary samples with
possible ties, it remains well-defined, valued in `[0, 1]`, monotone nondecreasing, permutation
invariant, positive-affine invariant, Borel jointly measurable on `(Fin n → ℝ) × ℝ`, and within
uniform distance `n⁻¹` above `empiricalCdfOfFintype x`.

For strictly increasing convex transformations `φ` on a set `I` containing all sample entries of an
injective tuple `x`, the piecewise-linear upper envelope of the secant lines connecting
`(x_{(k)}, φ(x_{(k)}))` is globally convex, agrees with `φ` at every order statistic, and pulls
back `interpEmpiricalCdf (φ ∘ x)` to `interpEmpiricalCdf x`. Combining finite Jensen's inequality
with monotonicity yields the deterministic convex-order dominance inequality for weighted
order-statistic averages.

## Main definitions

- `ProbabilityTheory.interpEmpiricalCdf`: the linearly interpolated empirical cumulative
  distribution function of a finite real sample `x : Fin n → ℝ`.

## Main results

- `ProbabilityTheory.interpEmpiricalCdf_def`, `ProbabilityTheory.interpEmpiricalCdf_zero`,
  `ProbabilityTheory.interpEmpiricalCdf_of_lt_min`,
  `ProbabilityTheory.interpEmpiricalCdf_of_max_le`, `ProbabilityTheory.interpEmpiricalCdf_Ico`,
  `ProbabilityTheory.interpEmpiricalCdf_of_orderStatistic_eq`,
  `ProbabilityTheory.interpEmpiricalCdf_between`: unfolding and exact branch evaluations of the
  linearly interpolated empirical CDF.
- `ProbabilityTheory.interpEmpiricalCdf_nonneg`, `ProbabilityTheory.interpEmpiricalCdf_le_one`,
  `ProbabilityTheory.monotone_interpEmpiricalCdf`, `ProbabilityTheory.interpEmpiricalCdf_comp_perm`,
  `ProbabilityTheory.interpEmpiricalCdf_const`, `ProbabilityTheory.interpEmpiricalCdf_affine`,
  `ProbabilityTheory.measurable_interpEmpiricalCdf`: range bounds, monotonicity, symmetry,
  constant-sample reduction, positive-affine invariance, and joint Borel measurability.
- `ProbabilityTheory.empiricalCdfOfFintype_le_interpEmpiricalCdf`,
  `ProbabilityTheory.interpEmpiricalCdf_sub_empiricalCdfOfFintype_le`,
  `ProbabilityTheory.abs_interpEmpiricalCdf_sub_empiricalCdfOfFintype_le`: uniform `n⁻¹` proximity
  to the step empirical distribution function `ProbabilityTheory.empiricalCdfOfFintype`.
- `ProbabilityTheory.interpEmpiricalCdf_fin_two_midpoint`,
  `ProbabilityTheory.three_fourths_le_interpEmpiricalCdf_fin_two_midpoint`,
  `ProbabilityTheory.le_interpEmpiricalCdf_iff_orderStatistic_le`,
  `ProbabilityTheory.lt_interpEmpiricalCdf_iff_orderStatistic_lt`,
  `ProbabilityTheory.two_thirds_le_interpEmpiricalCdf_fin_three_iff`,
  `ProbabilityTheory.two_thirds_lt_interpEmpiricalCdf_fin_three_iff`: exact `Fin 2` midpoint
  evaluation and quantile-rank threshold characterizations including the `Fin 3` sample median.
- `ProbabilityTheory.interpEmpiricalCdf_sum_le_comp_of_convexOn`,
  `ProbabilityTheory.exists_interpEmpiricalCdf_sum_lt_comp_of_convexOn`,
  `ProbabilityTheory.exists_interpEmpiricalCdf_comp_lt_of_not_convexOn`: convex Jensen
  monotonicity for weighted order-statistic averages, together with strict convex improvement and
  non-convex reversal witnesses on `Fin 3`.

## References

- G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*,
  Society for Industrial and Applied Mathematics, 2009, `doi:10.1137/1.9780898719017`,
  ISBN `978-0-89871-684-9`.
- L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*,
  Springer, New York, 2004, `doi:10.1007/978-0-387-21736-9`, ISBN `0-387-40272-1`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  `doi:10.1007/978-3-030-61871-1`, ISBN `978-3-030-61870-4`.
* Tommaso Lando, Mohammed Es-Salih Benjrada, *A new class of tests for convex-ordered families
  based on expected order statistics*, arXiv:2501.14075 (2025) (source licensed under CC BY
  4.0).

## Tags

empirical distribution function, order statistics, linear interpolation, convex order,
Jensen inequality
-/

public section

namespace ProbabilityTheory

/-! ### Auxiliary Order-Statistic Lemmas -/

section OrderStatisticAux

private lemma monotone_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    Monotone (fun i : Fin n ↦ TauCeti.orderStatistic i x) := fun _ _ hij ↦ by
  simp only [TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hij

private lemma strictMono_orderStatistic_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    StrictMono (fun i : Fin n ↦ TauCeti.orderStatistic i x) :=
  (monotone_orderStatistic x).strictMono_of_injective fun _ _ h ↦ by
    dsimp only at h
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def] at h
    exact (Tuple.sort x).injective (hx h)

private lemma orderStatistic_eq_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (i : Fin n) :
    TauCeti.orderStatistic i x = x i := by
  rw [TauCeti.orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x)
    (show Monotone (x ∘ Equiv.refl (Fin n)) from hx)) i

private lemma exists_orderStatistic_Ico {n : ℕ} [NeZero n] (x : Fin n → ℝ) {t : ℝ}
    (hlo : TauCeti.orderStatistic 0 x ≤ t)
    (hhi : t < TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x) :
    ∃ (k : Fin n) (hk : (k : ℕ) + 1 < n),
      TauCeti.orderStatistic k x ≤ t ∧ t < TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk⟩ x := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ TauCeti.orderStatistic i x ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
  let k : Fin n := S.max' hS
  have hk_mem : TauCeti.orderStatistic k x ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hk_lt : (k : ℕ) + 1 < n := by
    by_contra h
    have hkn : k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ :=
      Fin.ext (by dsimp only; have := k.isLt; have := NeZero.pos n; omega)
    exact not_le_of_gt hhi (hkn ▸ hk_mem)
  have hk_gt : t < TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk_lt⟩ x := by
    by_contra h
    have hle : (⟨(k : ℕ) + 1, hk_lt⟩ : Fin n) ≤ k :=
      Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h⟩)
    have : (k : ℕ) + 1 ≤ (k : ℕ) := hle
    omega
  exact ⟨k, hk_lt, hk_mem, hk_gt⟩

private lemma eq_of_orderStatistic_Ico {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    {i j : Fin n} {hi : (i : ℕ) + 1 < n} {hj : (j : ℕ) + 1 < n}
    (hi₁ : TauCeti.orderStatistic i x ≤ t) (hi₂ : t < TauCeti.orderStatistic ⟨(i : ℕ) + 1, hi⟩ x)
    (hj₁ : TauCeti.orderStatistic j x ≤ t) (hj₂ : t < TauCeti.orderStatistic ⟨(j : ℕ) + 1, hj⟩ x) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge ((monotone_orderStatistic x (Nat.succ_le_of_lt hlt)).trans hj₁) hi₂
  · exact not_lt_of_ge ((monotone_orderStatistic x (Nat.succ_le_of_lt hgt)).trans hi₁) hj₂

private lemma card_filter_le_of_orderStatistic_Ico {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    {k : Fin n} {hk : (k : ℕ) + 1 < n}
    (hlo : TauCeti.orderStatistic k x ≤ t)
    (hhi : t < TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk⟩ x) :
    (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card = (k : ℕ) + 1 := by
  have hgt : (k : ℕ) < (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card :=
    (TauCeti.orderStatistic_le_iff k x t).mp hlo
  have hle : ¬ ((k : ℕ) + 1 < (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card) := by
    rw [← TauCeti.orderStatistic_le_iff ⟨(k : ℕ) + 1, hk⟩ x t]
    exact not_le_of_gt hhi
  omega

private lemma interp_frac_bounds {a b t : ℝ} (hlo : a ≤ t) (hhi : t < b) :
    0 ≤ (t - a) / (b - a) ∧ (t - a) / (b - a) < 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr (lt_of_le_of_lt hlo hhi)).le,
    (div_lt_one (sub_pos.mpr (lt_of_le_of_lt hlo hhi))).mpr (sub_lt_sub_right hhi _)⟩

end OrderStatisticAux

/-! ### Definition and Branch Evaluations -/

section InterpEmpiricalCdfDef

/-- The linearly interpolated empirical cumulative distribution function of a finite real sample
`x : Fin n → ℝ` evaluated at `t : ℝ`. It returns `0` when `n = 0` or `t` lies strictly below the
minimum order statistic, `1` when `t` is at least the maximum order statistic, and otherwise
interpolates linearly between `((k + 1) : ℝ) / n` and `((k + 2) : ℝ) / n` across the interval
`[x_{(k)}, x_{(k + 1)})`, where `k` is the largest index with `x_{(k)} ≤ t`. -/
@[expose] noncomputable def interpEmpiricalCdf {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  if hn : n = 0 then 0
  else
    let s : Fin n → ℝ := fun i ↦ TauCeti.orderStatistic i x
    let hpos : 0 < n := Nat.pos_of_ne_zero hn
    if hlt : t < s ⟨0, hpos⟩ then 0
    else if hge : s ⟨n - 1, Nat.sub_lt hpos one_pos⟩ ≤ t then 1
    else
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦ s i ≤ t
      have hS : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hlt⟩⟩
      let k : Fin n := S.max' hS
      have hk_lt : (k : ℕ) + 1 < n := by
        by_contra h
        have hkn : k = ⟨n - 1, Nat.sub_lt hpos one_pos⟩ :=
          Fin.ext (by dsimp only; have := k.isLt; omega)
        exact hge (hkn ▸ (Finset.mem_filter.mp (Finset.max'_mem S hS)).2)
      (((k : ℕ) + 1 : ℝ) + (t - s k) / (s ⟨(k : ℕ) + 1, hk_lt⟩ - s k)) / (n : ℝ)

/-- Unfolding identity for `ProbabilityTheory.interpEmpiricalCdf`. Downstream proofs should
generally prefer the branch lemmas `interpEmpiricalCdf_zero`, `interpEmpiricalCdf_of_lt_min`,
`interpEmpiricalCdf_of_max_le`, and `interpEmpiricalCdf_Ico`. -/
lemma interpEmpiricalCdf_def {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    interpEmpiricalCdf x t =
      if hn : n = 0 then 0
      else
        let s : Fin n → ℝ := fun i ↦ TauCeti.orderStatistic i x
        let hpos : 0 < n := Nat.pos_of_ne_zero hn
        if hlt : t < s ⟨0, hpos⟩ then 0
        else if hge : s ⟨n - 1, Nat.sub_lt hpos one_pos⟩ ≤ t then 1
        else
          let S : Finset (Fin n) := Finset.univ.filter fun i ↦ s i ≤ t
          have hS : S.Nonempty :=
            ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hlt⟩⟩
          let k : Fin n := S.max' hS
          have hk_lt : (k : ℕ) + 1 < n := by
            by_contra h
            have hkn : k = ⟨n - 1, Nat.sub_lt hpos one_pos⟩ :=
              Fin.ext (by dsimp only; have := k.isLt; omega)
            exact hge (hkn ▸ (Finset.mem_filter.mp (Finset.max'_mem S hS)).2)
          (((k : ℕ) + 1 : ℝ) + (t - s k) / (s ⟨(k : ℕ) + 1, hk_lt⟩ - s k)) / (n : ℝ) :=
  rfl

/-- On an empty sample (`n = 0`), `ProbabilityTheory.interpEmpiricalCdf` is identically `0`. -/
@[simp, grind =]
lemma interpEmpiricalCdf_zero (x : Fin 0 → ℝ) (t : ℝ) : interpEmpiricalCdf x t = 0 := by
  rw [interpEmpiricalCdf_def]; simp only [↓reduceDIte]

/-- Strictly below the minimum order statistic of a nonempty sample,
`ProbabilityTheory.interpEmpiricalCdf` evaluates to `0`. -/
theorem interpEmpiricalCdf_of_lt_min {n : ℕ} [NeZero n] (x : Fin n → ℝ) {t : ℝ}
    (ht : t < TauCeti.orderStatistic 0 x) :
    interpEmpiricalCdf x t = 0 := by
  rw [interpEmpiricalCdf_def]
  have hlt : t < TauCeti.orderStatistic ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ x := ht
  simp only [NeZero.ne n, ↓reduceDIte, hlt]

/-- At or above the maximum order statistic of a nonempty sample,
`ProbabilityTheory.interpEmpiricalCdf` evaluates to `1`. -/
theorem interpEmpiricalCdf_of_max_le {n : ℕ} [NeZero n] (x : Fin n → ℝ) {t : ℝ}
    (ht : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x ≤ t) :
    interpEmpiricalCdf x t = 1 := by
  rw [interpEmpiricalCdf_def]
  have hmin_le : TauCeti.orderStatistic ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ x ≤ t :=
    (monotone_orderStatistic x (Fin.zero_le _)).trans ht
  simp only [NeZero.ne n, ↓reduceDIte, not_lt.mpr hmin_le, ht]

/-- Exact linear formula for `ProbabilityTheory.interpEmpiricalCdf` on any half-open order-statistic
interval `[x_{(i)}, x_{(i + 1)})`, valid for every sample `x : Fin n → ℝ` (including samples with
ties). -/
theorem interpEmpiricalCdf_Ico {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) + 1 < n) {t : ℝ}
    (hlo : TauCeti.orderStatistic i x ≤ t)
    (hhi : t < TauCeti.orderStatistic ⟨(i : ℕ) + 1, hi⟩ x) :
    interpEmpiricalCdf x t =
      (((i : ℕ) + 1 : ℝ) +
        (t - TauCeti.orderStatistic i x) /
          (TauCeti.orderStatistic ⟨(i : ℕ) + 1, hi⟩ x - TauCeti.orderStatistic i x)) / (n : ℝ) := by
  have hn : n ≠ 0 := by omega
  have : NeZero n := ⟨hn⟩
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hmin_le : TauCeti.orderStatistic ⟨0, hpos⟩ x ≤ t :=
    (monotone_orderStatistic x (Fin.zero_le i)).trans hlo
  have hlt_max : t < TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hpos one_pos⟩ x :=
    lt_of_lt_of_le hhi (monotone_orderStatistic x (show (⟨(i : ℕ) + 1, hi⟩ : Fin n) ≤
      ⟨n - 1, Nat.sub_lt hpos one_pos⟩ from Nat.le_sub_one_of_lt hi))
  rw [interpEmpiricalCdf_def]
  simp only [hn, ↓reduceDIte, not_lt.mpr hmin_le, not_le_of_gt hlt_max]
  set S : Finset (Fin n) := Finset.univ.filter fun j ↦ TauCeti.orderStatistic j x ≤ t
  have hS : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin_le⟩⟩
  have hmax : S.max' hS = i := by
    apply le_antisymm
    · refine Finset.max'_le S hS i fun j hj ↦ ?_
      by_contra hnot
      exact not_lt_of_ge ((monotone_orderStatistic x (Nat.succ_le_of_lt (lt_of_not_ge hnot))).trans
        (Finset.mem_filter.mp hj).2) hhi
    · exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩)
  have hk_lt : (S.max' hS : ℕ) + 1 < n := by rw [hmax]; exact hi
  have hnext : (⟨(S.max' hS : ℕ) + 1, hk_lt⟩ : Fin n) = ⟨(i : ℕ) + 1, hi⟩ :=
    Fin.ext (by simp [hmax])
  rw [hnext, hmax]

/-- At each order statistic `x_{(i)}` of an injective sample `x : Fin n → ℝ`,
`ProbabilityTheory.interpEmpiricalCdf` evaluates to `(i + 1) / n`. -/
theorem interpEmpiricalCdf_of_orderStatistic_eq {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) :
    interpEmpiricalCdf x (TauCeti.orderStatistic i x) = ((i : ℕ) + 1 : ℝ) / (n : ℝ) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.isLt)⟩
  by_cases hi : (i : ℕ) + 1 < n
  · rw [interpEmpiricalCdf_Ico x i hi le_rfl
      (strictMono_orderStatistic_of_injective hx (Nat.lt_succ_self (i : ℕ))),
      sub_self, zero_div, add_zero]
  · have hlast : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ :=
      Fin.ext (by dsimp only; have := i.isLt; omega)
    have hcast : ((i : ℕ) + 1 : ℝ) = (n : ℝ) := by
      exact_mod_cast (show (i : ℕ) + 1 = n by have := i.isLt; omega)
    rw [hlast, interpEmpiricalCdf_of_max_le x le_rfl, ← hlast, hcast,
      div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Exact linear formula for `ProbabilityTheory.interpEmpiricalCdf` on any closed order-statistic
interval `[x_{(i)}, x_{(i + 1)}]` of an injective sample `x : Fin n → ℝ`. (Injectivity rules out a
tie jump at the right endpoint `x_{(i + 1)}`; see `interpEmpiricalCdf_Ico` for arbitrary samples on
the half-open interval `[x_{(i)}, x_{(i + 1)})`.) -/
theorem interpEmpiricalCdf_between {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) {t : ℝ}
    (hlo : TauCeti.orderStatistic i x ≤ t)
    (hhi : t ≤ TauCeti.orderStatistic ⟨(i : ℕ) + 1, hi⟩ x) :
    interpEmpiricalCdf x t =
      (((i : ℕ) + 1 : ℝ) +
        (t - TauCeti.orderStatistic i x) /
          (TauCeti.orderStatistic ⟨(i : ℕ) + 1, hi⟩ x - TauCeti.orderStatistic i x)) / (n : ℝ) := by
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · exact interpEmpiricalCdf_Ico x i hi hlo hlt
  · have hne : TauCeti.orderStatistic ⟨(i : ℕ) + 1, hi⟩ x - TauCeti.orderStatistic i x ≠ 0 :=
      sub_ne_zero.mpr (strictMono_orderStatistic_of_injective hx (Nat.lt_succ_self (i : ℕ))).ne'
    rw [interpEmpiricalCdf_of_orderStatistic_eq hx ⟨(i : ℕ) + 1, hi⟩, div_self hne]
    push_cast; ring

end InterpEmpiricalCdfDef

/-! ### Basic Properties, Uniform Proximity, Measurability, and Small-Sample Evaluations -/

section BasicProperties

/-- `ProbabilityTheory.interpEmpiricalCdf` is nonnegative for every sample `x : Fin n → ℝ` and
every threshold `t : ℝ`. -/
theorem interpEmpiricalCdf_nonneg {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    0 ≤ interpEmpiricalCdf x t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    by_cases hlt : t < TauCeti.orderStatistic 0 x
    · rw [interpEmpiricalCdf_of_lt_min x hlt]
    · by_cases hge : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x ≤ t
      · rw [interpEmpiricalCdf_of_max_le x hge]; exact zero_le_one
      · obtain ⟨k, hk, hlo, hhi⟩ := exists_orderStatistic_Ico x (not_lt.mp hlt) (lt_of_not_ge hge)
        rw [interpEmpiricalCdf_Ico x k hk hlo hhi]
        have := (interp_frac_bounds hlo hhi).1
        positivity

/-- `ProbabilityTheory.interpEmpiricalCdf` is bounded above by `1` for every sample `x : Fin n → ℝ`
and every threshold `t : ℝ`. -/
theorem interpEmpiricalCdf_le_one {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    interpEmpiricalCdf x t ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    by_cases hlt : t < TauCeti.orderStatistic 0 x
    · rw [interpEmpiricalCdf_of_lt_min x hlt]; exact zero_le_one
    · by_cases hge : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x ≤ t
      · rw [interpEmpiricalCdf_of_max_le x hge]
      · obtain ⟨k, hk, hlo, hhi⟩ := exists_orderStatistic_Ico x (not_lt.mp hlt) (lt_of_not_ge hge)
        rw [interpEmpiricalCdf_Ico x k hk hlo hhi]
        have hfrac := (interp_frac_bounds hlo hhi).2
        have hkn : ((k : ℕ) + 1 : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast (show (k : ℕ) + 2 ≤ n by omega)
        exact (div_le_one (Nat.cast_pos.mpr (NeZero.pos n))).mpr (by linarith)

/-- For every sample `x : Fin n → ℝ` (with or without ties),
`ProbabilityTheory.interpEmpiricalCdf x` is monotone nondecreasing on `ℝ`. -/
theorem monotone_interpEmpiricalCdf {n : ℕ} (x : Fin n → ℝ) :
    Monotone (interpEmpiricalCdf x) := by
  intro t₁ t₂ ht
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    by_cases h₁ : t₁ < TauCeti.orderStatistic 0 x
    · rw [interpEmpiricalCdf_of_lt_min x h₁]; exact interpEmpiricalCdf_nonneg x t₂
    · by_cases h₂ : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x ≤ t₂
      · rw [interpEmpiricalCdf_of_max_le x h₂]; exact interpEmpiricalCdf_le_one x t₁
      · obtain ⟨k₁, hk₁, hlo₁, hhi₁⟩ :=
          exists_orderStatistic_Ico x (not_lt.mp h₁) (lt_of_le_of_lt ht (lt_of_not_ge h₂))
        obtain ⟨k₂, hk₂, hlo₂, hhi₂⟩ :=
          exists_orderStatistic_Ico x ((not_lt.mp h₁).trans ht) (lt_of_not_ge h₂)
        rw [interpEmpiricalCdf_Ico x k₁ hk₁ hlo₁ hhi₁, interpEmpiricalCdf_Ico x k₂ hk₂ hlo₂ hhi₂]
        have hk_le : k₁ ≤ k₂ := by
          by_contra hnot
          exact not_lt_of_ge
            (((monotone_orderStatistic x (Nat.succ_le_of_lt (lt_of_not_ge hnot))).trans hlo₁).trans
              ht) hhi₂
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        rcases eq_or_lt_of_le hk_le with rfl | hk_lt
        · exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right ht _)
            (sub_pos.mpr (lt_of_le_of_lt hlo₁ hhi₁)).le) _
        · have h₁' := (interp_frac_bounds hlo₁ hhi₁).2
          have h₂' := (interp_frac_bounds hlo₂ hhi₂).1
          have hnat : ((k₁ : ℕ) + 1 : ℝ) + 1 ≤ ((k₂ : ℕ) + 1 : ℝ) := by
            exact_mod_cast (show (k₁ : ℕ) + 2 ≤ (k₂ : ℕ) + 1 by omega)
          linarith

/-- Permutation invariance of `ProbabilityTheory.interpEmpiricalCdf`. -/
@[simp, grind =]
theorem interpEmpiricalCdf_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    interpEmpiricalCdf (x ∘ σ) t = interpEmpiricalCdf x t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    by_cases hlt : t < TauCeti.orderStatistic 0 x
    · rw [interpEmpiricalCdf_of_lt_min x hlt,
        interpEmpiricalCdf_of_lt_min (x ∘ σ)
          (by simpa only [TauCeti.orderStatistic_comp_perm] using hlt)]
    · by_cases hge : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x ≤ t
      · rw [interpEmpiricalCdf_of_max_le x hge,
          interpEmpiricalCdf_of_max_le (x ∘ σ)
            (by simpa only [TauCeti.orderStatistic_comp_perm] using hge)]
      · obtain ⟨k, hk, hlo, hhi⟩ := exists_orderStatistic_Ico x (not_lt.mp hlt) (lt_of_not_ge hge)
        rw [interpEmpiricalCdf_Ico x k hk hlo hhi,
          interpEmpiricalCdf_Ico (x ∘ σ) k hk
            (by simpa only [TauCeti.orderStatistic_comp_perm] using hlo)
            (by simpa only [TauCeti.orderStatistic_comp_perm] using hhi)]
        simp only [TauCeti.orderStatistic_comp_perm]

/-- On a constant nonempty sample, `ProbabilityTheory.interpEmpiricalCdf` reduces to the step
indicator of `[c, ∞)`. -/
@[simp]
theorem interpEmpiricalCdf_const {n : ℕ} [NeZero n] (c t : ℝ) :
    interpEmpiricalCdf (fun _ : Fin n ↦ c) t = if t < c then 0 else 1 := by
  split_ifs with h
  · exact interpEmpiricalCdf_of_lt_min _ (by simpa [TauCeti.orderStatistic_def] using h)
  · exact interpEmpiricalCdf_of_max_le _ (by simpa [TauCeti.orderStatistic_def] using not_lt.mp h)

private lemma empiricalCdfOfFintype_fin_eq_card_div {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    empiricalCdfOfFintype x t =
      ((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℝ) / (n : ℝ) := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin, div_eq_inv_mul]
  congr 1
  have hsum : (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i)) =
      ∑ _ ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≤ t), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ≤ t <;> simp [hi]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The linearly interpolated empirical CDF dominates the step empirical CDF pointwise for every
nonempty sample `x : Fin n → ℝ`. -/
theorem empiricalCdfOfFintype_le_interpEmpiricalCdf {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    empiricalCdfOfFintype x t ≤ interpEmpiricalCdf x t := by
  rw [empiricalCdfOfFintype_fin_eq_card_div]
  by_cases hlt : t < TauCeti.orderStatistic 0 x
  · have hzero : (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card = 0 := by
      have hnot : ¬ (0 < (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card) := fun hpos ↦
        not_le_of_gt hlt ((TauCeti.orderStatistic_le_iff (0 : Fin n) x t).mpr hpos)
      omega
    rw [interpEmpiricalCdf_of_lt_min x hlt, hzero, Nat.cast_zero, zero_div]
  · by_cases hge : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x ≤ t
    · rw [interpEmpiricalCdf_of_max_le x hge]
      have hle : (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card ≤ n := by
        simpa [Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ x i ≤ t)
      exact (div_le_one (Nat.cast_pos.mpr (NeZero.pos n))).mpr (by exact_mod_cast hle)
    · obtain ⟨k, hk, hlo, hhi⟩ := exists_orderStatistic_Ico x (not_lt.mp hlt) (lt_of_not_ge hge)
      rw [interpEmpiricalCdf_Ico x k hk hlo hhi, card_filter_le_of_orderStatistic_Ico x hlo hhi]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      push_cast; linarith [(interp_frac_bounds hlo hhi).1]

/-- The linearly interpolated empirical CDF exceeds the step empirical CDF by at most `n⁻¹` at
every threshold `t : ℝ`. -/
theorem interpEmpiricalCdf_sub_empiricalCdfOfFintype_le {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (t : ℝ) :
    interpEmpiricalCdf x t - empiricalCdfOfFintype x t ≤ (n : ℝ)⁻¹ := by
  rw [empiricalCdfOfFintype_fin_eq_card_div]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  by_cases hlt : t < TauCeti.orderStatistic 0 x
  · rw [interpEmpiricalCdf_of_lt_min x hlt]
    have : 0 ≤ ((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℝ) / (n : ℝ) := by positivity
    linarith [inv_nonneg.mpr hn_pos.le]
  · by_cases hge : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x ≤ t
    · have hgt : n - 1 < (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card :=
        (TauCeti.orderStatistic_le_iff ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x t).mp hge
      have hle : (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card ≤ n := by
        simpa [Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ x i ≤ t)
      have hcard : (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card = n := by
        have := NeZero.pos n; omega
      rw [interpEmpiricalCdf_of_max_le x hge, hcard, div_self hn_pos.ne', sub_self]
      exact inv_nonneg.mpr hn_pos.le
    · obtain ⟨k, hk, hlo, hhi⟩ := exists_orderStatistic_Ico x (not_lt.mp hlt) (lt_of_not_ge hge)
      rw [interpEmpiricalCdf_Ico x k hk hlo hhi, card_filter_le_of_orderStatistic_Ico x hlo hhi]
      have hfrac := (interp_frac_bounds hlo hhi).2
      have hsub : (((k : ℕ) + 1 : ℝ) + (t - TauCeti.orderStatistic k x) /
            (TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk⟩ x - TauCeti.orderStatistic k x)) / (n : ℝ) -
          (((k : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) =
          ((t - TauCeti.orderStatistic k x) /
            (TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk⟩ x - TauCeti.orderStatistic k x)) / (n : ℝ) :=
        by push_cast; ring
      rw [hsub, ← one_div]
      exact div_le_div_of_nonneg_right hfrac.le hn_pos.le

/-- Uniform `n⁻¹` approximation between `ProbabilityTheory.interpEmpiricalCdf` and
`ProbabilityTheory.empiricalCdfOfFintype` across all samples `x : Fin n → ℝ` and thresholds
`t : ℝ`. -/
theorem abs_interpEmpiricalCdf_sub_empiricalCdfOfFintype_le {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (t : ℝ) :
    |interpEmpiricalCdf x t - empiricalCdfOfFintype x t| ≤ (n : ℝ)⁻¹ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (empiricalCdfOfFintype_le_interpEmpiricalCdf x t))]
  exact interpEmpiricalCdf_sub_empiricalCdfOfFintype_le x t

/-- Positive affine invariance of `ProbabilityTheory.interpEmpiricalCdf`: for `0 < a` and `b : ℝ`,
applying `u ↦ b + a * u` simultaneously to the sample entries and the threshold leaves
`interpEmpiricalCdf` unchanged. -/
theorem interpEmpiricalCdf_affine {n : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    interpEmpiricalCdf (fun i ↦ b + a * x i) (b + a * t) = interpEmpiricalCdf x t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    have hf : StrictMono (fun u : ℝ ↦ b + a * u) := fun _ _ h ↦
      add_lt_add_right (mul_lt_mul_of_pos_left h ha) b
    have hcomp : ∀ i : Fin n,
        TauCeti.orderStatistic i (fun j ↦ b + a * x j) = b + a * TauCeti.orderStatistic i x :=
      fun i ↦ TauCeti.orderStatistic_comp_of_monotone _ hf.monotone i x
    by_cases hlt : t < TauCeti.orderStatistic 0 x
    · rw [interpEmpiricalCdf_of_lt_min x hlt,
        interpEmpiricalCdf_of_lt_min _ (by rw [hcomp]; exact hf hlt)]
    · by_cases hge : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x ≤ t
      · rw [interpEmpiricalCdf_of_max_le x hge,
          interpEmpiricalCdf_of_max_le _ (by rw [hcomp]; exact hf.monotone hge)]
      · obtain ⟨k, hk, hlo, hhi⟩ := exists_orderStatistic_Ico x (not_lt.mp hlt) (lt_of_not_ge hge)
        rw [interpEmpiricalCdf_Ico x k hk hlo hhi,
          interpEmpiricalCdf_Ico _ k hk (by rw [hcomp]; exact hf.monotone hlo)
            (by rw [hcomp]; exact hf hhi), hcomp k, hcomp ⟨(k : ℕ) + 1, hk⟩]
        have hrat : (b + a * t - (b + a * TauCeti.orderStatistic k x)) /
            (b + a * TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk⟩ x -
              (b + a * TauCeti.orderStatistic k x)) =
            (t - TauCeti.orderStatistic k x) /
              (TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk⟩ x - TauCeti.orderStatistic k x) := by
          have : b + a * t - (b + a * TauCeti.orderStatistic k x) =
              a * (t - TauCeti.orderStatistic k x) := by ring
          have : b + a * TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk⟩ x -
              (b + a * TauCeti.orderStatistic k x) =
              a * (TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk⟩ x - TauCeti.orderStatistic k x) := by
            ring
          rw [‹b + a * t - _ = _›, ‹b + a * TauCeti.orderStatistic ⟨(k : ℕ) + 1, hk⟩ x - _ = _›,
            mul_div_mul_left _ _ ha.ne']
        rw [hrat]

/-- Joint Borel measurability of `(x, t) ↦ interpEmpiricalCdf x t` on `(Fin n → ℝ) × ℝ`. -/
@[fun_prop]
theorem measurable_interpEmpiricalCdf {n : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ interpEmpiricalCdf p.1 p.2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [interpEmpiricalCdf_zero] using
      (measurable_const : Measurable fun _ : (Fin 0 → ℝ) × ℝ ↦ (0 : ℝ))
  · have : NeZero n := ⟨hn⟩
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
    let Alast : Set ((Fin n → ℝ) × ℝ) := {p | TauCeti.orderStatistic lastIdx p.1 ≤ p.2}
    let B : Fin (n - 1) → Set ((Fin n → ℝ) × ℝ) := fun k ↦
      {p | TauCeti.orderStatistic ⟨k.val, by omega⟩ p.1 ≤ p.2} ∩
      {p | p.2 < TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ p.1}
    let g : Fin (n - 1) → (Fin n → ℝ) × ℝ → ℝ := fun k p ↦
      (((k : ℕ) + 1 : ℝ) +
        (p.2 - TauCeti.orderStatistic ⟨k.val, by omega⟩ p.1) /
          (TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ p.1 -
            TauCeti.orderStatistic ⟨k.val, by omega⟩ p.1)) / (n : ℝ)
    have hrepr : (fun p : (Fin n → ℝ) × ℝ ↦ interpEmpiricalCdf p.1 p.2) =
        fun p ↦ Alast.indicator (fun _ ↦ (1 : ℝ)) p +
          ∑ k : Fin (n - 1), (B k).indicator (g k) p := by
      funext ⟨x, t⟩
      by_cases hlt : t < TauCeti.orderStatistic 0 x
      · rw [interpEmpiricalCdf_of_lt_min x hlt,
          Set.indicator_of_notMem (not_le_of_gt (lt_of_lt_of_le hlt
            (monotone_orderStatistic x (Fin.zero_le _)))),
          Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (by
            rintro ⟨hk1, -⟩
            exact not_lt_of_ge ((monotone_orderStatistic x (Fin.zero_le _)).trans hk1) hlt) _,
          add_zero]
      · by_cases hge : TauCeti.orderStatistic lastIdx x ≤ t
        · rw [interpEmpiricalCdf_of_max_le x hge, Set.indicator_of_mem hge,
            Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (by
              rintro ⟨-, hk2⟩
              exact not_lt_of_ge ((monotone_orderStatistic x (show (⟨k.val + 1, by omega⟩ : Fin n) ≤
                lastIdx from Nat.le_sub_one_of_lt (by omega))).trans hge) hk2) _,
            add_zero]
        · obtain ⟨k, hk, hlo, hhi⟩ := exists_orderStatistic_Ico x (not_lt.mp hlt) (lt_of_not_ge hge)
          let k0 : Fin (n - 1) := ⟨k.val, by omega⟩
          rw [Set.indicator_of_notMem (show (x, t) ∉ Alast from hge), zero_add,
            Finset.sum_eq_single k0 (fun j _ hjk ↦ Set.indicator_of_notMem (by
              rintro ⟨hj1, hj2⟩
              have hval : j.val = k.val :=
                congrArg Fin.val (eq_of_orderStatistic_Ico x hj1 hj2 hlo hhi)
              exact hjk (Fin.ext hval)) _) (by simp),
            Set.indicator_of_mem (show (x, t) ∈ B k0 from ⟨hlo, hhi⟩),
            interpEmpiricalCdf_Ico x k hk hlo hhi]
    rw [hrepr]
    refine (measurable_const.indicator
      (measurableSet_le ((TauCeti.measurable_orderStatistic lastIdx).comp measurable_fst)
        measurable_snd)).add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
    have hs₀ : Measurable (fun p : (Fin n → ℝ) × ℝ ↦
        TauCeti.orderStatistic ⟨k.val, by omega⟩ p.1) :=
      (TauCeti.measurable_orderStatistic _).comp measurable_fst
    have hs₁ : Measurable (fun p : (Fin n → ℝ) × ℝ ↦
        TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ p.1) :=
      (TauCeti.measurable_orderStatistic _).comp measurable_fst
    exact ((measurable_const.add ((measurable_snd.sub hs₀).div (hs₁.sub hs₀))).div
      measurable_const).indicator
      ((measurableSet_le hs₀ measurable_snd).inter (measurableSet_lt measurable_snd hs₁))

/-- Exact midpoint evaluation for `n = 2`: `interpEmpiricalCdf x ((x 0 + x 1) / 2)` equals `1` when
`x 0 = x 1` and `3 / 4` whenever `x 0 ≠ x 1`. -/
theorem interpEmpiricalCdf_fin_two_midpoint (x : Fin 2 → ℝ) :
    interpEmpiricalCdf x ((x 0 + x 1) / 2) = if x 0 = x 1 then 1 else 3 / 4 := by
  have hs0 : TauCeti.orderStatistic 0 x = min (x 0) (x 1) := by
    rw [TauCeti.orderStatistic_zero]
    exact eq_of_forall_le_iff fun t ↦ by simp [Fin.forall_fin_two]
  have hs1 : TauCeti.orderStatistic 1 x = max (x 0) (x 1) := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, TauCeti.orderStatistic_last]
    exact eq_of_forall_ge_iff fun t ↦ by simp [Fin.forall_fin_two]
  have hsum : TauCeti.orderStatistic 0 x + TauCeti.orderStatistic 1 x = x 0 + x 1 := by
    rw [hs0, hs1]; exact min_add_max (x 0) (x 1)
  split_ifs with heq
  · refine interpEmpiricalCdf_of_max_le x ?_
    change TauCeti.orderStatistic 1 x ≤ (x 0 + x 1) / 2
    rw [hs1, heq, max_self]; linarith
  · have hlt : TauCeti.orderStatistic 0 x < TauCeti.orderStatistic 1 x := by
      rw [hs0, hs1]
      rcases lt_or_gt_of_ne heq with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    rw [interpEmpiricalCdf_Ico x 0 (by omega) (by linarith)
      (by change _ < TauCeti.orderStatistic 1 x; linarith)]
    change (((0 : ℕ) + 1 : ℝ) + ((x 0 + x 1) / 2 - TauCeti.orderStatistic 0 x) /
      (TauCeti.orderStatistic 1 x - TauCeti.orderStatistic 0 x)) / (2 : ℝ) = 3 / 4
    have hrat : ((x 0 + x 1) / 2 - TauCeti.orderStatistic 0 x) /
        (TauCeti.orderStatistic 1 x - TauCeti.orderStatistic 0 x) = 1 / 2 := by
      rw [div_eq_iff (sub_ne_zero.mpr hlt.ne')]; linarith
    rw [hrat]; norm_num

/-- Universal lower bound at the two-point midpoint:
`3 / 4 ≤ interpEmpiricalCdf x ((x 0 + x 1) / 2)` for every sample `x : Fin 2 → ℝ`. -/
theorem three_fourths_le_interpEmpiricalCdf_fin_two_midpoint (x : Fin 2 → ℝ) :
    (3 / 4 : ℝ) ≤ interpEmpiricalCdf x ((x 0 + x 1) / 2) := by
  rw [interpEmpiricalCdf_fin_two_midpoint]; split_ifs <;> norm_num

/-- Order-statistic level characterization for injective samples: for every `i : Fin n` and
`t : ℝ`, `(i + 1) / n ≤ interpEmpiricalCdf x t` holds if and only if `x_{(i)} ≤ t`. -/
theorem le_interpEmpiricalCdf_iff_orderStatistic_le {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) (t : ℝ) :
    ((i : ℕ) + 1 : ℝ) / (n : ℝ) ≤ interpEmpiricalCdf x t ↔ TauCeti.orderStatistic i x ≤ t := by
  constructor
  · intro h
    by_contra hnot
    have hlt : t < TauCeti.orderStatistic i x := lt_of_not_ge hnot
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    refine not_lt_of_ge h ?_
    by_cases h0 : t < TauCeti.orderStatistic 0 x
    · rw [interpEmpiricalCdf_of_lt_min x h0]; positivity
    · have hmax : t < TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x :=
        lt_of_lt_of_le hlt (monotone_orderStatistic x (Nat.le_sub_one_of_lt i.isLt))
      obtain ⟨k, hk, hlo, hhi⟩ := exists_orderStatistic_Ico x (not_lt.mp h0) hmax
      rw [interpEmpiricalCdf_Ico x k hk hlo hhi]
      have hk_lt_i : (k : ℕ) < (i : ℕ) := by
        by_contra hge
        exact not_lt_of_ge ((monotone_orderStatistic x (not_lt.mp hge)).trans hlo) hlt
      have hfrac := (interp_frac_bounds hlo hhi).2
      have hki : ((k : ℕ) + 1 : ℝ) + 1 ≤ ((i : ℕ) + 1 : ℝ) := by
        exact_mod_cast (show (k : ℕ) + 2 ≤ (i : ℕ) + 1 by omega)
      exact div_lt_div_of_pos_right (by linarith) hn_pos
  · intro h
    rw [← interpEmpiricalCdf_of_orderStatistic_eq hx i]
    exact monotone_interpEmpiricalCdf x h

/-- Strict order-statistic level characterization for injective samples: for every non-maximal rank
`i : Fin n` (`i + 1 < n`) and `t : ℝ`, `(i + 1) / n < interpEmpiricalCdf x t` holds if and only if
`x_{(i)} < t`. -/
theorem lt_interpEmpiricalCdf_iff_orderStatistic_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) (hi : (i : ℕ) + 1 < n) (t : ℝ) :
    ((i : ℕ) + 1 : ℝ) / (n : ℝ) < interpEmpiricalCdf x t ↔ TauCeti.orderStatistic i x < t := by
  constructor
  · intro h
    by_contra hnot
    exact not_lt_of_ge ((interpEmpiricalCdf_of_orderStatistic_eq hx i) ▸
      monotone_interpEmpiricalCdf x (not_lt.mp hnot)) h
  · intro h
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    by_cases hge : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x ≤ t
    · rw [interpEmpiricalCdf_of_max_le x hge]
      exact (div_lt_one hn_pos).mpr (by exact_mod_cast hi)
    · obtain ⟨k, hk, hlo, hhi⟩ := exists_orderStatistic_Ico x
        ((monotone_orderStatistic x (Fin.zero_le i)).trans h.le) (lt_of_not_ge hge)
      rw [interpEmpiricalCdf_Ico x k hk hlo hhi]
      have hi_le_k : i ≤ k := by
        by_contra hnot
        exact not_lt_of_ge ((monotone_orderStatistic x
          (Nat.succ_le_of_lt (lt_of_not_ge hnot))).trans h.le) hhi
      refine div_lt_div_of_pos_right ?_ hn_pos
      rcases eq_or_lt_of_le hi_le_k with rfl | hik
      · have : 0 < (t - TauCeti.orderStatistic i x) /
            (TauCeti.orderStatistic ⟨(i : ℕ) + 1, hk⟩ x - TauCeti.orderStatistic i x) :=
          div_pos (sub_pos.mpr h) (sub_pos.mpr (lt_of_le_of_lt hlo hhi))
        linarith
      · have hfrac := (interp_frac_bounds hlo hhi).1
        have hnat : ((i : ℕ) + 1 : ℝ) < ((k : ℕ) + 1 : ℝ) := by
          exact_mod_cast (show (i : ℕ) + 1 < (k : ℕ) + 1 from Nat.succ_lt_succ hik)
        linarith

/-- Exact `n = 3` comparison with the sample median: for an injective sample `x : Fin 3 → ℝ`,
`2 / 3 ≤ interpEmpiricalCdf x t` holds if and only if the median `x_{(1)}` satisfies `x_{(1)} ≤ t`.
-/
theorem two_thirds_le_interpEmpiricalCdf_fin_three_iff {x : Fin 3 → ℝ} (hx : Function.Injective x)
    (t : ℝ) :
    (2 / 3 : ℝ) ≤ interpEmpiricalCdf x t ↔ TauCeti.orderStatistic ⟨1, by omega⟩ x ≤ t := by
  have h := le_interpEmpiricalCdf_iff_orderStatistic_le hx ⟨1, by omega⟩ t
  have hcast : (((⟨1, by omega⟩ : Fin 3) : ℕ) + 1 : ℝ) / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
  rwa [hcast] at h

/-- Strict `n = 3` comparison with the sample median: for an injective sample `x : Fin 3 → ℝ`,
`2 / 3 < interpEmpiricalCdf x t` holds if and only if the median `x_{(1)}` satisfies `x_{(1)} < t`.
-/
theorem two_thirds_lt_interpEmpiricalCdf_fin_three_iff {x : Fin 3 → ℝ} (hx : Function.Injective x)
    (t : ℝ) :
    (2 / 3 : ℝ) < interpEmpiricalCdf x t ↔ TauCeti.orderStatistic ⟨1, by omega⟩ x < t := by
  have h := lt_interpEmpiricalCdf_iff_orderStatistic_lt hx ⟨1, by omega⟩ (by decide) t
  have hcast : (((⟨1, by omega⟩ : Fin 3) : ℕ) + 1 : ℝ) / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
  rwa [hcast] at h

end BasicProperties

/-! ### Piecewise-Linear Convex Interpolation and Jensen Monotonicity -/

section ConvexJensen

private noncomputable def secantLine {n : ℕ} (x : Fin n → ℝ) (φ : ℝ → ℝ)
    (k : Fin (n - 1)) (t : ℝ) : ℝ :=
  let sx₀ := TauCeti.orderStatistic ⟨k.val, by omega⟩ x
  let sx₁ := TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ x
  let sy₀ := TauCeti.orderStatistic ⟨k.val, by omega⟩ (φ ∘ x)
  let sy₁ := TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ (φ ∘ x)
  sy₀ + ((sy₁ - sy₀) / (sx₁ - sx₀)) * (t - sx₀)

private lemma secantLine_left {n : ℕ} (x : Fin n → ℝ) (φ : ℝ → ℝ) (k : Fin (n - 1)) :
    secantLine x φ k (TauCeti.orderStatistic ⟨k.val, by omega⟩ x) =
      TauCeti.orderStatistic ⟨k.val, by omega⟩ (φ ∘ x) := by
  simp [secantLine]

private lemma secantLine_right {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (φ : ℝ → ℝ) (k : Fin (n - 1)) :
    secantLine x φ k (TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ x) =
      TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ (φ ∘ x) := by
  have hne : TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ x -
      TauCeti.orderStatistic ⟨k.val, by omega⟩ x ≠ 0 :=
    sub_ne_zero.mpr (strictMono_orderStatistic_of_injective hx (Nat.lt_succ_self k.val)).ne'
  simp only [secantLine]
  rw [div_mul_cancel₀ _ hne]; ring

private lemma convexOn_secantLine {n : ℕ} (x : Fin n → ℝ) (φ : ℝ → ℝ) (k : Fin (n - 1)) :
    ConvexOn ℝ Set.univ (secantLine x φ k) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [secantLine, smul_eq_mul]
  set y₀ := TauCeti.orderStatistic ⟨k.val, by omega⟩ (φ ∘ x)
  set x₀ := TauCeti.orderStatistic ⟨k.val, by omega⟩ x
  set m := (TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ (φ ∘ x) - y₀) /
    (TauCeti.orderStatistic ⟨k.val + 1, by omega⟩ x - x₀)
  calc
    y₀ + m * (a * u + b * v - x₀)
      = (a + b) * y₀ + m * (a * u + b * v - (a + b) * x₀) := by rw [hab, one_mul, one_mul]
    _ = a * (y₀ + m * (u - x₀)) + b * (y₀ + m * (v - x₀)) := by ring

private lemma secantLine_le_orderStatistic {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {I : Set ℝ} (hxI : ∀ i, x i ∈ I) {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ I φ)
    (hφ_mono : StrictMonoOn φ I) (k : Fin (n - 1)) (i : Fin n) :
    secantLine x φ k (TauCeti.orderStatistic i x) ≤ TauCeti.orderStatistic i (φ ∘ x) := by
  have hsx := strictMono_orderStatistic_of_injective hx
  have hsy : ∀ j : Fin n, TauCeti.orderStatistic j (φ ∘ x) = φ (TauCeti.orderStatistic j x) :=
    fun j ↦ TauCeti.orderStatistic_comp_of_monotoneOn φ hφ_mono.monotoneOn hxI j
  have hmem : ∀ j : Fin n, TauCeti.orderStatistic j x ∈ I := fun j ↦ by
    rw [TauCeti.orderStatistic_def]; exact hxI _
  let k₀ : Fin n := ⟨k.val, by omega⟩
  let k₁ : Fin n := ⟨k.val + 1, by omega⟩
  have hk01 : k₀ < k₁ := Nat.lt_succ_self k.val
  by_cases hi₀ : i = k₀
  · rw [hi₀, secantLine_left]
  · by_cases hi₁ : i = k₁
    · rw [hi₁, secantLine_right hx]
    · rcases lt_or_gt_of_ne hi₀ with hlt₀ | hgt₀
      · have hmul := (div_le_iff₀ (sub_pos.mpr (hsx hlt₀))).mp
          (hφ_conv.slope_mono_adjacent (hmem i) (hmem k₁) (hsx hlt₀) (hsx hk01))
        simp only [secantLine, hsy]
        change φ (TauCeti.orderStatistic k₀ x) +
          (φ (TauCeti.orderStatistic k₁ x) - φ (TauCeti.orderStatistic k₀ x)) /
            (TauCeti.orderStatistic k₁ x - TauCeti.orderStatistic k₀ x) *
            (TauCeti.orderStatistic i x - TauCeti.orderStatistic k₀ x) ≤
          φ (TauCeti.orderStatistic i x)
        have hrew : TauCeti.orderStatistic i x - TauCeti.orderStatistic k₀ x =
            -(TauCeti.orderStatistic k₀ x - TauCeti.orderStatistic i x) := by ring
        rw [hrew, mul_neg]; linarith
      · have hgt₁ : k₁ < i := by
          have hne : (i : ℕ) ≠ k.val + 1 := fun h ↦ hi₁ (Fin.ext h)
          have hlt : k.val < (i : ℕ) := hgt₀
          change k.val + 1 < (i : ℕ); omega
        have hmul := (le_div_iff₀ (sub_pos.mpr (hsx hgt₁))).mp
          (hφ_conv.slope_mono_adjacent (hmem k₀) (hmem i) (hsx hk01) (hsx hgt₁))
        simp only [secantLine, hsy]
        change φ (TauCeti.orderStatistic k₀ x) +
          (φ (TauCeti.orderStatistic k₁ x) - φ (TauCeti.orderStatistic k₀ x)) /
            (TauCeti.orderStatistic k₁ x - TauCeti.orderStatistic k₀ x) *
            (TauCeti.orderStatistic i x - TauCeti.orderStatistic k₀ x) ≤
          φ (TauCeti.orderStatistic i x)
        have hsplit : TauCeti.orderStatistic i x - TauCeti.orderStatistic k₀ x =
            (TauCeti.orderStatistic k₁ x - TauCeti.orderStatistic k₀ x) +
            (TauCeti.orderStatistic i x - TauCeti.orderStatistic k₁ x) := by ring
        rw [hsplit, mul_add, div_mul_cancel₀ _ (sub_ne_zero.mpr (hsx hk01).ne')]; linarith

private lemma secantLine_le_of_mem_Icc {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {I : Set ℝ} (hxI : ∀ i, x i ∈ I) {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ I φ)
    (hφ_mono : StrictMonoOn φ I) (k j : Fin (n - 1)) {t : ℝ}
    (hlo : TauCeti.orderStatistic ⟨j.val, by omega⟩ x ≤ t)
    (hhi : t ≤ TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ x) :
    secantLine x φ k t ≤ secantLine x φ j t := by
  let x₀ := TauCeti.orderStatistic ⟨j.val, by omega⟩ x
  let x₁ := TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ x
  have hdx : 0 < x₁ - x₀ :=
    sub_pos.mpr (strictMono_orderStatistic_of_injective hx (Nat.lt_succ_self j.val))
  let θ : ℝ := (t - x₀) / (x₁ - x₀)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hdx.le
  have hθ1 : θ ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hhi _)
  have ht : t = (1 - θ) * x₀ + θ * x₁ := by
    have : θ * (x₁ - x₀) = t - x₀ := div_mul_cancel₀ _ hdx.ne'
    linarith
  have haff : ∀ r : Fin (n - 1),
      secantLine x φ r t = (1 - θ) * secantLine x φ r x₀ + θ * secantLine x φ r x₁ := fun r ↦ by
    rw [ht]; simp only [secantLine]; ring
  rw [haff k, haff j, secantLine_left x φ j, secantLine_right hx φ j]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (secantLine_le_orderStatistic hx hxI hφ_conv hφ_mono k _)
      (sub_nonneg.mpr hθ1))
    (mul_le_mul_of_nonneg_left (secantLine_le_orderStatistic hx hxI hφ_conv hφ_mono k _) hθ0)

private lemma interpEmpiricalCdf_secantLine {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {φ : ℝ → ℝ} (hφx_inj : Function.Injective (φ ∘ x)) (j : Fin (n - 1)) {t : ℝ}
    (hlo : TauCeti.orderStatistic ⟨j.val, by omega⟩ x ≤ t)
    (hhi : t ≤ TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ x) :
    interpEmpiricalCdf (φ ∘ x) (secantLine x φ j t) = interpEmpiricalCdf x t := by
  let j₀ : Fin n := ⟨j.val, by omega⟩
  have hj₁ : (j₀ : ℕ) + 1 < n := by dsimp [j₀]; omega
  set x₀ := TauCeti.orderStatistic j₀ x
  set x₁ := TauCeti.orderStatistic ⟨(j₀ : ℕ) + 1, hj₁⟩ x
  set y₀ := TauCeti.orderStatistic j₀ (φ ∘ x)
  set y₁ := TauCeti.orderStatistic ⟨(j₀ : ℕ) + 1, hj₁⟩ (φ ∘ x)
  have hdx : 0 < x₁ - x₀ :=
    sub_pos.mpr (strictMono_orderStatistic_of_injective hx (Nat.lt_succ_self j.val))
  have hdy : 0 < y₁ - y₀ :=
    sub_pos.mpr (strictMono_orderStatistic_of_injective hφx_inj (Nat.lt_succ_self j.val))
  have hfrac_hi : (t - x₀) / (x₁ - x₀) ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hhi _)
  have hsec : secantLine x φ j t = y₀ + (y₁ - y₀) / (x₁ - x₀) * (t - x₀) := rfl
  have hy_lo : y₀ ≤ secantLine x φ j t := by
    rw [hsec]; linarith [mul_nonneg (div_nonneg hdy.le hdx.le) (sub_nonneg.mpr hlo)]
  have hy_hi : secantLine x φ j t ≤ y₁ := by
    rw [hsec]
    have hmul : (y₁ - y₀) / (x₁ - x₀) * (t - x₀) = (y₁ - y₀) * ((t - x₀) / (x₁ - x₀)) := by ring
    rw [hmul]; nlinarith
  rw [interpEmpiricalCdf_between hφx_inj j₀ hj₁ hy_lo hy_hi,
    interpEmpiricalCdf_between hx j₀ hj₁ hlo hhi, hsec]
  have hrat : (y₀ + (y₁ - y₀) / (x₁ - x₀) * (t - x₀) - y₀) / (y₁ - y₀) = (t - x₀) / (x₁ - x₀) := by
    have hdy_ne := hdy.ne'; have hdx_ne := hdx.ne'
    field_simp; ring
  exact congrArg (fun u ↦ (((j₀ : ℕ) + 1 : ℝ) + u) / (n : ℝ)) hrat

/-- Convex Jensen monotonicity of the linearly interpolated empirical CDF: if `x : Fin n → ℝ`
(`n ≥ 1`) is injective with entries in `I`, `φ : ℝ → ℝ` is convex and strictly increasing on `I`,
and `w : Fin n → ℝ` are nonnegative weights summing to `1`, then the interpolated empirical CDF of
`x` at the weighted order-statistic average `∑ i, w i * x_{(i)}` is at most the interpolated
empirical CDF of `φ ∘ x` at `∑ i, w i * (φ ∘ x)_{(i)}`. -/
theorem interpEmpiricalCdf_sum_le_comp_of_convexOn {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : Function.Injective x) {I : Set ℝ} (hxI : ∀ i, x i ∈ I) {φ : ℝ → ℝ}
    (hφ_conv : ConvexOn ℝ I φ) (hφ_mono : StrictMonoOn φ I) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    interpEmpiricalCdf x (∑ i, w i * TauCeti.orderStatistic i x) ≤
      interpEmpiricalCdf (φ ∘ x) (∑ i, w i * TauCeti.orderStatistic i (φ ∘ x)) := by
  have hφx_inj : Function.Injective (φ ∘ x) :=
    fun i j h ↦ hx (hφ_mono.injOn (hxI i) (hxI j) h)
  by_cases hn1 : n = 1
  · subst hn1
    have hw0 : w 0 = 1 := by simpa using hw_sum
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hw0, one_mul]
    rw [interpEmpiricalCdf_of_orderStatistic_eq hx 0,
      interpEmpiricalCdf_of_orderStatistic_eq hφx_inj 0]
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    -- Step 1: Upper secant envelope `ψ` is convex and matches `φ ∘ x` at all order statistics.
    have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let ψ : ℝ → ℝ := fun t ↦ Finset.univ.sup' hne fun k : Fin (n - 1) ↦ secantLine x φ k t
    have hψ_conv : ConvexOn ℝ Set.univ ψ := by
      have hfun : ψ = Finset.univ.sup' hne (fun k : Fin (n - 1) ↦ secantLine x φ k) :=
        funext fun t ↦ (Finset.sup'_apply hne (fun k : Fin (n - 1) ↦ secantLine x φ k) t).symm
      rw [hfun]
      exact Finset.sup'_induction hne _ (p := ConvexOn ℝ Set.univ)
        (fun _ hf _ hg ↦ hf.sup hg) (fun k _ ↦ convexOn_secantLine x φ k)
    have hψ_eq : ∀ (j : Fin (n - 1)) (t : ℝ),
        TauCeti.orderStatistic ⟨j.val, by omega⟩ x ≤ t →
        t ≤ TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ x →
        ψ t = secantLine x φ j t := fun j t hlo hhi ↦
      le_antisymm
        (Finset.sup'_le hne _ fun k _ ↦ secantLine_le_of_mem_Icc hx hxI hφ_conv hφ_mono k j hlo hhi)
        (Finset.le_sup' (fun k : Fin (n - 1) ↦ secantLine x φ k t) (Finset.mem_univ j))
    have hψ_node : ∀ i : Fin n, ψ (TauCeti.orderStatistic i x) = TauCeti.orderStatistic i (φ ∘ x) :=
      fun i ↦ by
        by_cases hi : (i : ℕ) < n - 1
        · let j : Fin (n - 1) := ⟨i.val, hi⟩
          have hj_eq : (⟨j.val, by omega⟩ : Fin n) = i := Fin.ext rfl
          rw [← hj_eq, hψ_eq j _ le_rfl (monotone_orderStatistic x (Nat.le_succ j.val)),
            secantLine_left]
        · let j : Fin (n - 1) := ⟨n - 2, by omega⟩
          have hj_eq : (⟨j.val + 1, by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp [j]; have := i.isLt; omega)
          rw [← hj_eq, hψ_eq j _ (monotone_orderStatistic x (Nat.le_succ j.val)) le_rfl,
            secantLine_right hx]
    -- Step 2: Locate the weighted order-statistic average `tx` in `[x_{(j)}, x_{(j+1)}]`.
    let tx : ℝ := ∑ i : Fin n, w i * TauCeti.orderStatistic i x
    have htx_min : TauCeti.orderStatistic 0 x ≤ tx := by
      calc
        TauCeti.orderStatistic 0 x = ∑ i : Fin n, w i * TauCeti.orderStatistic 0 x := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
        _ ≤ tx := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (monotone_orderStatistic x (Fin.zero_le i)) (hw i)
    have htx_max : tx ≤ TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x := by
      calc
        tx ≤ ∑ i : Fin n, w i *
            TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (monotone_orderStatistic x (Nat.le_sub_one_of_lt i.isLt)) (hw i)
        _ = TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ x := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
    obtain ⟨j, hlo, hhi⟩ : ∃ j : Fin (n - 1),
        TauCeti.orderStatistic ⟨j.val, by omega⟩ x ≤ tx ∧
        tx ≤ TauCeti.orderStatistic ⟨j.val + 1, by omega⟩ x := by
      rcases eq_or_lt_of_le htx_max with hEq | hlt_max
      · refine ⟨⟨n - 2, by omega⟩, ?_, ?_⟩
        · rw [hEq]
          exact monotone_orderStatistic x (show (⟨n - 2, by omega⟩ : Fin n) ≤
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ by simp; omega)
        · rw [hEq]; exact le_of_eq (by congr 1; ext; dsimp; omega)
      · obtain ⟨k, hk, hklo, hkhi⟩ := exists_orderStatistic_Ico x htx_min hlt_max
        exact ⟨⟨k.val, by omega⟩, hklo, hkhi.le⟩
    -- Step 3: Apply finite Jensen's inequality to `ψ` at the order-statistic nodes.
    have hjensen : ψ tx ≤ ∑ i : Fin n, w i * TauCeti.orderStatistic i (φ ∘ x) := by
      simpa only [smul_eq_mul, hψ_node] using hψ_conv.map_sum_le (t := Finset.univ) (w := w)
        (p := fun i : Fin n ↦ TauCeti.orderStatistic i x)
        (fun i _ ↦ hw i) hw_sum (fun _ _ ↦ Set.mem_univ _)
    -- Step 4: Pull back `interpEmpiricalCdf (φ ∘ x)` along `secantLine x φ j` and use monotonicity.
    calc
      interpEmpiricalCdf x tx = interpEmpiricalCdf (φ ∘ x) (secantLine x φ j tx) :=
        (interpEmpiricalCdf_secantLine hx hφx_inj j hlo hhi).symm
      _ = interpEmpiricalCdf (φ ∘ x) (ψ tx) := by rw [hψ_eq j tx hlo hhi]
      _ ≤ interpEmpiricalCdf (φ ∘ x) (∑ i, w i * TauCeti.orderStatistic i (φ ∘ x)) :=
        monotone_interpEmpiricalCdf (φ ∘ x) hjensen

private lemma witness_fin_three_base :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    StrictMono x ∧
      (∀ i : Fin 3, TauCeti.orderStatistic i x = x i) ∧
      (∑ i : Fin 3, (1 / 3 : ℝ) * TauCeti.orderStatistic i x) = 1 ∧
      interpEmpiricalCdf x 1 = 2 / 3 := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  have hx : StrictMono x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hsx : ∀ i : Fin 3, TauCeti.orderStatistic i x = x i :=
    orderStatistic_eq_of_monotone hx.monotone
  have htx : (∑ i : Fin 3, (1 / 3 : ℝ) * TauCeti.orderStatistic i x) = 1 := by
    simp only [hsx, Fin.sum_univ_three, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hcdf : interpEmpiricalCdf x 1 = 2 / 3 := by
    have h1 : (1 : ℝ) = TauCeti.orderStatistic ⟨1, by omega⟩ x := by rw [hsx]; simp [x]
    rw [h1, interpEmpiricalCdf_of_orderStatistic_eq hx.injective ⟨1, by omega⟩]; norm_num
  exact ⟨hx, hsx, htx, hcdf⟩

/-- Nontrivial positive witness on `Fin 3`: with `x = ![0, 1, 2]`, equal weights `w_i = 1 / 3`, and
the strictly increasing convex map `φ(u) = u ^ 2` on `[0, ∞)`, all hypotheses of
`interpEmpiricalCdf_sum_le_comp_of_convexOn` hold and the inequality is strict (`2 / 3 < 20 / 27`).
-/
theorem exists_interpEmpiricalCdf_sum_lt_comp_of_convexOn :
    ∃ (x : Fin 3 → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (w : Fin 3 → ℝ),
      Function.Injective x ∧ (∀ i, x i ∈ I) ∧ ConvexOn ℝ I φ ∧ StrictMonoOn φ I ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      interpEmpiricalCdf x (∑ i, w i * TauCeti.orderStatistic i x) <
        interpEmpiricalCdf (φ ∘ x) (∑ i, w i * TauCeti.orderStatistic i (φ ∘ x)) := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let I : Set ℝ := Set.Ici (0 : ℝ)
  let φ : ℝ → ℝ := fun u ↦ u ^ 2
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
  obtain ⟨hx_strict, _, htx, hlhs⟩ := witness_fin_three_base
  have hxI : ∀ i : Fin 3, x i ∈ I := fun i ↦ by fin_cases i <;> simp [x, I]
  have hφ_conv : ConvexOn ℝ I φ := ⟨convex_Ici 0, fun u _ v _ a b ha hb hab ↦ by
    simp only [φ, smul_eq_mul]
    have hsq : 0 ≤ a * b * (u - v) ^ 2 := by positivity
    nlinarith [hab]⟩
  have hφ_mono : StrictMonoOn φ I := fun u hu v hv huv ↦ by
    simp only [φ]; nlinarith [Set.mem_Ici.mp hu, Set.mem_Ici.mp hv]
  have hsy : ∀ i : Fin 3, TauCeti.orderStatistic i (φ ∘ x) = (φ ∘ x) i :=
    orderStatistic_eq_of_monotone fun i j hij ↦
      hφ_mono.monotoneOn (hxI i) (hxI j) (hx_strict.monotone hij)
  have hty : (∑ i : Fin 3, w i * TauCeti.orderStatistic i (φ ∘ x)) = 5 / 3 := by
    simp only [hsy, Function.comp_apply, φ, w, Fin.sum_univ_three, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  have hrhs : interpEmpiricalCdf (φ ∘ x) (5 / 3) = 20 / 27 := by
    rw [interpEmpiricalCdf_Ico (φ ∘ x) ⟨1, by omega⟩ (by decide)
      (by rw [hsy]; simp [x, φ]; norm_num) (by rw [hsy]; simp [x, φ]; norm_num), hsy, hsy]
    simp [x, φ]; norm_num
  refine ⟨x, I, φ, w, hx_strict.injective, hxI, hφ_conv, hφ_mono, fun _ ↦ by norm_num,
    by simp [w], ?_⟩
  rw [htx, hty, hlhs, hrhs]; norm_num

/-- Sharpness witness showing that convexity of `φ` cannot be dropped from
`interpEmpiricalCdf_sum_le_comp_of_convexOn`: with `x = ![0, 1, 2]`, equal weights `w_i = 1 / 3`,
and the strictly increasing concave map `φ(u) = 4 * u - u ^ 2` on `[0, 2]`, the inequality reverses
strictly (`16 / 27 < 2 / 3`). -/
theorem exists_interpEmpiricalCdf_comp_lt_of_not_convexOn :
    ∃ (x : Fin 3 → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (w : Fin 3 → ℝ),
      Function.Injective x ∧ (∀ i, x i ∈ I) ∧ ¬ ConvexOn ℝ I φ ∧ StrictMonoOn φ I ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      interpEmpiricalCdf (φ ∘ x) (∑ i, w i * TauCeti.orderStatistic i (φ ∘ x)) <
        interpEmpiricalCdf x (∑ i, w i * TauCeti.orderStatistic i x) := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let I : Set ℝ := Set.Icc (0 : ℝ) 2
  let φ : ℝ → ℝ := fun u ↦ 4 * u - u ^ 2
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
  obtain ⟨hx_strict, _, htx, hrhs⟩ := witness_fin_three_base
  have hxI : ∀ i : Fin 3, x i ∈ I := fun i ↦ by fin_cases i <;> simp [x, I]
  have hφ_not_conv : ¬ ConvexOn ℝ I φ := fun hc ↦ by
    have hmid := hc.2 (show (0 : ℝ) ∈ I by simp [I]) (show (2 : ℝ) ∈ I by simp [I])
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [φ, smul_eq_mul] at hmid; norm_num at hmid
  have hφ_mono : StrictMonoOn φ I := fun u hu v hv huv ↦ by
    simp only [φ]; nlinarith [(Set.mem_Icc.mp hu).2, (Set.mem_Icc.mp hv).2]
  have hsy : ∀ i : Fin 3, TauCeti.orderStatistic i (φ ∘ x) = (φ ∘ x) i :=
    orderStatistic_eq_of_monotone fun i j hij ↦
      hφ_mono.monotoneOn (hxI i) (hxI j) (hx_strict.monotone hij)
  have hty : (∑ i : Fin 3, w i * TauCeti.orderStatistic i (φ ∘ x)) = 7 / 3 := by
    simp only [hsy, Function.comp_apply, φ, w, Fin.sum_univ_three, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  have hlhs : interpEmpiricalCdf (φ ∘ x) (7 / 3) = 16 / 27 := by
    rw [interpEmpiricalCdf_Ico (φ ∘ x) ⟨0, by omega⟩ (by decide)
      (by rw [hsy]; simp [x, φ]; norm_num) (by rw [hsy]; simp [x, φ]; norm_num), hsy, hsy]
    simp [x, φ]; norm_num
  refine ⟨x, I, φ, w, hx_strict.injective, hxI, hφ_not_conv, hφ_mono, fun _ ↦ by norm_num,
    by simp [w], ?_⟩
  rw [htx, hty, hlhs, hrhs]; norm_num

end ConvexJensen

end ProbabilityTheory
