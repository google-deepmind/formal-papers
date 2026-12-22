/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Equidistribution.Polynomial

/-!
# Uniform Quadratic Weyl Exponential Sums

This module establishes quantitative van der Corput bounds and exact irrationality criteria for
quadratic Weyl exponential sums
$$S_m(a, b, c) = \sum_{j=1}^{m} e(a j^2 + b j + c)$$
uniformly across all real linear and constant coefficients $(b, c) \in \mathbb{R}^2$:

- Pointwise bounds and `BddAbove` supremum guards over $(b, c) \in \mathbb{R}^2$ for unnormalized
  and normalized quadratic Weyl sums.
- Quantitative coefficient-uniform van der Corput correlation bounds for irrational leading
  coefficient $a \in \mathbb{R} \setminus \mathbb{Q}$, together with uniform $o(m)$ decay and
  explicit $\varepsilon m$ polynomial-evaluation bounds.
- Discrete character-orthogonality Parseval identity at rational leading coefficients $a = u / v$,
  proving the full converse (`Irrational a` if and only if uniform $o(m)$ decay holds), alongside
  positive ($a = \sqrt{2}$) and linear-shift sharpness ($a = 1 / 2$) witnesses.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `Real.norm_sum_stdExp_quadratic_le`, `Real.bddAbove_range_norm_sum_stdExp_quadratic`,
  `Real.bddAbove_range_norm_avg_stdExp_quadratic`,
  `Real.iSup_norm_sum_stdExp_quadratic_eq_mul_iSup_avg`: trivial norm bounds, `BddAbove` guards,
  and scaling identity over $(b, c) \in \mathbb{R}^2$.
* `Real.sq_norm_avg_stdExp_quadratic_le`, `Real.sq_iSup_norm_avg_stdExp_quadratic_le`:
  quantitative $(b, c)$-uniform van der Corput bounds for irrational $a$.
* `Real.tendsto_iSup_norm_avg_stdExp_quadratic`, `Real.isLittleO_iSup_norm_sum_stdExp_quadratic`,
  `Real.exists_forall_norm_sum_stdExp_quadratic_le`,
  `Real.exists_forall_norm_sum_stdExp_quadratic_eval_le`: uniform $o(m)$ decay and explicit
  $\varepsilon m$ bounds.
* `Real.sum_range_sq_norm_sum_stdExp_rat_quadratic`,
  `Real.exists_mem_range_sqrt_le_norm_sum_stdExp_rat_quadratic`,
  `Real.tendsto_iSup_norm_avg_stdExp_quadratic_iff`,
  `Real.isLittleO_iSup_norm_sum_stdExp_quadratic_iff`: rational Parseval obstruction and exact
  irrationality characterizations.
* `Real.isLittleO_iSup_norm_sum_stdExp_quadratic_sqrt_two`,
  `Real.norm_sum_stdExp_half_mul_sq_le_one`, `Real.isLittleO_norm_sum_stdExp_half_mul_sq`,
  `Real.sum_stdExp_half_mul_sq_add_half_mul_eq`,
  `Real.norm_sum_stdExp_half_mul_sq_add_half_mul_eq`: concrete positive and sharpness witnesses.

## References

* H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. **77** (1916), 313–352,
  `doi:10.1007/bf01475864`.
* T. Kamae and M. Mendès France, *Van der Corput's difference theorem*, Israel J. Math. **31**
  (1978), 335–342, `doi:10.1007/bf02761498`.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, Cambridge University
  Press, 1991, `doi:10.1017/cbo9780511661976`.
* M. N. Huxley, *Area, Lattice Points, and Exponential Sums*, Oxford University Press, 1996,
  `doi:10.1093/oso/9780198534662.001.0001`.
* David Conlon, Jakob Führer, *Non-spherical sets versus lines in Euclidean Ramsey theory*,
  arXiv:2406.07718 (2024) (source licensed under CC BY 4.0).

## Tags

Weyl sum, quadratic exponential sum, van der Corput, equidistribution
-/

public section

namespace Real

/-! ### Supremum guards for quadratic Weyl exponential sums -/

/-- The norm of the quadratic Weyl sum $\sum_{j=1}^m e(a j^2 + b j + c)$ never exceeds $m$. -/
theorem norm_sum_stdExp_quadratic_le (a b c : ℝ) (m : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (a * (j : ℝ) ^ 2 + b * (j : ℝ) + c)‖ ≤ m :=
  norm_sum_stdExp_Icc_le (fun j ↦ a * (j : ℝ) ^ 2 + b * (j : ℝ) + c) m

/-- Every normalized quadratic Weyl average $m^{-1} \sum_{j=1}^m e(a j^2 + b j + c)$ has norm at
most $1$. -/
theorem norm_avg_stdExp_quadratic_le_one (a b c : ℝ) (m : ℕ) :
    ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp (a * (j : ℝ) ^ 2 + b * (j : ℝ) + c)‖ ≤ 1 := by
  simpa only [Nat.add_zero, one_mul] using
    norm_stdExp_avg_le_one (fun j ↦ a * (j : ℝ) ^ 2 + b * (j : ℝ) + c) 1 m 0

/-- For fixed $a \in \mathbb{R}$ and $m \in \mathbb{N}$, the norms of the quadratic Weyl sums
$\sum_{j=1}^m e(a j^2 + b j + c)$ are bounded above as $(b, c)$ ranges over $\mathbb{R}^2$. -/
theorem bddAbove_range_norm_sum_stdExp_quadratic (a : ℝ) (m : ℕ) :
    BddAbove (Set.range fun p : ℝ × ℝ ↦
      ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) :=
  ⟨m, by rintro _ ⟨p, rfl⟩; exact norm_sum_stdExp_quadratic_le a p.1 p.2 m⟩

/-- For fixed $a \in \mathbb{R}$ and $m \in \mathbb{N}$, the norms of the normalized quadratic Weyl
averages $m^{-1} \sum_{j=1}^m e(a j^2 + b j + c)$ are bounded above over $(b, c) \in
\mathbb{R}^2$. -/
theorem bddAbove_range_norm_avg_stdExp_quadratic (a : ℝ) (m : ℕ) :
    BddAbove (Set.range fun p : ℝ × ℝ ↦
      ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact norm_avg_stdExp_quadratic_le_one a p.1 p.2 m⟩

/-- Every quadratic Weyl sum at coefficients $(b, c)$ is bounded by the supremum over
$\mathbb{R}^2$. -/
theorem norm_sum_stdExp_quadratic_le_iSup (a b c : ℝ) (m : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (a * (j : ℝ) ^ 2 + b * (j : ℝ) + c)‖ ≤
      ⨆ p : ℝ × ℝ, ‖∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖ :=
  le_ciSup (bddAbove_range_norm_sum_stdExp_quadratic a m) (b, c)

/-- Every normalized quadratic Weyl average at coefficients $(b, c)$ is bounded by the supremum
over $\mathbb{R}^2$. -/
theorem norm_avg_stdExp_quadratic_le_iSup (a b c : ℝ) (m : ℕ) :
    ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + b * (j : ℝ) + c)‖ ≤
      ⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖ :=
  le_ciSup (bddAbove_range_norm_avg_stdExp_quadratic a m) (b, c)

/-- Nonnegativity of the coefficient-uniform supremum of quadratic Weyl sum norms. -/
theorem iSup_norm_sum_stdExp_quadratic_nonneg (a : ℝ) (m : ℕ) :
    0 ≤ ⨆ p : ℝ × ℝ, ‖∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖ :=
  (norm_nonneg _).trans (norm_sum_stdExp_quadratic_le_iSup a 0 0 m)

/-- The coefficient-uniform supremum of quadratic Weyl sum norms never exceeds $m$. -/
theorem iSup_norm_sum_stdExp_quadratic_le (a : ℝ) (m : ℕ) :
    (⨆ p : ℝ × ℝ, ‖∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) ≤ m :=
  ciSup_le fun p ↦ norm_sum_stdExp_quadratic_le a p.1 p.2 m

/-- Nonnegativity of the coefficient-uniform supremum of normalized quadratic Weyl averages. -/
theorem iSup_norm_avg_stdExp_quadratic_nonneg (a : ℝ) (m : ℕ) :
    0 ≤ ⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖ :=
  (norm_nonneg _).trans (norm_avg_stdExp_quadratic_le_iSup a 0 0 m)

/-- The coefficient-uniform supremum of normalized quadratic Weyl averages is at most $1$. -/
theorem iSup_norm_avg_stdExp_quadratic_le_one (a : ℝ) (m : ℕ) :
    (⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) ≤ 1 :=
  ciSup_le fun p ↦ norm_avg_stdExp_quadratic_le_one a p.1 p.2 m

/-- Scaling identity relating the $(b, c)$-supremum of unnormalized quadratic Weyl sums to $m$
times the $(b, c)$-supremum of normalized quadratic Weyl averages. -/
theorem iSup_norm_sum_stdExp_quadratic_eq_mul_iSup_avg (a : ℝ) (m : ℕ) :
    (⨆ p : ℝ × ℝ, ‖∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) =
      (m : ℝ) * ⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hterm (p : ℝ × ℝ) :
        ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖ =
          (m : ℝ) * ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
            CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_inv_cancel_left₀ hm_pos.ne']
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun p ↦ ?_
      rw [hterm p]
      exact mul_le_mul_of_nonneg_left (norm_avg_stdExp_quadratic_le_iSup a p.1 p.2 m) hm_pos.le
    · rw [← le_div_iff₀' hm_pos]
      refine ciSup_le fun p ↦ ?_
      rw [le_div_iff₀' hm_pos, ← hterm p]
      exact norm_sum_stdExp_quadratic_le_iSup a p.1 p.2 m

/-! ### Quantitative coefficient-uniform van der Corput bound and uniform `o(m)` decay -/

/-- Quantitative $(b, c)$-uniform van der Corput inequality for the normalized quadratic Weyl sum
$m^{-1} \sum_{j=1}^m e(a j^2 + b j + c)$ with irrational leading coefficient $a$. -/
theorem sq_norm_avg_stdExp_quadratic_le {a : ℝ} (ha : Irrational a) (b c : ℝ) {m H : ℕ}
    (hm : 1 ≤ m) (hH : 1 ≤ H) :
    ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + b * (j : ℝ) + c)‖ ^ 2 ≤
      ((m + H : ℝ) / (m : ℝ)) * (1 / (H : ℝ) + (H : ℝ) / (3 * (m : ℝ)) +
        (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 (H - 1),
          (1 - (d : ℝ) / (H : ℝ)) * (2 * (m : ℝ) * Real.distInt (2 * (d : ℝ) * a))⁻¹) := by
  let z : ℕ → ℂ := fun n ↦ CircleMethod.stdExp (a * (n : ℝ) ^ 2 + b * (n : ℝ) + c)
  have hvdc := sq_norm_avg_shift_le_vanDerCorput
    (z := z) (fun n ↦ (CircleMethod.norm_stdExp _).le) hm hH 0
  simp only [Nat.add_zero] at hvdc
  refine hvdc.trans ?_
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  gcongr with d hd
  · rw [Finset.mem_Icc] at hd
    exact sub_nonneg.mpr ((div_le_one hHpos).mpr (Nat.cast_le.mpr (by omega)))
  · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hda : Irrational (2 * (d : ℝ) * a) := by
      have hcast : (((2 * d : ℕ) : ℝ) * a) = 2 * (d : ℝ) * a := by push_cast; ring
      exact hcast ▸ ha.natCast_mul (by omega : 2 * d ≠ 0)
    have hcorr : (∑ n ∈ Finset.Icc 1 m, z (n + d) * star (z n)) =
        ∑ n ∈ Finset.Icc 1 m, CircleMethod.stdExp
          (((1 : ℕ) : ℝ) * (((n + 0 : ℕ) : ℝ) * (2 * (d : ℝ) * a) +
            (a * (d : ℝ) ^ 2 + b * (d : ℝ)))) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [z]
      rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
      congr 1; push_cast; ring
    rw [hcorr]
    simpa only [Nat.cast_one, one_mul] using
      norm_stdExp_avg_nat_mul_add_le hda (a * (d : ℝ) ^ 2 + b * (d : ℝ)) (le_rfl : 1 ≤ 1) m 0

/-- Quantitative van der Corput upper bound for the squared $(b, c)$-supremum of normalized
quadratic Weyl averages with irrational leading coefficient $a$. -/
theorem sq_iSup_norm_avg_stdExp_quadratic_le {a : ℝ} (ha : Irrational a) {m H : ℕ}
    (hm : 1 ≤ m) (hH : 1 ≤ H) :
    (⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) ^ 2 ≤
      ((m + H : ℝ) / (m : ℝ)) * (1 / (H : ℝ) + (H : ℝ) / (3 * (m : ℝ)) +
        (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 (H - 1),
          (1 - (d : ℝ) / (H : ℝ)) * (2 * (m : ℝ) * Real.distInt (2 * (d : ℝ) * a))⁻¹) := by
  set B : ℝ := ((m + H : ℝ) / (m : ℝ)) * (1 / (H : ℝ) + (H : ℝ) / (3 * (m : ℝ)) +
    (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 (H - 1),
      (1 - (d : ℝ) / (H : ℝ)) * (2 * (m : ℝ) * Real.distInt (2 * (d : ℝ) * a))⁻¹)
  have hB_nn : 0 ≤ B := (sq_nonneg _).trans (sq_norm_avg_stdExp_quadratic_le ha 0 0 hm hH)
  have hsup_le : (⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) ≤ √B :=
    ciSup_le fun p ↦ le_sqrt_of_sq_le (sq_norm_avg_stdExp_quadratic_le ha p.1 p.2 hm hH)
  calc (⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) ^ 2
    _ ≤ (√B) ^ 2 :=
      pow_le_pow_left₀ (iSup_norm_avg_stdExp_quadratic_nonneg a m) hsup_le 2
    _ = B := sq_sqrt hB_nn

/-- If $a \in \mathbb{R}$ is irrational, the supremum over $(b, c) \in \mathbb{R}^2$ of the
normalized quadratic Weyl averages $m^{-1} \sum_{j=1}^m e(a j^2 + b j + c)$ tends to $0$ as
$m \to \infty$. -/
theorem tendsto_iSup_norm_avg_stdExp_quadratic {a : ℝ} (ha : Irrational a) :
    Filter.Tendsto
      (fun m : ℕ ↦ ⨆ p : ℝ × ℝ,
        ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
          CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: choose a differencing parameter `H` with `1 / H < ε ^ 2 / 4`.
  obtain ⟨H, hH_gt⟩ := exists_nat_gt (4 / ε ^ 2)
  have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    subst h0; linarith [hH_gt, show 0 < 4 / ε ^ 2 by positivity]
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have h1H_lt : 1 / (H : ℝ) < ε ^ 2 / 4 := by
    rw [div_lt_iff₀ hHpos]; nlinarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hH_gt]
  -- Step 2: show the quantitative van der Corput upper bound converges to `1 / H` as `m → ∞`.
  set U : ℕ → ℝ := fun m ↦ ((m + H : ℝ) / (m : ℝ)) * (1 / (H : ℝ) + (H : ℝ) / (3 * (m : ℝ)) +
    (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 (H - 1),
      (1 - (d : ℝ) / (H : ℝ)) * (2 * (m : ℝ) * Real.distInt (2 * (d : ℝ) * a))⁻¹)
  have hU_lim : Filter.Tendsto U Filter.atTop (nhds (1 / (H : ℝ))) := by
    have hratio : Filter.Tendsto (fun m : ℕ ↦ (m + H : ℝ) / (m : ℝ)) Filter.atTop (nhds 1) := by
      refine Filter.Tendsto.congr' (f₁ := fun m : ℕ ↦ (1 : ℝ) + (H : ℝ) * (1 / (m : ℝ))) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      · simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul (H : ℝ))
    have hmid : Filter.Tendsto (fun m : ℕ ↦ (H : ℝ) / (3 * (m : ℝ))) Filter.atTop (nhds 0) := by
      rw [show (fun m : ℕ ↦ (H : ℝ) / (3 * (m : ℝ))) =
          fun m : ℕ ↦ ((H : ℝ) / 3) * (1 / (m : ℝ)) by ext m; ring]
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul ((H : ℝ) / 3)
    have hsum : Filter.Tendsto
        (fun m : ℕ ↦ ∑ d ∈ Finset.Icc 1 (H - 1),
          (1 - (d : ℝ) / (H : ℝ)) * (2 * (m : ℝ) * Real.distInt (2 * (d : ℝ) * a))⁻¹)
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc 1 (H - 1), (0 : ℝ) by simp]
      refine tendsto_finsetSum _ fun d _ ↦ ?_
      rw [show (fun m : ℕ ↦ (1 - (d : ℝ) / (H : ℝ)) *
            (2 * (m : ℝ) * Real.distInt (2 * (d : ℝ) * a))⁻¹) =
          fun m : ℕ ↦ ((1 - (d : ℝ) / (H : ℝ)) * (2 * Real.distInt (2 * (d : ℝ) * a))⁻¹) *
            (1 / (m : ℝ)) by ext m; field_simp]
      simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul
        ((1 - (d : ℝ) / (H : ℝ)) * (2 * Real.distInt (2 * (d : ℝ) * a))⁻¹)
    have hinner := (tendsto_const_nhds (x := 1 / (H : ℝ)).add hmid).add
      (hsum.const_mul (2 / (H : ℝ)))
    simp only [mul_zero, add_zero] at hinner
    simpa only [one_mul] using hratio.mul hinner
  -- Step 3: conclude the squared supremum is `< (ε / 2) ^ 2` for all sufficiently large `m`.
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hU_lim (ε ^ 2 / 4 - 1 / (H : ℝ)) (sub_pos.mpr h1H_lt)
  refine ⟨max M₀ 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hUm : U m < ε ^ 2 / 4 := by
    have hdist := hM₀ m (le_of_max_le_left hm)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hnn := iSup_norm_avg_stdExp_quadratic_nonneg a m
  have hsq : (⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) ^ 2 < (ε / 2) ^ 2 :=
    (sq_iSup_norm_avg_stdExp_quadratic_le ha hm1 hH1).trans_lt (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  nlinarith

/-- For any $a \in \mathbb{R}$, $(b, c)$-uniform $o(m)$ decay of the quadratic Weyl sums is
equivalent to convergence to $0$ of the $(b, c)$-supremum of normalized quadratic Weyl averages. -/
theorem isLittleO_iSup_norm_sum_stdExp_quadratic_iff_tendsto_avg (a : ℝ) :
    ((fun m : ℕ ↦ ⨆ p : ℝ × ℝ, ‖∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) =o[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ))) ↔
      Filter.Tendsto
        (fun m : ℕ ↦ ⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
          CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖)
        Filter.atTop (nhds 0) := by
  refine ⟨fun ho ↦ ?_, fun hlim ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (ho.bound (half_pos hε))
    refine ⟨max M₀ 1, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := le_of_max_le_right hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hnn := iSup_norm_avg_stdExp_quadratic_nonneg a m
    have hbd := hM₀ m (le_of_max_le_left hm)
    rw [Real.norm_of_nonneg (iSup_norm_sum_stdExp_quadratic_nonneg a m),
      Real.norm_of_nonneg hm_pos.le, iSup_norm_sum_stdExp_quadratic_eq_mul_iSup_avg,
      mul_comm (ε / 2) (m : ℝ)] at hbd
    have hle : (⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖) ≤ ε / 2 :=
      le_of_mul_le_mul_left hbd hm_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim c hc
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
    have hdist := hM₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_norm_avg_stdExp_quadratic_nonneg a m)] at hdist
    rw [Real.norm_of_nonneg (iSup_norm_sum_stdExp_quadratic_nonneg a m),
      Real.norm_of_nonneg (Nat.cast_nonneg m), iSup_norm_sum_stdExp_quadratic_eq_mul_iSup_avg,
      mul_comm c (m : ℝ)]
    exact mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg m)

/-- If $a \in \mathbb{R}$ is irrational, the supremum over $(b, c) \in \mathbb{R}^2$ of
$\bigl\|\sum_{j=1}^m e(a j^2 + b j + c)\bigr\|$ is $o(m)$ as $m \to \infty$. -/
theorem isLittleO_iSup_norm_sum_stdExp_quadratic {a : ℝ} (ha : Irrational a) :
    (fun m : ℕ ↦ ⨆ p : ℝ × ℝ,
      ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖)
      =o[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) :=
  (isLittleO_iSup_norm_sum_stdExp_quadratic_iff_tendsto_avg a).mpr
    (tendsto_iSup_norm_avg_stdExp_quadratic ha)

/-- Explicit $\varepsilon$-uniform bound for quadratic Weyl sums: if $a \in \mathbb{R}$ is
irrational and $\varepsilon > 0$, there exists $M \in \mathbb{N}$ such that every $m \ge M$ and
all $b, c \in \mathbb{R}$ satisfy $\bigl\|\sum_{j=1}^m e(a j^2 + b j + c)\bigr\| \le \varepsilon
m$. -/
theorem exists_forall_norm_sum_stdExp_quadratic_le {a : ℝ} (ha : Irrational a) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ b c : ℝ,
      ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (a * (j : ℝ) ^ 2 + b * (j : ℝ) + c)‖ ≤
        ε * (m : ℝ) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((isLittleO_iSup_norm_sum_stdExp_quadratic ha).bound hε)
  refine ⟨M, fun m hm b c ↦ (norm_sum_stdExp_quadratic_le_iSup a b c m).trans ?_⟩
  have hbd := hM m hm
  rwa [Real.norm_of_nonneg (iSup_norm_sum_stdExp_quadratic_nonneg a m),
    Real.norm_of_nonneg (Nat.cast_nonneg m)] at hbd

/-- Polynomial-evaluation corollary of `Real.exists_forall_norm_sum_stdExp_quadratic_le` for
quadratic polynomials $a X^2 + b X + c \in \mathbb{R}[X]$ with irrational leading coefficient
$a$. -/
theorem exists_forall_norm_sum_stdExp_quadratic_eval_le {a : ℝ} (ha : Irrational a) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ b c : ℝ,
      ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp
          ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
            Polynomial.C c).eval (j : ℝ))‖ ≤
        ε * (m : ℝ) := by
  obtain ⟨M, hM⟩ := exists_forall_norm_sum_stdExp_quadratic_le ha hε
  refine ⟨M, fun m hm b c ↦ ?_⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X] using hM m hm b c

/-! ### Converse rational obstruction and sharpness witnesses -/

private lemma sum_range_stdExp_diff_div_eq {v : ℕ} (hv : 1 ≤ v) {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ Finset.Icc 1 v) (hr₂ : r₂ ∈ Finset.Icc 1 v) :
    (∑ k ∈ Finset.range v,
        CircleMethod.stdExp ((k : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) / (v : ℝ)))) =
      if r₁ = r₂ then (v : ℂ) else 0 := by
  split_ifs with heq
  · subst heq; simp
  · rw [Finset.mem_Icc] at hr₁ hr₂
    have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set θ : ℝ := ((r₁ : ℝ) - (r₂ : ℝ)) / (v : ℝ)
    have hpow : (CircleMethod.stdExp θ) ^ v = 1 := by
      rw [← CircleMethod.stdExp_nat_mul, show (v : ℝ) * θ = (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) by
        dsimp only [θ]; push_cast; field_simp, CircleMethod.stdExp_intCast]
    have hne1 : CircleMethod.stdExp θ - 1 ≠ 0 := fun h0 ↦ by
      have h1 : CircleMethod.stdExp θ = 1 := sub_eq_zero.mp h0
      have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one θ
      rw [h1, sub_self, norm_zero] at h4
      have hdist0 : distInt θ = 0 := le_antisymm (by linarith) (distInt_nonneg θ)
      obtain ⟨m, hm⟩ := distInt_eq_zero_iff.mp hdist0
      have hmul : (r₁ : ℝ) - (r₂ : ℝ) = (m : ℝ) * (v : ℝ) := by
        dsimp only [θ] at hm; exact (div_eq_iff hv0).mp hm
      have hint : (r₁ : ℤ) - (r₂ : ℤ) = m * (v : ℤ) := by exact_mod_cast hmul
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · nlinarith [show m ≤ -1 by omega, show (1 : ℤ) ≤ r₁ by omega,
          show (r₂ : ℤ) ≤ v by omega]
      · omega
      · nlinarith [show (1 : ℤ) ≤ m by omega, show (r₁ : ℤ) ≤ v by omega,
          show (1 : ℤ) ≤ r₂ by omega]
    apply mul_right_cancel₀ hne1
    simp_rw [CircleMethod.stdExp_nat_mul]
    rw [geom_sum_mul, hpow, sub_self, zero_mul]

/-- Discrete Fourier Parseval identity for rational quadratic Weyl period sums: for $u \in
\mathbb{Z}$ and $v \ge 1$,
$$\sum_{k=0}^{v-1} \left\|\sum_{r=1}^v e\!\left(\frac{u}{v} r^2 + \frac{k}{v} r\right)\right\|^2
= v^2.$$ -/
theorem sum_range_sq_norm_sum_stdExp_rat_quadratic (u : ℤ) {v : ℕ} (hv : 1 ≤ v) :
    (∑ k ∈ Finset.range v,
        ‖∑ r ∈ Finset.Icc 1 v, CircleMethod.stdExp
          (((u : ℝ) / (v : ℝ)) * (r : ℝ) ^ 2 + ((k : ℝ) / (v : ℝ)) * (r : ℝ))‖ ^ 2) =
      (v : ℝ) ^ 2 := by
  let S : ℕ → ℂ := fun k ↦ ∑ r ∈ Finset.Icc 1 v,
    CircleMethod.stdExp (((u : ℝ) / (v : ℝ)) * (r : ℝ) ^ 2 + ((k : ℝ) / (v : ℝ)) * (r : ℝ))
  change (∑ k ∈ Finset.range v, ‖S k‖ ^ 2) = (v : ℝ) ^ 2
  apply Complex.ofReal_injective
  -- Step 1: expand `‖S k‖ ^ 2 = S k * star (S k)` as a double sum and swap summation order.
  have hnorm_sq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  rw [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
  simp_rw [hnorm_sq]
  have hexpand (k : ℕ) : S k * star (S k) =
      ∑ r₁ ∈ Finset.Icc 1 v, ∑ r₂ ∈ Finset.Icc 1 v,
        CircleMethod.stdExp (((u : ℝ) / (v : ℝ)) * ((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2)) *
          CircleMethod.stdExp ((k : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) / (v : ℝ))) := by
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
    congr 1; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  -- Step 2: evaluate each inner character sum over `k ∈ range v` by orthogonality.
  have hrow : ∀ r₁ ∈ Finset.Icc 1 v,
      (∑ k ∈ Finset.range v, ∑ r₂ ∈ Finset.Icc 1 v,
          CircleMethod.stdExp (((u : ℝ) / (v : ℝ)) * ((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2)) *
            CircleMethod.stdExp ((k : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) / (v : ℝ)))) =
        (v : ℂ) := fun r₁ hr₁ ↦ by
    rw [Finset.sum_comm]
    have hcol : ∀ r₂ ∈ Finset.Icc 1 v,
        (∑ k ∈ Finset.range v,
            CircleMethod.stdExp (((u : ℝ) / (v : ℝ)) * ((r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2)) *
              CircleMethod.stdExp ((k : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) / (v : ℝ)))) =
          if r₁ = r₂ then (v : ℂ) else 0 := fun r₂ hr₂ ↦ by
      rw [← Finset.mul_sum, sum_range_stdExp_diff_div_eq hv hr₁ hr₂]
      split_ifs with heq
      · subst heq; simp
      · simp
    rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq]
    simp only [hr₁, ↓reduceIte]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Icc,
    show v + 1 - 1 = v by omega, nsmul_eq_mul, sq]

/-- For every $u \in \mathbb{Z}$ and $v \ge 1$, there exists a linear frequency $k \in \{0, \dots,
v - 1\}$ whose period quadratic Weyl sum has norm at least $\sqrt{v}$. -/
theorem exists_mem_range_sqrt_le_norm_sum_stdExp_rat_quadratic (u : ℤ) {v : ℕ} (hv : 1 ≤ v) :
    ∃ k ∈ Finset.range v,
      √(v : ℝ) ≤ ‖∑ r ∈ Finset.Icc 1 v, CircleMethod.stdExp
        (((u : ℝ) / (v : ℝ)) * (r : ℝ) ^ 2 + ((k : ℝ) / (v : ℝ)) * (r : ℝ))‖ := by
  set S : ℕ → ℂ := fun k ↦ ∑ r ∈ Finset.Icc 1 v,
    CircleMethod.stdExp (((u : ℝ) / (v : ℝ)) * (r : ℝ) ^ 2 + ((k : ℝ) / (v : ℝ)) * (r : ℝ))
  by_contra! hlt
  have hlt_sq : ∀ k ∈ Finset.range v, ‖S k‖ ^ 2 < (v : ℝ) := fun k hk ↦ by
    have hk_lt := hlt k hk
    calc ‖S k‖ ^ 2 < (√(v : ℝ)) ^ 2 := pow_lt_pow_left₀ hk_lt (norm_nonneg _) (by omega)
      _ = (v : ℝ) := sq_sqrt (Nat.cast_nonneg v)
  have hsum_lt : (∑ k ∈ Finset.range v, ‖S k‖ ^ 2) < ∑ _ ∈ Finset.range v, (v : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hlt_sq
  rw [sum_range_sq_norm_sum_stdExp_rat_quadratic u hv, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sq] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma sum_Icc_mul_periodic_eq {v : ℕ} {g : ℕ → ℂ} (hper : ∀ j, g (j + v) = g j) (t : ℕ) :
    (∑ j ∈ Finset.Icc 1 (t * v), g j) = (t : ℂ) * ∑ r ∈ Finset.Icc 1 v, g r := by
  have hshift (s j : ℕ) : g (j + s * v) = g j := by
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hrange : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, g j = ∑ j ∈ Finset.range n, g (j + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Finset.sum_range_succ]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, hrange (t * v + v), Finset.sum_range_add, ← hrange (t * v), ih]
    have htail : (∑ j ∈ Finset.range v, g (t * v + j + 1)) = ∑ r ∈ Finset.Icc 1 v, g r := by
      rw [hrange v]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show t * v + j + 1 = (j + 1) + t * v by omega, hshift]
    rw [htail]; push_cast; ring

private lemma not_tendsto_iSup_norm_avg_stdExp_quadratic_of_not_irrational {a : ℝ}
    (ha : ¬ Irrational a) :
    ¬ Filter.Tendsto
        (fun m : ℕ ↦ ⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
          CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖)
        Filter.atTop (nhds 0) := by
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational ha
  intro hlim
  set u : ℤ := q.num
  set v : ℕ := q.den
  have hv : 1 ≤ v := q.pos
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  obtain ⟨k, _, hk⟩ := exists_mem_range_sqrt_le_norm_sum_stdExp_rat_quadratic u hv
  let g : ℕ → ℂ := fun j ↦
    CircleMethod.stdExp (((u : ℝ) / (v : ℝ)) * (j : ℝ) ^ 2 + ((k : ℝ) / (v : ℝ)) * (j : ℝ))
  have hper (j : ℕ) : g (j + v) = g j := by
    dsimp only [g]
    have harg : ((u : ℝ) / (v : ℝ)) * ((j + v : ℕ) : ℝ) ^ 2 +
          ((k : ℝ) / (v : ℝ)) * ((j + v : ℕ) : ℝ) =
        (((u : ℝ) / (v : ℝ)) * (j : ℝ) ^ 2 + ((k : ℝ) / (v : ℝ)) * (j : ℝ)) +
          (((2 * u * (j : ℤ) + u * (v : ℤ) + (k : ℤ) : ℤ)) : ℝ) := by
      have hv0 : (v : ℝ) ≠ 0 := hv_pos.ne'
      push_cast; field_simp; ring
    rw [harg, CircleMethod.stdExp_add_intCast]
  set ε : ℝ := (v : ℝ)⁻¹ * √(v : ℝ)
  have hε_pos : 0 < ε := mul_pos (inv_pos.mpr hv_pos) (sqrt_pos.mpr hv_pos)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ε hε_pos
  set t : ℕ := max M 1
  have ht1 : 1 ≤ t := le_max_right M 1
  have hMt : M ≤ t * v :=
    (le_max_left M 1).trans (Nat.le_mul_of_pos_right t hv)
  have hlt := hM (t * v) hMt
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (iSup_norm_avg_stdExp_quadratic_nonneg (q : ℝ) (t * v))] at hlt
  have hlow : ε ≤ ‖((t * v : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (t * v),
      CircleMethod.stdExp ((q : ℝ) * (j : ℝ) ^ 2 + ((k : ℝ) / (v : ℝ)) * (j : ℝ) + 0)‖ := by
    have hsum_eq : (∑ j ∈ Finset.Icc 1 (t * v),
          CircleMethod.stdExp ((q : ℝ) * (j : ℝ) ^ 2 + ((k : ℝ) / (v : ℝ)) * (j : ℝ) + 0)) =
        (t : ℂ) * ∑ r ∈ Finset.Icc 1 v, g r := by
      simp_rw [add_zero, Rat.cast_def]
      exact sum_Icc_mul_periodic_eq hper t
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum_eq, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, Complex.norm_natCast,
      Nat.cast_mul, mul_inv_rev, mul_assoc (v : ℝ)⁻¹, inv_mul_cancel_left₀ ht0]
    exact mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hv_pos.le)
  exact not_lt_of_ge (hlow.trans (norm_avg_stdExp_quadratic_le_iSup (q : ℝ) (k / v) 0 (t * v))) hlt

/-- Exact irrationality criterion for normalized quadratic Weyl averages: the supremum over
$(b, c) \in \mathbb{R}^2$ of $\bigl\|m^{-1} \sum_{j=1}^m e(a j^2 + b j + c)\bigr\|$ converges to
$0$ as $m \to \infty$ if and only if $a$ is irrational. -/
theorem tendsto_iSup_norm_avg_stdExp_quadratic_iff (a : ℝ) :
    Filter.Tendsto
        (fun m : ℕ ↦ ⨆ p : ℝ × ℝ, ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
          CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖)
        Filter.atTop (nhds 0) ↔
      Irrational a :=
  ⟨fun hlim ↦ by_contra fun ha ↦ not_tendsto_iSup_norm_avg_stdExp_quadratic_of_not_irrational ha
    hlim, tendsto_iSup_norm_avg_stdExp_quadratic⟩

/-- Exact irrationality criterion for $(b, c)$-uniform quadratic Weyl sums: the supremum over
$(b, c) \in \mathbb{R}^2$ of $\bigl\|\sum_{j=1}^m e(a j^2 + b j + c)\bigr\|$ is $o(m)$ as
$m \to \infty$ if and only if $a$ is irrational. -/
theorem isLittleO_iSup_norm_sum_stdExp_quadratic_iff (a : ℝ) :
    ((fun m : ℕ ↦ ⨆ p : ℝ × ℝ,
        ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (a * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖)
      =o[Filter.atTop] (fun m : ℕ ↦ (m : ℝ))) ↔
      Irrational a :=
  (isLittleO_iSup_norm_sum_stdExp_quadratic_iff_tendsto_avg a).trans
    (tendsto_iSup_norm_avg_stdExp_quadratic_iff a)

/-- Positive non-vacuity witness: at $a = \sqrt{2}$, the $(b, c)$-uniform supremum of quadratic
Weyl sums $\sum_{j=1}^m e(\sqrt{2}\,j^2 + b j + c)$ is $o(m)$ as $m \to \infty$. -/
theorem isLittleO_iSup_norm_sum_stdExp_quadratic_sqrt_two :
    (fun m : ℕ ↦ ⨆ p : ℝ × ℝ,
      ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (√2 * (j : ℝ) ^ 2 + p.1 * (j : ℝ) + p.2)‖)
      =o[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) :=
  isLittleO_iSup_norm_sum_stdExp_quadratic irrational_sqrt_two

private lemma stdExp_half_mul_sq_eq (j : ℕ) :
    CircleMethod.stdExp ((1 / 2 : ℝ) * (j : ℝ) ^ 2) = (-1 : ℂ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have harg : (1 / 2 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2 =
        ((1 / 2 : ℝ) * (j : ℝ) ^ 2 + (1 / 2 : ℝ)) + ((j : ℤ) : ℝ) := by
      push_cast; ring
    rw [harg, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_add, ih,
      CircleMethod.stdExp_half, pow_succ]

/-- Sharpness of linear-shift uniformity (unshifted branch): at the rational leading coefficient
$a = 1 / 2$ with $b = 0, c = 0$, the homogeneous quadratic Weyl sum satisfies
$\bigl\|\sum_{j=1}^m e(j^2 / 2)\bigr\| \le 1$ for every $m \in \mathbb{N}$. -/
theorem norm_sum_stdExp_half_mul_sq_le_one (m : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp ((1 / 2 : ℝ) * (j : ℝ) ^ 2)‖ ≤ 1 := by
  simp_rw [stdExp_half_mul_sq_eq]
  have hval : (∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ j) = if Even m then 0 else -1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
      simp only [Nat.even_add_one]
      by_cases hm : Even m
      · simp only [hm, ↓reduceIte, not_true_eq_false, pow_succ, hm.neg_one_pow]
        ring
      · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
        simp only [hm, ↓reduceIte, not_false_eq_true, pow_succ, hodd.neg_one_pow]
        ring
  rw [hval]
  split_ifs <;> simp

/-- At $a = 1 / 2$ with fixed $b = 0, c = 0$, the unshifted quadratic Weyl sum norm
$\bigl\|\sum_{j=1}^m e(j^2 / 2)\bigr\|$ is $o(m)$ as $m \to \infty$, contrasting with the failure
of $(b, c)$-uniform $o(m)$ decay. -/
theorem isLittleO_norm_sum_stdExp_half_mul_sq :
    (fun m : ℕ ↦ ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp ((1 / 2 : ℝ) * (j : ℝ) ^ 2)‖)
      =o[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  filter_upwards [Filter.eventually_ge_atTop (max M 1)] with m hm
  have hm_ge : (1 / c) ≤ (m : ℝ) :=
    hM.le.trans (Nat.cast_le.mpr (le_of_max_le_left hm))
  have h1_le : 1 ≤ c * (m : ℝ) := by
    rwa [div_le_iff₀ hc, mul_comm] at hm_ge
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg m)]
  exact (norm_sum_stdExp_half_mul_sq_le_one m).trans h1_le

/-- Sharpness of linear-shift uniformity (shifted branch): at $a = 1 / 2, b = 1 / 2, c = 0$,
every term $e(j^2 / 2 + j / 2)$ equals $1$, so $\sum_{j=1}^m e(j^2 / 2 + j / 2) = m$ for all
$m \in \mathbb{N}$. -/
theorem sum_stdExp_half_mul_sq_add_half_mul_eq (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp ((1 / 2 : ℝ) * (j : ℝ) ^ 2 + (1 / 2 : ℝ) * (j : ℝ))) = (m : ℂ) := by
  have hterm (j : ℕ) :
      CircleMethod.stdExp ((1 / 2 : ℝ) * (j : ℝ) ^ 2 + (1 / 2 : ℝ) * (j : ℝ)) = 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have harg : (1 / 2 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2 + (1 / 2 : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((1 / 2 : ℝ) * (j : ℝ) ^ 2 + (1 / 2 : ℝ) * (j : ℝ)) + (((j + 1 : ℕ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [harg, CircleMethod.stdExp_add_intCast, ih]
  simp_rw [hterm]
  simp

/-- At $a = 1 / 2, b = 1 / 2, c = 0$, the quadratic Weyl sum has norm equal to $m$ for all
$m \in \mathbb{N}$, witnessing linear non-cancellation when the linear coefficient $b$ is allowed
to vary. -/
theorem norm_sum_stdExp_half_mul_sq_add_half_mul_eq (m : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp ((1 / 2 : ℝ) * (j : ℝ) ^ 2 + (1 / 2 : ℝ) * (j : ℝ))‖ = m := by
  rw [sum_stdExp_half_mul_sq_add_half_mul_eq, Complex.norm_natCast]

end Real
