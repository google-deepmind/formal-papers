/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Probability.Quantile

/-!
# Quantile Loss, Population Quantile Characterization, and Coordinate Projections

Foundational theory of the asymmetric absolute deviation (check or pinball) loss, population
quantile minimization via $M$-estimation, and quantile-loss optimality of linear coordinate
projections onto support subspaces, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Scalar quantile loss (`PaperLib.Statistics.quantileLoss`)**: piecewise evaluation on `(0, ∞)`
   and `(-∞, 0]`, pointwise representation `max (τ * x) ((τ - 1) * x)`, symmetric specialization at
   `1 / 2`, nonnegativity and positive-definiteness on `(0, 1)`, subadditivity, reverse triangle
   inequality, positive homogeneity, continuity, measurability, scale constant
   `PaperLib.Statistics.quantileScale`, asymmetry constant `PaperLib.Statistics.quantileAsym`,
   $\ell_1$-norm equivalence, and reversal bound
   `quantileLoss τ (-x) ≤ quantileAsym τ * quantileLoss τ x`.
2. **Vector quantile loss (`PaperLib.Statistics.vecQuantileLoss`)**: finite-coordinate sum of
   scalar quantile losses with nonnegativity, positive-definiteness, subadditivity, positive
   homogeneity, $\ell_1$-equivalence, reversal bound, continuity, and measurability.
3. **Population quantile minimization**: pointwise difference identity
   `PaperLib.Statistics.quantileLoss_sub_sub_quantileLoss_sub`, integrability of shifted quantile
   losses under finite first moment, exact expectation decomposition, and optimality for any cutoff
   satisfying `μ.real {ω | Z ω < θ} ≤ τ ≤ μ.real {ω | Z ω ≤ θ}`, specializing to
   `μ.real {ω | Z ω ≤ θ} = τ` and the lower quantile `(μ.map Z).quantile τ`.
4. **Support subspaces and coordinate projections (`PaperLib.Statistics.coordSubspace`,
   `PaperLib.Statistics.coordProj`)**: linear idempotent projections, range and kernel
   complementarity, projection optimality and unique attainment under quantile loss, infimum
   identity, subset monotonicity, symmetric-difference decomposition, and Cauchy--Schwarz
   $\ell_2$ bounds.

## Main declarations

* `PaperLib.Statistics.quantileLoss`, `PaperLib.Statistics.quantileScale`,
  `PaperLib.Statistics.quantileAsym`, `PaperLib.Statistics.quantileLoss_eq_max`,
  `PaperLib.Statistics.quantileLoss_add_le`,
  `PaperLib.Statistics.one_sub_quantileScale_mul_abs_le_quantileLoss`,
  `PaperLib.Statistics.quantileLoss_le_quantileScale_mul_abs`,
  `PaperLib.Statistics.quantileLoss_neg_le`.
* `PaperLib.Statistics.vecQuantileLoss`, `PaperLib.Statistics.vecQuantileLoss_add_le`,
  `PaperLib.Statistics.vecQuantileLoss_neg_le`.
* `PaperLib.Statistics.quantileLoss_sub_sub_quantileLoss_sub`,
  `PaperLib.Statistics.integrable_quantileLoss_sub`,
  `PaperLib.Statistics.integral_quantileLoss_sub_sub_quantileLoss_sub`,
  `PaperLib.Statistics.integral_quantileLoss_sub_le`,
  `PaperLib.Statistics.integral_quantileLoss_sub_le_of_measureReal_le_eq`,
  `PaperLib.Statistics.integral_quantileLoss_sub_quantile_le`.
* `PaperLib.Statistics.coordSubspace`, `PaperLib.Statistics.coordProj`,
  `PaperLib.Statistics.vecQuantileLoss_sub_coordProj_le`,
  `PaperLib.Statistics.vecQuantileLoss_sub_coordProj_eq_iff`,
  `PaperLib.Statistics.sInf_vecQuantileLoss_sub_coordSubspace`,
  `PaperLib.Statistics.vecQuantileLoss_coordProj_mono`,
  `PaperLib.Statistics.vecQuantileLoss_coordProj_compl_sub`,
  `PaperLib.Statistics.vecQuantileLoss_coordProj_le_mul_sqrt_sum_sq`.
* `PaperLib.Statistics.quantileLoss_quarter_asymmetry`.

## References

* R. Koenker and G. Bassett, "Regression Quantiles", *Econometrica* **46** (1978), no. 1, 33--50,
  doi:10.2307/1913643.
* R. Koenker, *Quantile Regression*, Econometric Society Monographs **38**, Cambridge University
  Press, Cambridge (2005), doi:10.1017/cbo9780511754098.
* Eduard Belitser, Paulo Serra, Alexandra Vegelien, *Robust oracle estimation and uncertainty
  quantification for possibly sparse quantiles*, arXiv:2211.10279 (2022) (source licensed under
  CC BY 4.0).
-/

namespace PaperLib.Statistics

public section

open Filter MeasureTheory ProbabilityTheory Set

/-! ### 1. Scalar quantile loss and asymmetry constants -/

section ScalarQuantileLoss

/-- The scalar quantile (check or pinball) loss at level `τ : ℝ` evaluated at `x : ℝ`, given by
`x * (τ - 1_{x ≤ 0})`. -/
noncomputable def quantileLoss (τ x : ℝ) : ℝ :=
  x * (τ - if x ≤ 0 then 1 else 0)

/-- Definitional unfolding lemma for `PaperLib.Statistics.quantileLoss`. -/
theorem quantileLoss_def (τ x : ℝ) :
    quantileLoss τ x = x * (τ - if x ≤ 0 then 1 else 0) := by rfl

/-- At `x = 0`, the scalar quantile loss vanishes for every level `τ : ℝ`. -/
@[simp, grind =]
theorem quantileLoss_zero (τ : ℝ) : quantileLoss τ 0 = 0 := by rw [quantileLoss_def, zero_mul]

/-- On the positive half-line `0 < x`, `quantileLoss τ x = τ * x`. -/
theorem quantileLoss_of_pos (τ : ℝ) {x : ℝ} (hx : 0 < x) : quantileLoss τ x = τ * x := by
  rw [quantileLoss_def, ite_eq_right (not_le.mpr hx), sub_zero, mul_comm]

/-- On the nonpositive half-line `x ≤ 0`, `quantileLoss τ x = (τ - 1) * x`. -/
theorem quantileLoss_of_nonpos (τ : ℝ) {x : ℝ} (hx : x ≤ 0) : quantileLoss τ x = (τ - 1) * x := by
  rw [quantileLoss_def, ite_eq_left hx, mul_comm]

/-- Pointwise variational identity `quantileLoss τ x = max (τ * x) ((τ - 1) * x)`. -/
theorem quantileLoss_eq_max (τ x : ℝ) :
    quantileLoss τ x = max (τ * x) ((τ - 1) * x) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [quantileLoss_of_nonpos τ hx, max_eq_right (by nlinarith)]
  · rw [quantileLoss_of_pos τ hx, max_eq_left (by nlinarith)]

/-- At level `τ = 1 / 2`, the scalar quantile loss reduces to half the absolute value. -/
theorem quantileLoss_half (x : ℝ) : quantileLoss (1 / 2) x = |x| / 2 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [quantileLoss_of_nonpos _ hx, abs_of_nonpos hx]
    ring
  · rw [quantileLoss_of_pos _ hx, abs_of_pos hx]
    ring

/-- For `τ ∈ [0, 1]`, the scalar quantile loss is everywhere nonnegative. -/
theorem quantileLoss_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (x : ℝ) :
    0 ≤ quantileLoss τ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [quantileLoss_of_nonpos τ hx]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) hx
  · rw [quantileLoss_of_pos τ hx]
    exact mul_nonneg h0 hx.le

/-- For `τ ∈ (0, 1)` and `x ≠ 0`, the scalar quantile loss is strictly positive. -/
theorem quantileLoss_pos_of_ne_zero {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {x : ℝ} (hx : x ≠ 0) :
    0 < quantileLoss τ x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [quantileLoss_of_nonpos τ hlt.le]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) hlt
  · rw [quantileLoss_of_pos τ hgt]
    exact mul_pos h0 hgt

/-- For `τ ∈ (0, 1)`, the scalar quantile loss vanishes if and only if its argument is `0`. -/
@[simp]
theorem quantileLoss_eq_zero_iff {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (x : ℝ) :
    quantileLoss τ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ quantileLoss_zero τ⟩
  by_contra hne
  exact (quantileLoss_pos_of_ne_zero h0 h1 hne).ne' hx

/-- Subadditivity (triangle inequality) of the scalar quantile loss for any `τ : ℝ`. -/
theorem quantileLoss_add_le (τ x y : ℝ) :
    quantileLoss τ (x + y) ≤ quantileLoss τ x + quantileLoss τ y := by
  rw [quantileLoss_eq_max, quantileLoss_eq_max, quantileLoss_eq_max]
  refine max_le ?_ ?_
  · calc
      τ * (x + y) = τ * x + τ * y := by ring
      _ ≤ max (τ * x) ((τ - 1) * x) + max (τ * y) ((τ - 1) * y) :=
        add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc
      (τ - 1) * (x + y) = (τ - 1) * x + (τ - 1) * y := by ring
      _ ≤ max (τ * x) ((τ - 1) * x) + max (τ * y) ((τ - 1) * y) :=
        add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Reverse triangle inequality for the scalar quantile loss. -/
theorem quantileLoss_sub_ge (τ x y : ℝ) :
    quantileLoss τ x - quantileLoss τ y ≤ quantileLoss τ (x - y) := by
  have h := quantileLoss_add_le τ (x - y) y
  rw [sub_add_cancel] at h
  linarith

/-- Positive homogeneity of the scalar quantile loss under nonnegative scaling. -/
theorem quantileLoss_mul_nonneg (τ : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    quantileLoss τ (c * x) = c * quantileLoss τ x := by
  rw [quantileLoss_eq_max, quantileLoss_eq_max, mul_max_of_nonneg _ _ hc]
  congr 1 <;> ring

/-- The scalar quantile loss `x ↦ quantileLoss τ x` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_quantileLoss (τ : ℝ) : Continuous (quantileLoss τ) := by
  rw [show quantileLoss τ = fun x ↦ max (τ * x) ((τ - 1) * x) from
    funext (quantileLoss_eq_max τ)]
  exact (continuous_const.mul continuous_id).max (continuous_const.mul continuous_id)

/-- The scalar quantile loss `x ↦ quantileLoss τ x` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_quantileLoss (τ : ℝ) : Measurable (quantileLoss τ) :=
  (continuous_quantileLoss τ).measurable

/-- The upper scale constant `c_τ = max τ (1 - τ)` comparing the quantile loss to `|·|`. -/
noncomputable def quantileScale (τ : ℝ) : ℝ := max τ (1 - τ)

/-- Definitional unfolding lemma for `PaperLib.Statistics.quantileScale`. -/
theorem quantileScale_def (τ : ℝ) : quantileScale τ = max τ (1 - τ) := by
  rfl

/-- The asymmetry ratio `C_τ = max ((1 - τ) / τ) (τ / (1 - τ))` governing sign reversal. -/
noncomputable def quantileAsym (τ : ℝ) : ℝ := max ((1 - τ) / τ) (τ / (1 - τ))

/-- Definitional unfolding lemma for `PaperLib.Statistics.quantileAsym`. -/
theorem quantileAsym_def (τ : ℝ) :
    quantileAsym τ = max ((1 - τ) / τ) (τ / (1 - τ)) := by
  rfl

/-- For every `τ : ℝ`, `1 / 2 ≤ quantileScale τ`. -/
theorem half_le_quantileScale (τ : ℝ) : (1 / 2 : ℝ) ≤ quantileScale τ := by
  rw [quantileScale_def]
  rcases le_total τ (1 - τ) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- For every `τ : ℝ`, `0 < quantileScale τ`. -/
theorem quantileScale_pos (τ : ℝ) : 0 < quantileScale τ :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_quantileScale τ)

/-- For `τ ∈ (0, 1)`, `quantileScale τ < 1`. -/
theorem quantileScale_lt_one {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : quantileScale τ < 1 := by
  rw [quantileScale_def]
  exact max_lt h1 (by linarith)

/-- For `τ ∈ (0, 1)`, `0 < 1 - quantileScale τ`. -/
theorem one_sub_quantileScale_pos {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    0 < 1 - quantileScale τ :=
  sub_pos.mpr (quantileScale_lt_one h0 h1)

/-- Exact identity `1 - quantileScale τ = min τ (1 - τ)`. -/
theorem one_sub_quantileScale_eq_min (τ : ℝ) :
    1 - quantileScale τ = min τ (1 - τ) := by
  rw [quantileScale_def]
  rcases le_total τ (1 - τ) with h | h
  · rw [max_eq_right h, min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]

/-- For `τ ∈ (0, 1)`, the asymmetry ratio satisfies `quantileAsym τ = c_τ / (1 - c_τ)`. -/
theorem quantileAsym_eq_div {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    quantileAsym τ = quantileScale τ / (1 - quantileScale τ) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr h1
  rw [quantileAsym_def, quantileScale_def]
  rcases le_total τ (1 - τ) with h | h
  · have hle : τ / (1 - τ) ≤ (1 - τ) / τ := by
      rw [div_le_div_iff₀ h1τ h0]
      nlinarith
    rw [max_eq_left hle, max_eq_right h]
    ring_nf
  · have hle : (1 - τ) / τ ≤ τ / (1 - τ) := by
      rw [div_le_div_iff₀ h0 h1τ]
      nlinarith
    rw [max_eq_right hle, max_eq_left h]

/-- For `τ ∈ (0, 1)`, `1 ≤ quantileAsym τ`. -/
theorem one_le_quantileAsym {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : 1 ≤ quantileAsym τ := by
  rw [quantileAsym_eq_div h0 h1, one_le_div (one_sub_quantileScale_pos h0 h1)]
  linarith [half_le_quantileScale τ]

/-- For `τ ∈ (0, 1)`, `0 < quantileAsym τ`. -/
theorem quantileAsym_pos {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : 0 < quantileAsym τ :=
  zero_lt_one.trans_le (one_le_quantileAsym h0 h1)

/-- Lower $\ell_1$-comparison bound: `(1 - quantileScale τ) * |x| ≤ quantileLoss τ x`. -/
theorem one_sub_quantileScale_mul_abs_le_quantileLoss (τ x : ℝ) :
    (1 - quantileScale τ) * |x| ≤ quantileLoss τ x := by
  rw [one_sub_quantileScale_eq_min]
  rcases le_or_gt x 0 with hx | hx
  · rw [quantileLoss_of_nonpos τ hx, abs_of_nonpos hx]
    have hmin : min τ (1 - τ) ≤ 1 - τ := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hmin (neg_nonneg.mpr hx)
    linarith
  · rw [quantileLoss_of_pos τ hx, abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le

/-- Upper $\ell_1$-comparison bound: `quantileLoss τ x ≤ quantileScale τ * |x|`. -/
theorem quantileLoss_le_quantileScale_mul_abs (τ x : ℝ) :
    quantileLoss τ x ≤ quantileScale τ * |x| := by
  rw [quantileScale_def]
  rcases le_or_gt x 0 with hx | hx
  · rw [quantileLoss_of_nonpos τ hx, abs_of_nonpos hx]
    have hmax : 1 - τ ≤ max τ (1 - τ) := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hmax (neg_nonneg.mpr hx)
    linarith
  · rw [quantileLoss_of_pos τ hx, abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le

/-- Absolute value bound `|quantileLoss τ x| ≤ quantileScale τ * |x|` valid for all `τ, x : ℝ`. -/
theorem abs_quantileLoss_le (τ x : ℝ) :
    |quantileLoss τ x| ≤ quantileScale τ * |x| := by
  rw [quantileScale_def]
  rcases le_or_gt x 0 with hx | hx
  · rw [quantileLoss_of_nonpos τ hx, abs_mul, abs_of_nonpos hx]
    have h1τ : |τ - 1| ≤ max τ (1 - τ) := by
      rw [abs_sub_comm, abs_le]
      constructor
      · linarith [le_max_left τ (1 - τ)]
      · exact le_max_right τ (1 - τ)
    exact mul_le_mul_of_nonneg_right h1τ (neg_nonneg.mpr hx)
  · rw [quantileLoss_of_pos τ hx, abs_mul, abs_of_pos hx]
    have hτ : |τ| ≤ max τ (1 - τ) := by
      rw [abs_le]
      constructor
      · linarith [le_max_right τ (1 - τ)]
      · exact le_max_left τ (1 - τ)
    exact mul_le_mul_of_nonneg_right hτ hx.le

/-- Scalar sign-reversal bound: for `τ ∈ (0, 1)`,
`quantileLoss τ (-x) ≤ quantileAsym τ * quantileLoss τ x`. -/
theorem quantileLoss_neg_le {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (x : ℝ) :
    quantileLoss τ (-x) ≤ quantileAsym τ * quantileLoss τ x := by
  have hpos : 0 < 1 - quantileScale τ := one_sub_quantileScale_pos h0 h1
  calc
    quantileLoss τ (-x) ≤ quantileScale τ * |-x| :=
      quantileLoss_le_quantileScale_mul_abs τ (-x)
    _ = quantileScale τ * |x| := by rw [abs_neg]
    _ = (quantileScale τ / (1 - quantileScale τ)) * ((1 - quantileScale τ) * |x|) := by
      field_simp [hpos.ne']
    _ ≤ quantileAsym τ * quantileLoss τ x := by
      rw [← quantileAsym_eq_div h0 h1]
      exact mul_le_mul_of_nonneg_left (one_sub_quantileScale_mul_abs_le_quantileLoss τ x)
        (quantileAsym_pos h0 h1).le

end ScalarQuantileLoss

/-! ### 2. Vector quantile loss on finite index types -/

section VectorQuantileLoss

variable {ι : Type*} [Fintype ι]

/-- The vector quantile loss `ρ_{τ,ι}(x) = ∑ i, quantileLoss τ (x i)` for `x : ι → ℝ`. -/
noncomputable def vecQuantileLoss (τ : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, quantileLoss τ (x i)

/-- Definitional unfolding lemma for `PaperLib.Statistics.vecQuantileLoss`. -/
theorem vecQuantileLoss_def (τ : ℝ) (x : ι → ℝ) :
    vecQuantileLoss τ x = ∑ i : ι, quantileLoss τ (x i) := by
  rfl

/-- The vector quantile loss vanishes at the zero vector. -/
@[simp, grind =]
theorem vecQuantileLoss_zero (τ : ℝ) : vecQuantileLoss τ (0 : ι → ℝ) = 0 := by
  simp [vecQuantileLoss_def]

/-- At level `τ = 1 / 2`, the vector quantile loss is half the $\ell_1$-norm. -/
theorem vecQuantileLoss_half (x : ι → ℝ) :
    vecQuantileLoss (1 / 2) x = (1 / 2 : ℝ) * ∑ i : ι, |x i| := by
  simp_rw [vecQuantileLoss_def, quantileLoss_half, div_eq_inv_mul, ← Finset.mul_sum]
  norm_num

/-- For `τ ∈ [0, 1]`, the vector quantile loss is nonnegative. -/
theorem vecQuantileLoss_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (x : ι → ℝ) :
    0 ≤ vecQuantileLoss τ x :=
  Finset.sum_nonneg fun i _ ↦ quantileLoss_nonneg h0 h1 (x i)

/-- For `τ ∈ (0, 1)` and `x ≠ 0`, the vector quantile loss is strictly positive. -/
theorem vecQuantileLoss_pos_of_ne_zero {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {x : ι → ℝ}
    (hx : x ≠ 0) : 0 < vecQuantileLoss τ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ ↦ quantileLoss_nonneg h0.le h1.le (x j))
    ⟨i, Finset.mem_univ i, quantileLoss_pos_of_ne_zero h0 h1 hi⟩

/-- For `τ ∈ (0, 1)`, `vecQuantileLoss τ x = 0` if and only if `x = 0`. -/
@[simp]
theorem vecQuantileLoss_eq_zero_iff {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (x : ι → ℝ) :
    vecQuantileLoss τ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ vecQuantileLoss_zero τ⟩
  by_contra hne
  exact (vecQuantileLoss_pos_of_ne_zero h0 h1 hne).ne' hx

/-- Separation positivity: for `τ ∈ (0, 1)` and `x ≠ y`, `0 < vecQuantileLoss τ (x - y)`. -/
theorem vecQuantileLoss_sub_pos_of_ne {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {x y : ι → ℝ}
    (hxy : x ≠ y) : 0 < vecQuantileLoss τ (x - y) :=
  vecQuantileLoss_pos_of_ne_zero h0 h1 (sub_ne_zero.mpr hxy)

/-- Subadditivity (triangle inequality) of the vector quantile loss. -/
theorem vecQuantileLoss_add_le (τ : ℝ) (x y : ι → ℝ) :
    vecQuantileLoss τ (x + y) ≤ vecQuantileLoss τ x + vecQuantileLoss τ y := by
  simp_rw [vecQuantileLoss_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ quantileLoss_add_le τ (x i) (y i)

/-- Reverse triangle inequality for the vector quantile loss. -/
theorem vecQuantileLoss_sub_ge (τ : ℝ) (x y : ι → ℝ) :
    vecQuantileLoss τ x - vecQuantileLoss τ y ≤ vecQuantileLoss τ (x - y) := by
  have h := vecQuantileLoss_add_le τ (x - y) y
  rw [sub_add_cancel] at h
  linarith

/-- Positive homogeneity of the vector quantile loss under nonnegative scalar multiplication. -/
theorem vecQuantileLoss_smul_nonneg (τ : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ι → ℝ) :
    vecQuantileLoss τ (c • x) = c * vecQuantileLoss τ x := by
  simp_rw [vecQuantileLoss_def, Pi.smul_apply, smul_eq_mul, quantileLoss_mul_nonneg τ hc,
    Finset.mul_sum]

/-- Lower $\ell_1$-equivalence bound for the vector quantile loss. -/
theorem one_sub_quantileScale_mul_sum_abs_le_vecQuantileLoss (τ : ℝ) (x : ι → ℝ) :
    (1 - quantileScale τ) * ∑ i : ι, |x i| ≤ vecQuantileLoss τ x := by
  rw [vecQuantileLoss_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ one_sub_quantileScale_mul_abs_le_quantileLoss τ (x i)

/-- Upper $\ell_1$-equivalence bound for the vector quantile loss. -/
theorem vecQuantileLoss_le_quantileScale_mul_sum_abs (τ : ℝ) (x : ι → ℝ) :
    vecQuantileLoss τ x ≤ quantileScale τ * ∑ i : ι, |x i| := by
  rw [vecQuantileLoss_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ quantileLoss_le_quantileScale_mul_abs τ (x i)

/-- Vector sign-reversal inequality: for `τ ∈ (0, 1)`,
`vecQuantileLoss τ (-x) ≤ quantileAsym τ * vecQuantileLoss τ x`. -/
theorem vecQuantileLoss_neg_le {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (x : ι → ℝ) :
    vecQuantileLoss τ (-x) ≤ quantileAsym τ * vecQuantileLoss τ x := by
  rw [vecQuantileLoss_def, vecQuantileLoss_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ quantileLoss_neg_le h0 h1 (x i)

/-- Continuity of `x ↦ vecQuantileLoss τ x` on `ι → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_vecQuantileLoss (τ : ℝ) :
    Continuous (vecQuantileLoss (ι := ι) τ) := by
  rw [show vecQuantileLoss (ι := ι) τ = fun x ↦ ∑ i : ι, quantileLoss τ (x i) from
    funext (vecQuantileLoss_def τ)]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_quantileLoss τ).comp (continuous_apply i)

/-- Measurability of `x ↦ vecQuantileLoss τ x` on `ι → ℝ`. -/
@[fun_prop]
theorem measurable_vecQuantileLoss (τ : ℝ) :
    Measurable (vecQuantileLoss (ι := ι) τ) :=
  Finset.measurable_sum _ fun i _ ↦ (measurable_quantileLoss τ).comp (measurable_pi_apply i)

end VectorQuantileLoss

/-! ### 3. Population quantile minimization characterization -/

section PopulationQuantileCharacterization

/-- Pointwise difference identity for shifted quantile losses (`Knight's identity`):
`quantileLoss τ (z - ϑ) - quantileLoss τ (z - θ)` decomposes into the linear slope term
`(ϑ - θ) * (1_{z ≤ θ} - τ)` plus two nonnegative boundary excess terms. -/
theorem quantileLoss_sub_sub_quantileLoss_sub (τ z θ ϑ : ℝ) :
    quantileLoss τ (z - ϑ) - quantileLoss τ (z - θ) =
      (ϑ - θ) * ((Set.Iic θ).indicator (fun _ ↦ (1 : ℝ)) z - τ) +
        (Set.Ioc θ ϑ).indicator (fun y ↦ ϑ - y) z +
        (Set.Ioc ϑ θ).indicator (fun y ↦ y - ϑ) z := by
  rcases le_or_gt θ ϑ with hθϑ | hϑθ
  · rw [Set.Ioc_eq_empty (not_lt.mpr hθϑ), Set.indicator_empty, add_zero]
    rcases le_or_gt z θ with hzθ | hzθ
    · rw [quantileLoss_of_nonpos τ (sub_nonpos.mpr (hzθ.trans hθϑ)),
        quantileLoss_of_nonpos τ (sub_nonpos.mpr hzθ),
        Set.indicator_of_mem (s := Set.Iic θ) hzθ,
        Set.indicator_of_notMem (s := Set.Ioc θ ϑ) fun h ↦ h.1.not_ge hzθ]
      ring
    · rcases le_or_gt z ϑ with hzϑ | hzϑ
      · rw [quantileLoss_of_nonpos τ (sub_nonpos.mpr hzϑ),
          quantileLoss_of_pos τ (sub_pos.mpr hzθ),
          Set.indicator_of_notMem (s := Set.Iic θ) (not_le.mpr hzθ),
          Set.indicator_of_mem (s := Set.Ioc θ ϑ) ⟨hzθ, hzϑ⟩]
        ring
      · rw [quantileLoss_of_pos τ (sub_pos.mpr hzϑ), quantileLoss_of_pos τ (sub_pos.mpr hzθ),
          Set.indicator_of_notMem (s := Set.Iic θ) (not_le.mpr (hθϑ.trans_lt hzϑ)),
          Set.indicator_of_notMem (s := Set.Ioc θ ϑ) fun h ↦ h.2.not_gt hzϑ]
        ring
  · rw [Set.Ioc_eq_empty (not_lt.mpr hϑθ.le), Set.indicator_empty, add_zero]
    rcases le_or_gt z ϑ with hzϑ | hzϑ
    · rw [quantileLoss_of_nonpos τ (sub_nonpos.mpr hzϑ),
        quantileLoss_of_nonpos τ (sub_nonpos.mpr (hzϑ.trans hϑθ.le)),
        Set.indicator_of_mem (s := Set.Iic θ) (hzϑ.trans hϑθ.le),
        Set.indicator_of_notMem (s := Set.Ioc ϑ θ) fun h ↦ h.1.not_ge hzϑ]
      ring
    · rcases le_or_gt z θ with hzθ | hzθ
      · rw [quantileLoss_of_pos τ (sub_pos.mpr hzϑ),
          quantileLoss_of_nonpos τ (sub_nonpos.mpr hzθ),
          Set.indicator_of_mem (s := Set.Iic θ) hzθ,
          Set.indicator_of_mem (s := Set.Ioc ϑ θ) ⟨hzϑ, hzθ⟩]
        ring
      · rw [quantileLoss_of_pos τ (sub_pos.mpr hzϑ), quantileLoss_of_pos τ (sub_pos.mpr hzθ),
          Set.indicator_of_notMem (s := Set.Iic θ) (not_le.mpr hzθ),
          Set.indicator_of_notMem (s := Set.Ioc ϑ θ) fun h ↦ h.2.not_gt hzθ]
        ring

private lemma quantileLoss_sub_sub_quantileLoss_sub_lt (τ z : ℝ) {θ ϑ : ℝ} (hϑθ : ϑ < θ) :
    quantileLoss τ (z - ϑ) - quantileLoss τ (z - θ) =
      (ϑ - θ) * ((Set.Iio θ).indicator (fun _ ↦ (1 : ℝ)) z - τ) +
        (Set.Ioo ϑ θ).indicator (fun y ↦ y - ϑ) z := by
  have hbase := quantileLoss_sub_sub_quantileLoss_sub τ z θ ϑ
  rw [Set.Ioc_eq_empty (not_lt.mpr hϑθ.le), Set.indicator_empty, add_zero] at hbase
  rw [hbase]
  rcases lt_trichotomy z θ with hlt | rfl | hgt
  · rw [Set.indicator_of_mem (s := Set.Iic θ) hlt.le,
      Set.indicator_of_mem (s := Set.Iio θ) hlt]
    by_cases hz : ϑ < z
    · rw [Set.indicator_of_mem (s := Set.Ioc ϑ θ) ⟨hz, hlt.le⟩,
        Set.indicator_of_mem (s := Set.Ioo ϑ θ) ⟨hz, hlt⟩]
    · rw [Set.indicator_of_notMem (s := Set.Ioc ϑ θ) (fun h ↦ hz h.1),
        Set.indicator_of_notMem (s := Set.Ioo ϑ θ) (fun h ↦ hz h.1)]
  · simp [hϑθ]
    ring
  · rw [Set.indicator_of_notMem (s := Set.Iic θ) (not_le.mpr hgt),
      Set.indicator_of_notMem (s := Set.Ioc ϑ θ) (fun h ↦ h.2.not_gt hgt),
      Set.indicator_of_notMem (s := Set.Iio θ) (not_lt.mpr hgt.le),
      Set.indicator_of_notMem (s := Set.Ioo ϑ θ) (fun h ↦ h.2.not_gt hgt)]

/-- On any finite measure space, shifting an integrable real random variable by `θ` and applying
`quantileLoss τ` yields an integrable random variable. -/
theorem integrable_quantileLoss_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) (τ θ : ℝ) :
    Integrable (fun ω ↦ quantileLoss τ (Z ω - θ)) μ := by
  have hcont : Continuous (fun z ↦ quantileLoss τ (z - θ)) :=
    (continuous_quantileLoss τ).comp (continuous_id.sub continuous_const)
  have hmeas : AEStronglyMeasurable (fun ω ↦ quantileLoss τ (Z ω - θ)) μ :=
    hcont.comp_aestronglyMeasurable hZ.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ quantileScale τ * |Z ω - θ|) μ :=
    (hZ.sub (integrable_const θ)).abs.const_mul (quantileScale τ)
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_quantileLoss_le τ (Z ω - θ)

private lemma integrable_indicator_const_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    Integrable (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) (Z ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) (Z ω)) μ :=
    ((measurable_const.indicator hs).comp_aemeasurable hZ).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 (ae_of_all _ fun ω ↦ ?_)
  by_cases h : Z ω ∈ s <;> simp [h]

private lemma integral_indicator_const_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) (Z ω) ∂μ = μ.real {ω | Z ω ∈ s} := by
  let Z' : Ω → ℝ := hZ.mk Z
  have hZ'_ae : Z =ᵐ[μ] Z' := hZ.ae_eq_mk
  have hZ'_meas : Measurable Z' := hZ.measurable_mk
  have h_eq :
      (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) (Z ω)) =ᵐ[μ]
        (Z' ⁻¹' s).indicator (1 : Ω → ℝ) :=
    hZ'_ae.mono fun ω hω ↦ by by_cases h : Z' ω ∈ s <;> simp [hω, h]
  have hs_ae : ({ω | Z ω ∈ s} : Set Ω) =ᵐ[μ] Z' ⁻¹' s :=
    hZ'_ae.mono fun ω hω ↦ by simp [hω]
  rw [integral_congr_ae h_eq, integral_indicator_one (hZ'_meas hs), measureReal_congr hs_ae]

private lemma integrable_indicator_interval_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {a b : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hs_sub : s ⊆ Set.Icc a b) (f : ℝ → ℝ)
    (hf_meas : Measurable f) (hf_bound : ∀ y ∈ Set.Icc a b, |f y| ≤ b - a) :
    Integrable (fun ω ↦ s.indicator f (Z ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ s.indicator f (Z ω)) μ :=
    ((hf_meas.indicator hs).comp_aemeasurable hZ).aestronglyMeasurable
  refine Integrable.of_bound hmeas (max (b - a) 0) (ae_of_all _ fun ω ↦ ?_)
  by_cases h : Z ω ∈ s
  · rw [Set.indicator_of_mem h, Real.norm_eq_abs]
    exact (hf_bound _ (hs_sub h)).trans (le_max_left _ _)
  · simp [h]

/-- Expectation form of Knight's identity for any integrable real random variable `Z` on a
probability space. -/
theorem integral_quantileLoss_sub_sub_quantileLoss_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) (τ θ ϑ : ℝ) :
    ∫ ω, (quantileLoss τ (Z ω - ϑ) - quantileLoss τ (Z ω - θ)) ∂μ =
      (ϑ - θ) * (μ.real {ω | Z ω ≤ θ} - τ) +
        ∫ ω, (Set.Ioc θ ϑ).indicator (fun y ↦ ϑ - y) (Z ω) ∂μ +
        ∫ ω, (Set.Ioc ϑ θ).indicator (fun y ↦ y - ϑ) (Z ω) ∂μ := by
  have hZm : AEMeasurable Z μ := hZ.aestronglyMeasurable.aemeasurable
  let f1 : Ω → ℝ := fun ω ↦ (ϑ - θ) * ((Set.Iic θ).indicator (fun _ ↦ (1 : ℝ)) (Z ω) - τ)
  let f2 : Ω → ℝ := fun ω ↦ (Set.Ioc θ ϑ).indicator (fun y ↦ ϑ - y) (Z ω)
  let f3 : Ω → ℝ := fun ω ↦ (Set.Ioc ϑ θ).indicator (fun y ↦ y - ϑ) (Z ω)
  have h1_int : Integrable f1 μ :=
    ((integrable_indicator_const_comp hZm measurableSet_Iic).sub (integrable_const τ)).const_mul _
  have h2_int : Integrable f2 μ :=
    integrable_indicator_interval_diff hZm measurableSet_Ioc Set.Ioc_subset_Icc_self
      (fun y ↦ ϑ - y) (measurable_const.sub measurable_id) fun y hy ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      linarith [hy.1]
  have h3_int : Integrable f3 μ :=
    integrable_indicator_interval_diff hZm measurableSet_Ioc Set.Ioc_subset_Icc_self
      (fun y ↦ y - ϑ) (measurable_id.sub measurable_const) fun y hy ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith [hy.2]
  have hpw : (fun ω ↦ quantileLoss τ (Z ω - ϑ) - quantileLoss τ (Z ω - θ)) =
      fun ω ↦ (f1 ω + f2 ω) + f3 ω :=
    funext fun ω ↦ quantileLoss_sub_sub_quantileLoss_sub τ (Z ω) θ ϑ
  have hint123 := integral_add (h1_int.add h2_int) h3_int
  have hint12 := integral_add h1_int h2_int
  simp only [Pi.add_apply] at hint123 hint12
  rw [hpw, hint123, hint12]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_sub (integrable_indicator_const_comp hZm measurableSet_Iic)
      (integrable_const τ),
    integral_indicator_const_comp hZm measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    one_mul]
  simp only [Set.mem_Iic]

/-- Population quantile minimization characterization: any threshold `θ : ℝ` satisfying
`μ.real {ω | Z ω < θ} ≤ τ ≤ μ.real {ω | Z ω ≤ θ}` minimizes
`ϑ ↦ ∫ ω, quantileLoss τ (Z ω - ϑ) ∂μ` over `ℝ`. -/
theorem integral_quantileLoss_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) {τ θ : ℝ}
    (hleft : μ.real {ω | Z ω < θ} ≤ τ) (hright : τ ≤ μ.real {ω | Z ω ≤ θ}) (ϑ : ℝ) :
    ∫ ω, quantileLoss τ (Z ω - θ) ∂μ ≤ ∫ ω, quantileLoss τ (Z ω - ϑ) ∂μ := by
  have hθ := integrable_quantileLoss_sub hZ τ θ
  have hϑ := integrable_quantileLoss_sub hZ τ ϑ
  rw [← sub_nonneg, ← integral_sub hϑ hθ]
  rcases le_or_gt θ ϑ with hθϑ | hϑθ
  · rw [integral_quantileLoss_sub_sub_quantileLoss_sub hZ τ θ ϑ]
    have hIoc0 : Set.Ioc ϑ θ = ∅ := Set.Ioc_eq_empty (not_lt.mpr hθϑ)
    have hterm1 : 0 ≤ (ϑ - θ) * (μ.real {ω | Z ω ≤ θ} - τ) :=
      mul_nonneg (sub_nonneg.mpr hθϑ) (sub_nonneg.mpr hright)
    have hterm2 : 0 ≤ ∫ ω, (Set.Ioc θ ϑ).indicator (fun y ↦ ϑ - y) (Z ω) ∂μ := by
      refine integral_nonneg fun ω ↦ ?_
      by_cases h : Z ω ∈ Set.Ioc θ ϑ
      · simp [h, sub_nonneg.mpr h.2]
      · simp [h]
    simp only [hIoc0, Set.indicator_empty, integral_zero, add_zero]
    exact add_nonneg hterm1 hterm2
  · have hZm : AEMeasurable Z μ := hZ.aestronglyMeasurable.aemeasurable
    let g1 : Ω → ℝ := fun ω ↦ (ϑ - θ) * ((Set.Iio θ).indicator (fun _ ↦ (1 : ℝ)) (Z ω) - τ)
    let g2 : Ω → ℝ := fun ω ↦ (Set.Ioo ϑ θ).indicator (fun y ↦ y - ϑ) (Z ω)
    have h1_int : Integrable g1 μ :=
      ((integrable_indicator_const_comp hZm measurableSet_Iio).sub
        (integrable_const τ)).const_mul _
    have h2_int : Integrable g2 μ :=
      integrable_indicator_interval_diff hZm measurableSet_Ioo Set.Ioo_subset_Icc_self
        (fun y ↦ y - ϑ) (measurable_id.sub measurable_const) fun y hy ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
        linarith [hy.2]
    have hpw : (fun ω ↦ quantileLoss τ (Z ω - ϑ) - quantileLoss τ (Z ω - θ)) =
        fun ω ↦ g1 ω + g2 ω :=
      funext fun ω ↦ quantileLoss_sub_sub_quantileLoss_sub_lt τ (Z ω) hϑθ
    rw [hpw, integral_add h1_int h2_int]
    dsimp only [g1, g2]
    rw [integral_const_mul,
      integral_sub (integrable_indicator_const_comp hZm measurableSet_Iio) (integrable_const τ),
      integral_indicator_const_comp hZm measurableSet_Iio, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    simp only [Set.mem_Iio]
    have hterm1 : 0 ≤ (ϑ - θ) * (μ.real {ω | Z ω < θ} - τ) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hϑθ.le) (sub_nonpos.mpr hleft)
    have hterm2 : 0 ≤ ∫ ω, (Set.Ioo ϑ θ).indicator (fun y ↦ y - ϑ) (Z ω) ∂μ := by
      refine integral_nonneg fun ω ↦ ?_
      by_cases h : Z ω ∈ Set.Ioo ϑ θ
      · simp [h, sub_nonneg.mpr h.1.le]
      · simp [h]
    exact add_nonneg hterm1 hterm2

/-- Any exact `τ`-level point `θ` satisfying `μ.real {ω | Z ω ≤ θ} = τ` minimizes
`ϑ ↦ ∫ ω, quantileLoss τ (Z ω - ϑ) ∂μ` over `ℝ`. -/
theorem integral_quantileLoss_sub_le_of_measureReal_le_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) {τ θ : ℝ}
    (heq : μ.real {ω | Z ω ≤ θ} = τ) (ϑ : ℝ) :
    ∫ ω, quantileLoss τ (Z ω - θ) ∂μ ≤ ∫ ω, quantileLoss τ (Z ω - ϑ) ∂μ :=
  integral_quantileLoss_sub_le hZ
    ((measureReal_mono fun _ h ↦ Set.mem_ofPred_eq.mpr
      (le_of_lt (Set.mem_ofPred_eq.mp h))).trans_eq heq)
    heq.symm.le ϑ

/-- For `τ ∈ (0, 1)`, the lower `τ`-quantile `(μ.map Z).quantile τ` minimizes
`ϑ ↦ ∫ ω, quantileLoss τ (Z ω - ϑ) ∂μ` over `ℝ`. -/
theorem integral_quantileLoss_sub_quantile_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) {τ : ℝ}
    (h0 : 0 < τ) (h1 : τ < 1) (ϑ : ℝ) :
    ∫ ω, quantileLoss τ (Z ω - (μ.map Z).quantile τ) ∂μ ≤
      ∫ ω, quantileLoss τ (Z ω - ϑ) ∂μ := by
  have hZm : AEMeasurable Z μ := hZ.aestronglyMeasurable.aemeasurable
  have hleft : μ.real {ω | Z ω < (μ.map Z).quantile τ} ≤ τ := by
    have hq := Measure.measureReal_Iio_quantile_le (μ.map Z) h0
    rwa [map_measureReal_apply_of_aemeasurable hZm measurableSet_Iio] at hq
  have hright : τ ≤ μ.real {ω | Z ω ≤ (μ.map Z).quantile τ} := by
    have hq := Measure.le_cdf_quantile (μ.map Z) h1
    rwa [Measure.cdf_map μ Z hZm] at hq
  exact integral_quantileLoss_sub_le hZ hleft hright ϑ

end PopulationQuantileCharacterization

/-! ### 4. Support subspaces and coordinate projections -/

section CoordinateProjection

/-- The coordinate support subspace `L_I = {x : ι → ℝ | ∀ i ∉ I, x i = 0}` associated with a
finite coordinate subset `I : Finset ι`. -/
def coordSubspace {ι : Type*} (I : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {x : ι → ℝ | ∀ i, i ∉ I → x i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
  smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi]

/-- Definitional unfolding of the carrier of `PaperLib.Statistics.coordSubspace`. -/
theorem coordSubspace_def {ι : Type*} (I : Finset ι) :
    (coordSubspace I : Set (ι → ℝ)) = {x : ι → ℝ | ∀ i, i ∉ I → x i = 0} := by rfl

/-- Membership characterization for `PaperLib.Statistics.coordSubspace`. -/
@[grind =]
theorem mem_coordSubspace_iff {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    x ∈ coordSubspace I ↔ ∀ i, i ∉ I → x i = 0 := by rfl

/-- The linear coordinate projection `P_I : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)` retaining coordinates in `I`
and zeroing out coordinates outside `I`. -/
def coordProj {ι : Type*} [DecidableEq ι] (I : Finset ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := if i ∈ I then x i else 0
  map_add' x y := by ext i; by_cases hi : i ∈ I <;> simp [hi]
  map_smul' c x := by ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Definitional unfolding of `PaperLib.Statistics.coordProj`. -/
theorem coordProj_def {ι : Type*} [DecidableEq ι] (I : Finset ι) :
    ⇑(coordProj I) = fun x i ↦ if i ∈ I then x i else 0 := by rfl

/-- Coordinatewise evaluation of `PaperLib.Statistics.coordProj`. -/
@[simp, grind =]
theorem coordProj_apply {ι : Type*} [DecidableEq ι] (I : Finset ι) (x : ι → ℝ) (i : ι) :
    coordProj I x i = if i ∈ I then x i else 0 := by rfl

/-- On coordinates `i ∈ I`, `coordProj I x i = x i`. -/
theorem coordProj_apply_of_mem {ι : Type*} [DecidableEq ι] (I : Finset ι) (x : ι → ℝ)
    {i : ι} (hi : i ∈ I) : coordProj I x i = x i := by rw [coordProj_apply, ite_eq_left hi]

/-- On coordinates `i ∉ I`, `coordProj I x i = 0`. -/
theorem coordProj_apply_of_notMem {ι : Type*} [DecidableEq ι] (I : Finset ι) (x : ι → ℝ)
    {i : ι} (hi : i ∉ I) : coordProj I x i = 0 := by rw [coordProj_apply, ite_eq_right hi]

/-- The image of `coordProj I` lies in `coordSubspace I`. -/
theorem coordProj_mem_coordSubspace {ι : Type*} [DecidableEq ι] (I : Finset ι) (x : ι → ℝ) :
    coordProj I x ∈ coordSubspace I := fun _ hi ↦ coordProj_apply_of_notMem I x hi

/-- Vectors in `coordSubspace I` are fixed by `coordProj I`. -/
theorem coordProj_eq_self_of_mem {ι : Type*} [DecidableEq ι] {I : Finset ι} {x : ι → ℝ}
    (hx : x ∈ coordSubspace I) : coordProj I x = x := by
  ext i
  by_cases hi : i ∈ I
  · exact coordProj_apply_of_mem I x hi
  · rw [coordProj_apply_of_notMem I x hi, hx i hi]

/-- Idempotence of the coordinate projection `coordProj I`. -/
@[simp, grind =]
theorem coordProj_idempotent {ι : Type*} [DecidableEq ι] (I : Finset ι) (x : ι → ℝ) :
    coordProj I (coordProj I x) = coordProj I x :=
  coordProj_eq_self_of_mem (coordProj_mem_coordSubspace I x)

/-- Projecting onto the empty index set yields `0`. -/
@[simp, grind =]
theorem coordProj_empty {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    coordProj (∅ : Finset ι) x = 0 := by ext i; simp

/-- Projecting onto `Finset.univ` is the identity map. -/
@[simp, grind =]
theorem coordProj_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    coordProj (Finset.univ : Finset ι) x = x := by ext i; simp

/-- Residual identity `x - coordProj I x = coordProj Iᶜ x`. -/
theorem sub_coordProj_eq_coordProj_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (x : ι → ℝ) : x - coordProj I x = coordProj Iᶜ x := by
  ext i
  by_cases hi : i ∈ I <;> simp [hi]

/-- Vector quantile loss of `coordProj I x` sums `quantileLoss τ (x i)` over `i ∈ I`. -/
theorem vecQuantileLoss_coordProj {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ)
    (I : Finset ι) (x : ι → ℝ) :
    vecQuantileLoss τ (coordProj I x) = ∑ i ∈ I, quantileLoss τ (x i) := by
  rw [vecQuantileLoss_def]
  have h : ∀ i : ι, quantileLoss τ (coordProj I x i) =
      if i ∈ I then quantileLoss τ (x i) else 0 := fun i ↦ by
    by_cases hi : i ∈ I <;> simp [hi]
  simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]

/-- Residual quantile loss formula `vecQuantileLoss τ (x - coordProj I x) = ∑ i ∈ Iᶜ, ...`. -/
theorem vecQuantileLoss_sub_coordProj_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ)
    (I : Finset ι) (x : ι → ℝ) :
    vecQuantileLoss τ (x - coordProj I x) = ∑ i ∈ Iᶜ, quantileLoss τ (x i) := by
  rw [sub_coordProj_eq_coordProj_compl, vecQuantileLoss_coordProj]

private lemma vecQuantileLoss_sub_eq_sum_add {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ)
    {I : Finset ι} (x : ι → ℝ) {y : ι → ℝ} (hy : y ∈ coordSubspace I) :
    vecQuantileLoss τ (x - y) =
      ∑ i ∈ I, quantileLoss τ (x i - y i) + vecQuantileLoss τ (x - coordProj I x) := by
  rw [vecQuantileLoss_def]
  simp_rw [Pi.sub_apply]
  rw [← Finset.sum_add_sum_compl I (fun i ↦ quantileLoss τ (x i - y i)),
    vecQuantileLoss_sub_coordProj_eq]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_compl] at hi
  rw [hy i hi, sub_zero]

/-- For `τ ∈ [0, 1]`, `coordProj I x` minimizes `y ↦ vecQuantileLoss τ (x - y)` over
`coordSubspace I`. -/
theorem vecQuantileLoss_sub_coordProj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {I : Finset ι} (x : ι → ℝ) {y : ι → ℝ}
    (hy : y ∈ coordSubspace I) :
    vecQuantileLoss τ (x - coordProj I x) ≤ vecQuantileLoss τ (x - y) := by
  rw [vecQuantileLoss_sub_eq_sum_add τ x hy]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ quantileLoss_nonneg h0 h1 _)

/-- Uniqueness of quantile projection: for `τ ∈ (0, 1)` and `y ∈ coordSubspace I`,
`vecQuantileLoss τ (x - y) = vecQuantileLoss τ (x - coordProj I x)` iff `y = coordProj I x`. -/
theorem vecQuantileLoss_sub_coordProj_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {I : Finset ι} (x : ι → ℝ) {y : ι → ℝ}
    (hy : y ∈ coordSubspace I) :
    vecQuantileLoss τ (x - y) = vecQuantileLoss τ (x - coordProj I x) ↔ y = coordProj I x := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ rfl⟩
  rw [vecQuantileLoss_sub_eq_sum_add τ x hy, add_eq_right] at heq
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    quantileLoss_nonneg h0.le h1.le (x i - y i)).mp heq
  ext i
  by_cases hi : i ∈ I
  · have hxy : x i - y i = 0 := (quantileLoss_eq_zero_iff h0 h1 _).mp (hzero i hi)
    rw [coordProj_apply_of_mem I x hi]
    linarith
  · rw [coordProj_apply_of_notMem I x hi, hy i hi]

/-- Infimum characterization: for `τ ∈ [0, 1]`, the infimum of `vecQuantileLoss τ (x - y)` over
`y ∈ coordSubspace I` equals `vecQuantileLoss τ (x - coordProj I x)`. -/
theorem sInf_vecQuantileLoss_sub_coordSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (I : Finset ι) (x : ι → ℝ) :
    sInf ((fun y ↦ vecQuantileLoss τ (x - y)) '' (coordSubspace I : Set (ι → ℝ))) =
      vecQuantileLoss τ (x - coordProj I x) := by
  refine IsLeast.csInf_eq ⟨⟨coordProj I x, coordProj_mem_coordSubspace I x, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact vecQuantileLoss_sub_coordProj_le h0 h1 x hy

/-- Monotonicity of projected quantile loss in the support subset for `τ ∈ [0, 1]`. -/
theorem vecQuantileLoss_coordProj_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {I₁ I₂ : Finset ι} (hI : I₁ ⊆ I₂) (x : ι → ℝ) :
    vecQuantileLoss τ (coordProj I₁ x) ≤ vecQuantileLoss τ (coordProj I₂ x) := by
  rw [vecQuantileLoss_coordProj, vecQuantileLoss_coordProj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hI fun i _ _ ↦ quantileLoss_nonneg h0 h1 (x i)

/-- Symmetric-difference identity for complementary coordinate projections under quantile loss. -/
theorem vecQuantileLoss_coordProj_compl_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (I₁ I₂ : Finset ι) (x : ι → ℝ) :
    vecQuantileLoss τ (coordProj I₁ᶜ x) - vecQuantileLoss τ (coordProj I₂ᶜ x) =
      vecQuantileLoss τ (coordProj (I₂ \ I₁) x) - vecQuantileLoss τ (coordProj (I₁ \ I₂) x) := by
  simp_rw [vecQuantileLoss_coordProj]
  have h1 : I₁ᶜ = (I₁ᶜ ∩ I₂ᶜ) ∪ (I₂ \ I₁) := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h2 : I₂ᶜ = (I₁ᶜ ∩ I₂ᶜ) ∪ (I₁ \ I₂) := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd1 : Disjoint (I₁ᶜ ∩ I₂ᶜ) (I₂ \ I₁) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_compl.mp (Finset.mem_inter.mp hi1).2) (Finset.mem_sdiff.mp hi2).1
  have hd2 : Disjoint (I₁ᶜ ∩ I₂ᶜ) (I₁ \ I₂) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_compl.mp (Finset.mem_inter.mp hi1).1) (Finset.mem_sdiff.mp hi2).1
  have s1 :
      ∑ i ∈ I₁ᶜ, quantileLoss τ (x i) =
        ∑ i ∈ I₁ᶜ ∩ I₂ᶜ, quantileLoss τ (x i) + ∑ i ∈ I₂ \ I₁, quantileLoss τ (x i) := by
    rw [← Finset.sum_union hd1, ← h1]
  have s2 :
      ∑ i ∈ I₂ᶜ, quantileLoss τ (x i) =
        ∑ i ∈ I₁ᶜ ∩ I₂ᶜ, quantileLoss τ (x i) + ∑ i ∈ I₁ \ I₂, quantileLoss τ (x i) := by
    rw [← Finset.sum_union hd2, ← h2]
  rw [s1, s2]
  ring

/-- Continuity of the linear coordinate projection `coordProj I` on `ι → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_coordProj {ι : Type*} [DecidableEq ι] (I : Finset ι) :
    Continuous (coordProj (ι := ι) I) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ I
  · simp_rw [coordProj_apply, ite_eq_left hi]
    exact continuous_apply i
  · simp_rw [coordProj_apply, ite_eq_right hi]
    exact continuous_const

/-- Measurability of the linear coordinate projection `coordProj I` on `ι → ℝ`. -/
@[fun_prop]
theorem measurable_coordProj {ι : Type*} [DecidableEq ι] (I : Finset ι) :
    Measurable (coordProj (ι := ι) I) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ I
  · simp_rw [coordProj_apply, ite_eq_left hi]
    exact measurable_pi_apply i
  · simp_rw [coordProj_apply, ite_eq_right hi]
    exact measurable_const

/-- Squared $\ell_2$-norm identity `∑ i, (coordProj I x i) ^ 2 = ∑ i ∈ I, (x i) ^ 2`. -/
theorem sum_sq_coordProj {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) (x : ι → ℝ) :
    ∑ i : ι, (coordProj I x i) ^ 2 = ∑ i ∈ I, (x i) ^ 2 := by
  have h : ∀ i : ι, (coordProj I x i) ^ 2 = if i ∈ I then (x i) ^ 2 else 0 := fun i ↦ by
    by_cases hi : i ∈ I <;> simp [hi]
  simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]

/-- Cauchy--Schwarz $\ell_2$-bound for projected vector quantile loss:
`vecQuantileLoss τ (coordProj I x) ≤ quantileScale τ * √I.card * √(∑ i, (coordProj I x i) ^ 2)`. -/
theorem vecQuantileLoss_coordProj_le_mul_sqrt_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (I : Finset ι) (x : ι → ℝ) :
    vecQuantileLoss τ (coordProj I x) ≤
      quantileScale τ * √(I.card : ℝ) * √(∑ i : ι, (coordProj I x i) ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt I (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
  have hsum_abs : ∑ i : ι, |coordProj I x i| = ∑ i ∈ I, |x i| := by
    have h : ∀ i : ι, |coordProj I x i| = if i ∈ I then |x i| else 0 := fun i ↦ by
      by_cases hi : i ∈ I <;> simp [hi]
    simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_one : ∑ _i ∈ I, (1 : ℝ) ^ 2 = (I.card : ℝ) := by simp
  have hsum_sq : ∑ i ∈ I, |x i| ^ 2 = ∑ i : ι, (coordProj I x i) ^ 2 := by
    simp_rw [sq_abs, sum_sq_coordProj]
  rw [hsum_one, hsum_sq] at hcs
  calc
    vecQuantileLoss τ (coordProj I x)
      ≤ quantileScale τ * ∑ i : ι, |coordProj I x i| :=
        vecQuantileLoss_le_quantileScale_mul_sum_abs τ (coordProj I x)
    _ = quantileScale τ * ∑ i ∈ I, |x i| := by rw [hsum_abs]
    _ ≤ quantileScale τ * (√(I.card : ℝ) * √(∑ i : ι, (coordProj I x i) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (quantileScale_pos τ).le
        simpa only [one_mul] using hcs
    _ = quantileScale τ * √(I.card : ℝ) * √(∑ i : ι, (coordProj I x i) ^ 2) := by ring

end CoordinateProjection

/-! ### 5. Concrete positive and sharpness witnesses -/

section Witnesses

/-- Concrete asymmetry and sharpness witness at level `τ = 1 / 4`:
`quantileScale (1 / 4) = 3 / 4`, `quantileAsym (1 / 4) = 3`, `quantileLoss (1 / 4) 4 = 1`,
`quantileLoss (1 / 4) (-4) = 3`, achieving equality in `quantileLoss_neg_le`. -/
theorem quantileLoss_quarter_asymmetry :
    quantileScale (1 / 4) = 3 / 4 ∧
      quantileAsym (1 / 4) = 3 ∧
      quantileLoss (1 / 4) 4 = 1 ∧
      quantileLoss (1 / 4) (-4) = 3 ∧
      quantileLoss (1 / 4) (-4) = quantileAsym (1 / 4) * quantileLoss (1 / 4) 4 := by
  have hs : quantileScale (1 / 4) = 3 / 4 := by
    rw [quantileScale_def]
    norm_num
  have ha : quantileAsym (1 / 4) = 3 := by
    rw [quantileAsym_def]
    norm_num
  have hp : quantileLoss (1 / 4) 4 = 1 := by
    rw [quantileLoss_of_pos _ (by norm_num)]
    norm_num
  have hn : quantileLoss (1 / 4) (-4) = 3 := by
    rw [quantileLoss_of_nonpos _ (by norm_num)]
    norm_num
  exact ⟨hs, ha, hp, hn, by rw [ha, hp, hn]; norm_num⟩

/-- Concrete non-degenerate witness on `Fin 3 → ℝ` at level `τ = 1 / 4` showing strict
optimality of the coordinate projection `coordProj {0, 1}` over a distinct element of
`coordSubspace {0, 1}`. -/
private theorem coordProj_strict_optimality_witness :
    let I : Finset (Fin 3) := {0, 1}
    let x : Fin 3 → ℝ := ![4, -4, 8]
    let y : Fin 3 → ℝ := ![0, -4, 0]
    y ∈ coordSubspace I ∧ y ≠ coordProj I x ∧
      vecQuantileLoss (1 / 4) (x - coordProj I x) = 2 ∧
      vecQuantileLoss (1 / 4) (x - y) = 3 ∧
      vecQuantileLoss (1 / 4) (x - coordProj I x) < vecQuantileLoss (1 / 4) (x - y) := by
  intro I x y
  have hy_mem : y ∈ coordSubspace I := by
    rw [mem_coordSubspace_iff]
    intro i hi
    fin_cases i
    · simp [I] at hi
    · simp [I] at hi
    · rfl
  have hy_ne : y ≠ coordProj I x := by
    intro h
    have h0 := congrFun h 0
    simp [y, x, I, coordProj_apply] at h0
  have hproj_loss : vecQuantileLoss (1 / 4) (x - coordProj I x) = 2 := by
    rw [vecQuantileLoss_sub_coordProj_eq]
    have hIcompl : Iᶜ = ({2} : Finset (Fin 3)) := by decide
    rw [hIcompl, Finset.sum_singleton, show x 2 = 8 from rfl, quantileLoss_of_pos _ (by norm_num)]
    norm_num
  have hy_loss : vecQuantileLoss (1 / 4) (x - y) = 3 := by
    rw [vecQuantileLoss_sub_eq_sum_add _ x hy_mem, hproj_loss]
    have hIpair : ∑ i ∈ I, quantileLoss (1 / 4) (x i - y i) = 1 := by
      have hne : (0 : Fin 3) ≠ 1 := by decide
      rw [show I = {0, 1} from rfl, Finset.sum_pair hne]
      have h0 : x 0 - y 0 = 4 := by norm_num [x, y]
      have h1 : x 1 - y 1 = 0 := by norm_num [x, y]
      rw [h0, h1, quantileLoss_of_pos _ (by norm_num), quantileLoss_zero, add_zero]
      norm_num
    linarith
  exact ⟨hy_mem, hy_ne, hproj_loss, hy_loss, by linarith⟩

end Witnesses

end

end PaperLib.Statistics
