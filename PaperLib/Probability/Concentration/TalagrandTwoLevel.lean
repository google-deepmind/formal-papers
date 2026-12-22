module

public import PaperLib.Probability.Concentration.TalagrandExpMoment
public import TauCeti.Probability.Quantile.Median

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Talagrand's Two-Level Inequality and Non-Uniform Concentration

This module proves (under standard Lean axioms) Talagrand's two-level convex-distance inequality
from `ProbabilityTheory.talagrand_convexDist_exp_moment_isCompact` and derives Talagrand's
concentration inequality for functions with non-uniform differences with the sharp two-sided
constant `2`, using the canonical quantile median predicate
`MeasureTheory.Measure.IsMedian ((Measure.pi μ).map f) M`.

1. **Two-level convex-distance inequality and single-level specialization**:
   `ProbabilityTheory.talagrand_two_level_convexDist_ineq` proves that for any measurable set `A`
   and disjoint measurable sets `E₁ ⊆ (talagrandEnlargement A s₁)ᶜ` and
   `E₂ ⊆ (talagrandEnlargement A s₂)ᶜ` (`s₁, s₂ ≥ 0`),
   `(Measure.pi μ).real A * (1 + (exp (s₁ ^ 2 / 4) - 1) * (Measure.pi μ).real E₁ +`
   `(exp (s₂ ^ 2 / 4) - 1) * (Measure.pi μ).real E₂) ≤ 1`, and
   `ProbabilityTheory.talagrand_two_level_convexDist_concentration` specializes this to
   `(Measure.pi μ).real A * (Measure.pi μ).real E ≤ exp (-(t ^ 2) / 4)`.
2. **Non-uniform convex-distance reduction and product tails**:
   `ProbabilityTheory.le_talagrandConvexDist_of_nonuniform_diff_on`,
   `ProbabilityTheory.talagrand_nonuniform_product_upper_tail_on`,
   `ProbabilityTheory.talagrand_nonuniform_product_upper_tail_le_on`,
   `ProbabilityTheory.talagrand_nonuniform_product_lower_tail_on`.
3. **Sharp two-sided median concentration (`2 * exp (-t^2 / (4 * c))`)**:
   `ProbabilityTheory.talagrand_nonuniform_product_median_upper_tail_on`,
   `ProbabilityTheory.talagrand_nonuniform_product_median_lower_tail_on`,
   `ProbabilityTheory.talagrand_nonuniform_product_concentration_on`, their full-product and
   existential-median specializations (`talagrand_nonuniform_product_median_upper_tail`,
   `talagrand_nonuniform_product_median_lower_tail`,
   `talagrand_nonuniform_product_concentration`,
   `talagrand_nonuniform_product_concentration_exists`), and the degenerate `c = 0` boundary
   theorem `ProbabilityTheory.talagrand_nonuniform_product_concentration_c_zero`.

## Main declarations

* `ProbabilityTheory.talagrand_two_level_convexDist_ineq`
* `ProbabilityTheory.talagrand_two_level_convexDist_concentration`
* `ProbabilityTheory.le_talagrandConvexDist_of_nonuniform_diff_on`
* `ProbabilityTheory.talagrand_nonuniform_product_upper_tail_on`
* `ProbabilityTheory.talagrand_nonuniform_product_upper_tail_le_on`
* `ProbabilityTheory.talagrand_nonuniform_product_lower_tail_on`
* `ProbabilityTheory.talagrand_nonuniform_product_median_upper_tail_on`
* `ProbabilityTheory.talagrand_nonuniform_product_median_lower_tail_on`
* `ProbabilityTheory.talagrand_nonuniform_product_concentration_on`
* `ProbabilityTheory.talagrand_nonuniform_product_median_upper_tail`
* `ProbabilityTheory.talagrand_nonuniform_product_median_lower_tail`
* `ProbabilityTheory.talagrand_nonuniform_product_concentration`
* `ProbabilityTheory.talagrand_nonuniform_product_concentration_exists`
* `ProbabilityTheory.talagrand_nonuniform_product_concentration_c_zero`

## References

* Michel Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publications Mathématiques de l'IHÉS **81** (1995), 73–205, DOI `10.1007/bf02699376`.
* Sandeep Silwal, *A Concentration Inequality for the Facility Location Problem*,
  arXiv:2012.04488 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Talagrand's Two-Level Convex-Distance Inequality -/

section TwoLevelInequality

private lemma talagrand_two_level_convexDist_ineq_polish
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] [∀ i, PolishSpace (α i)] [∀ i, BorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A E₁ E₂ : Set (∀ i, α i)}
    (hA : MeasurableSet A) (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj : Disjoint E₁ E₂)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hsub₁ : E₁ ⊆ (talagrandEnlargement A s₁)ᶜ)
    (hsub₂ : E₂ ⊆ (talagrandEnlargement A s₂)ᶜ) :
    (Measure.pi μ).real A *
      (1 + (Real.exp (s₁ ^ 2 / 4) - 1) * (Measure.pi μ).real E₁ +
        (Real.exp (s₂ ^ 2 / 4) - 1) * (Measure.pi μ).real E₂) ≤ 1 := by
  set P := Measure.pi μ
  set R : ℝ :=
    1 + (Real.exp (s₁ ^ 2 / 4) - 1) * P.real E₁ + (Real.exp (s₂ ^ 2 / 4) - 1) * P.real E₂
  have hc₁ : 0 ≤ Real.exp (s₁ ^ 2 / 4) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hc₂ : 0 ≤ Real.exp (s₂ ^ 2 / 4) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hR_nn : 0 ≤ R := by
    nlinarith [measureReal_nonneg (μ := P) (s := E₁), measureReal_nonneg (μ := P) (s := E₂)]
  have hcompact_bound : ∀ K ⊆ A, IsCompact K → P.real K * R ≤ 1 := by
    intro K hKA hK
    by_cases hK_ne : K.Nonempty
    · classical
      let g : (∀ i, α i) → ℝ := fun x ↦
        1 + (Real.exp (s₁ ^ 2 / 4) - 1) * E₁.indicator 1 x +
          (Real.exp (s₂ ^ 2 / 4) - 1) * E₂.indicator 1 x
      have hint₁ : Integrable (E₁.indicator (1 : (∀ i, α i) → ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator hE₁
      have hint₂ : Integrable (E₂.indicator (1 : (∀ i, α i) → ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator hE₂
      have hg_int : Integrable g P :=
        ((integrable_const (1 : ℝ)).add (hint₁.const_mul _)).add (hint₂.const_mul _)
      have hg_integral : ∫ x, g x ∂P = R := by
        calc ∫ x, g x ∂P
            = ∫ x, (1 + (Real.exp (s₁ ^ 2 / 4) - 1) * E₁.indicator 1 x) ∂P +
                ∫ x, (Real.exp (s₂ ^ 2 / 4) - 1) * E₂.indicator 1 x ∂P :=
              integral_add ((integrable_const (1 : ℝ)).add (hint₁.const_mul _))
                (hint₂.const_mul _)
          _ = (∫ _x, (1 : ℝ) ∂P +
                ∫ x, (Real.exp (s₁ ^ 2 / 4) - 1) * E₁.indicator 1 x ∂P) +
                ∫ x, (Real.exp (s₂ ^ 2 / 4) - 1) * E₂.indicator 1 x ∂P := by
              rw [integral_add (integrable_const (1 : ℝ)) (hint₁.const_mul _)]
          _ = R := by
              dsimp only [R]
              rw [integral_const, probReal_univ, one_smul, integral_const_mul,
                integral_const_mul, integral_indicator_one hE₁, integral_indicator_one hE₂,
                Measure.real_def, Measure.real_def]
      have hg_pt : ∀ x, g x ≤ Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4) := fun x ↦ by
        by_cases hx₁ : x ∈ E₁
        · have hx₂ : x ∉ E₂ := hdisj.notMem_of_mem_left hx₁
          have hgx : g x = Real.exp (s₁ ^ 2 / 4) := by simp [g, hx₁, hx₂]
          rw [hgx]
          refine Real.exp_le_exp.mpr ?_
          have hxK : x ∉ talagrandEnlargement K s₁ :=
            fun hmem ↦ hsub₁ hx₁ (talagrandEnlargement_mono hKA le_rfl hmem)
          have hlt : s₁ < (talagrandConvexDist x K).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal hs₁ (talagrandConvexDist_ne_top hK_ne)).mp
              (lt_of_not_ge (by simpa [mem_talagrandEnlargement_iff] using hxK))
          linarith [pow_le_pow_left₀ hs₁ hlt.le 2]
        · by_cases hx₂ : x ∈ E₂
          · have hgx : g x = Real.exp (s₂ ^ 2 / 4) := by simp [g, hx₁, hx₂]
            rw [hgx]
            refine Real.exp_le_exp.mpr ?_
            have hxK : x ∉ talagrandEnlargement K s₂ :=
              fun hmem ↦ hsub₂ hx₂ (talagrandEnlargement_mono hKA le_rfl hmem)
            have hlt : s₂ < (talagrandConvexDist x K).toReal :=
              (ENNReal.ofReal_lt_iff_lt_toReal hs₂ (talagrandConvexDist_ne_top hK_ne)).mp
                (lt_of_not_ge (by simpa [mem_talagrandEnlargement_iff] using hxK))
            linarith [pow_le_pow_left₀ hs₂ hlt.le 2]
          · have hgx : g x = 1 := by simp [g, hx₁, hx₂]
            rw [hgx]
            exact Real.one_le_exp (by positivity)
      have hint_mono : R ≤ ∫ x, Real.exp ((talagrandConvexDist x K).toReal ^ 2 / 4) ∂P := by
        rw [← hg_integral]
        exact integral_mono hg_int
          (integrable_exp_talagrandConvexDist_of_isCompact μ hK hK_ne) hg_pt
      exact (mul_le_mul_of_nonneg_left hint_mono measureReal_nonneg).trans
        (talagrand_convexDist_exp_moment_isCompact μ hK hK_ne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hK_ne]; simp
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε_pos : (0 : ℝ) < δ / (R + 1) := div_pos hδ (by linarith)
  obtain ⟨K, hKA, hK, hlt⟩ := hA.exists_isCompact_lt_add (μ := P) (measure_ne_top P A)
    (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hreal_le : P.real A ≤ P.real K + δ / (R + 1) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P K, ENNReal.ofReal_ne_top⟩) hlt.le
    rwa [ENNReal.toReal_add (measure_ne_top P K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε_pos.le] at h1
  have hmul_le : P.real A * R ≤ P.real K * R + δ * (R / (R + 1)) := by
    have h1 := mul_le_mul_of_nonneg_right hreal_le hR_nn
    linarith [show (δ / (R + 1)) * R = δ * (R / (R + 1)) by ring]
  have hfrac_le : R / (R + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hδ_le : δ * (R / (R + 1)) ≤ δ := by nlinarith
  linarith [hcompact_bound K hKA hK]

/-- **Talagrand's two-level convex-distance inequality**: on any finite product of standard Borel
probability spaces, for any measurable set `A` and disjoint measurable sets
`E₁ ⊆ (talagrandEnlargement A s₁)ᶜ`, `E₂ ⊆ (talagrandEnlargement A s₂)ᶜ` (`s₁, s₂ ≥ 0`),
`(Measure.pi μ).real A *
  (1 + (Real.exp (s₁ ^ 2 / 4) - 1) * (Measure.pi μ).real E₁ +
    (Real.exp (s₂ ^ 2 / 4) - 1) * (Measure.pi μ).real E₂) ≤ 1`. -/
theorem talagrand_two_level_convexDist_ineq
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A E₁ E₂ : Set (∀ i, α i)}
    (hA : MeasurableSet A) (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj : Disjoint E₁ E₂)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hsub₁ : E₁ ⊆ (talagrandEnlargement A s₁)ᶜ)
    (hsub₂ : E₂ ⊆ (talagrandEnlargement A s₂)ᶜ) :
    (Measure.pi μ).real A *
      (1 + (Real.exp (s₁ ^ 2 / 4) - 1) * (Measure.pi μ).real E₁ +
        (Real.exp (s₂ ^ 2 / 4) - 1) * (Measure.pi μ).real E₂) ≤ 1 :=
  @talagrand_two_level_convexDist_ineq_polish ι _ α _
    (fun i ↦ (upgradeStandardBorel (α i)).toTopologicalSpace)
    (fun i ↦ (upgradeStandardBorel (α i)).toPolishSpace)
    (fun i ↦ (upgradeStandardBorel (α i)).toBorelSpace)
    μ _ A E₁ E₂ hA hE₁ hE₂ hdisj s₁ s₂ hs₁ hs₂ hsub₁ hsub₂

/-- **Single-level convex-distance concentration from the two-level inequality**: on any finite
product of standard Borel probability spaces, for measurable sets `A` and
`E ⊆ (talagrandEnlargement A t)ᶜ` (`t ≥ 0`),
`(Measure.pi μ).real A * (Measure.pi μ).real E ≤ Real.exp (-(t ^ 2) / 4)`. -/
theorem talagrand_two_level_convexDist_concentration
    {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A E : Set (∀ i, α i)} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {t : ℝ} (ht : 0 ≤ t) (hsub : E ⊆ (talagrandEnlargement A t)ᶜ) :
    (Measure.pi μ).real A * (Measure.pi μ).real E ≤ Real.exp (-(t ^ 2) / 4) := by
  have hineq := talagrand_two_level_convexDist_ineq μ hA hE MeasurableSet.empty
    (Set.disjoint_empty E) ht le_rfl hsub (Set.empty_subset _)
  have hE_le : (Measure.pi μ).real E ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h1 : Real.exp (t ^ 2 / 4) * (Measure.pi μ).real E ≤
      1 + (Real.exp (t ^ 2 / 4) - 1) * (Measure.pi μ).real E := by linarith
  have hmul : Real.exp (t ^ 2 / 4) * ((Measure.pi μ).real A * (Measure.pi μ).real E) ≤ 1 := by
    have h2 : (Measure.pi μ).real A * (Real.exp (t ^ 2 / 4) * (Measure.pi μ).real E) ≤ 1 := by
      have h3 := (mul_le_mul_of_nonneg_left h1 measureReal_nonneg).trans (by
        simpa using hineq)
      exact h3
    linarith
  simpa [one_div, ← Real.exp_neg, neg_div] using (le_div_iff₀' (Real.exp_pos _)).mpr hmul

end TwoLevelInequality

/-! ### 2. Talagrand's Non-Uniform Difference Concentration Inequality -/

section NonUniformConcentration

private lemma measureReal_inter_pi_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : ∀ i, Set (α i)} (hS_meas : ∀ i, MeasurableSet (S i))
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i) (E : Set (∀ i, α i)) :
    (Measure.pi μ).real (E ∩ Set.univ.pi S) = (Measure.pi μ).real E := by
  classical
  set B := Set.univ.pi S
  have hB_one : (Measure.pi μ) B = 1 := by
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hc : μ i (S i)ᶜ = 0 := ae_iff.mp (hsupp i)
    have hadd := measure_add_measure_compl (μ := μ i) (s := S i) (hS_meas i)
    rw [hc, add_zero, measure_univ] at hadd; exact hadd
  have hBc : (Measure.pi μ) Bᶜ = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi hS_meas) (measure_ne_top _ _),
      measure_univ, hB_one, tsub_self]
  have hsub : E ⊆ (E ∩ B) ∪ Bᶜ := fun x hx ↦
    if h : x ∈ B then Or.inl ⟨hx, h⟩ else Or.inr h
  have heq : (Measure.pi μ) (E ∩ B) = (Measure.pi μ) E := le_antisymm
    (measure_mono Set.inter_subset_left)
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hBc, add_zero])))
  simp [Measure.real, heq]

private lemma isMedian_map_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℝ} (hf_meas : Measurable f) (M : ℝ) :
    (P.map f).IsMedian M ↔ 1 / 2 ≤ P.real {x | f x ≤ M} ∧ 1 / 2 ≤ P.real {x | M ≤ f x} := by
  rw [MeasureTheory.Measure.isMedian_iff, Measure.real_def, Measure.real_def,
    Measure.map_apply hf_meas measurableSet_Iic,
    Measure.map_apply hf_meas measurableSet_Ici]
  norm_num
  rfl

/-- Lower bound on Talagrand's convex distance `d_T(x, {y ∈ S | f y ≤ m})` from a non-uniform
difference bound $f(x) \le f(y) + \sum_{i : x_i \ne y_i} w_i(x)$ on `S` with
$\sum_i w_i(x)^2 \le c$. -/
theorem le_talagrandConvexDist_of_nonuniform_diff_on {ι : Type*} [Fintype ι] {α : ι → Type*}
    {S : Set (∀ i, α i)} {f : (∀ i, α i) → ℝ}
    {w : (∀ i, α i) → ι → ℝ} {c m : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x ∈ S, ∀ i, 0 ≤ w x i)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S,
      f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x ∈ S, ∑ i, (w x i) ^ 2 ≤ c)
    {x : ∀ i, α i} (hx : x ∈ S) :
    ENNReal.ofReal ((f x - m) / Real.sqrt c) ≤
      talagrandConvexDist x {y ∈ S | f y ≤ m} := by
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let u : ι → ℝ≥0 := fun i ↦ Real.toNNReal (w x i / Real.sqrt c)
  have hu_coe : ∀ i, (u i : ℝ) = w x i / Real.sqrt c := fun i ↦
    Real.coe_toNNReal _ (div_nonneg (hw_nn x hx i) hsqrt_pos.le)
  have hu_sq : ∑ i, u i ^ 2 ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast
    simp only [hu_coe]
    have hsum : (∑ i : ι, (w x i / Real.sqrt c) ^ 2) = (∑ i : ι, (w x i) ^ 2) / c := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [div_pow, Real.sq_sqrt hc.le]
    rw [hsum, div_le_one hc]; exact hw_sq x hx
  refine le_talagrandConvexDist u hu_sq fun y ⟨hyS, hfy⟩ ↦ ?_
  have h1 : f x - m ≤ ∑ i, Set.indicator {j | x j ≠ y j} (w x) i := by
    linarith [hdiff x hx y hyS]
  have h2 : (f x - m) / Real.sqrt c ≤
      ∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (u j : ℝ)) i := by
    refine (div_le_div_of_nonneg_right h1 hsqrt_pos.le).trans_eq ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x i = y i <;> simp [h, hu_coe]
  calc ENNReal.ofReal ((f x - m) / Real.sqrt c)
      ≤ ENNReal.ofReal (∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (u j : ℝ)) i) :=
        ENNReal.ofReal_le_ofReal h2
    _ = ∑ i, Set.indicator {j | x j ≠ y j} (fun j ↦ (u j : ℝ≥0∞)) i := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by by_cases h : x i = y i <;> simp [h]]
        exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases h : x i = y i <;> simp [h, ENNReal.ofReal_coe_nnreal]

private lemma two_level_median_algebra {E pA pC p₁ p₂ : ℝ}
    (hE : 2 ≤ E) (hpA_half : 1 / 2 ≤ pA) (hpC_half : 1 / 2 ≤ pC)
    (hp₁_nn : 0 ≤ p₁) (hp₂_nn : 0 ≤ p₂) (hpA_p₂ : pA + p₂ ≤ 1)
    (hineq₁ : pA * (1 + (E - 1) * p₂) ≤ 1)
    (hineq₂ : p₁ * (1 + (E - 1) * (pC - p₂) + (E ^ 4 - 1) * p₂) ≤ 1) :
    E * (p₁ + p₂) ≤ 2 := by
  have hEm1 : 0 < E - 1 := by linarith
  have hEp2 : (E - 1) * p₂ ≤ 1 := by
    have h1 : (1 / 2 : ℝ) * (1 + (E - 1) * p₂) ≤ pA * (1 + (E - 1) * p₂) :=
      mul_le_mul_of_nonneg_right hpA_half (by nlinarith)
    linarith
  have hp₂_half : p₂ ≤ 1 / 2 := by linarith
  set A : ℝ := 2 * (E ^ 4 - E)
  have hA_pos : 0 < A := by
    have hE2 : 4 ≤ E ^ 2 := by nlinarith
    have hE4 : E < E ^ 4 := by nlinarith [show E ^ 4 = (E ^ 2) ^ 2 by ring]
    dsimp only [A]; linarith
  have hp₁_mul : p₁ * (E + 1 + A * p₂) ≤ 2 := by
    have h1 : 1 + (E - 1) * (1 / 2 : ℝ) ≤ 1 + (E - 1) * pC := by
      have : (E - 1) * (1 / 2 : ℝ) ≤ (E - 1) * pC :=
        mul_le_mul_of_nonneg_left hpC_half hEm1.le
      linarith
    have h2 : 1 + (E - 1) * (pC - p₂) + (E ^ 4 - 1) * p₂ =
        1 + (E - 1) * pC + (E ^ 4 - E) * p₂ := by ring
    have h3 : (E + 1 + A * p₂) / 2 ≤ 1 + (E - 1) * (pC - p₂) + (E ^ 4 - 1) * p₂ := by
      rw [h2]; dsimp only [A]; linarith
    have h4 : p₁ * ((E + 1 + A * p₂) / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h3 hp₁_nn).trans hineq₂
    linarith
  set D : ℝ := E + 1 + A * p₂
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set Q : ℝ → ℝ := fun u ↦ 2 * (1 + A * u) - E * u * (E + 1 + A * u)
  have hQ_conc : ∀ u_max : ℝ, 0 < u_max → u_max ≤ 1 → p₂ ≤ u_max →
      0 ≤ Q u_max → 0 ≤ Q p₂ := fun u_max hu_pos _ hp₂_le hQu ↦ by
    have hrhs : 0 ≤ u_max * Q p₂ := by
      have hsub : 0 ≤ u_max - p₂ := sub_nonneg.mpr hp₂_le
      have hquad : 0 ≤ E * A * p₂ * (u_max - p₂) * u_max := by positivity
      have h0 : 0 ≤ (u_max - p₂) * 2 + p₂ * Q u_max + E * A * p₂ * (u_max - p₂) * u_max := by
        nlinarith
      exact h0.trans_eq (by dsimp only [Q]; ring)
    exact nonneg_of_mul_nonneg_right hrhs hu_pos
  have hQp₂ : 0 ≤ Q p₂ := by
    by_cases hE3 : E ≤ 3
    · refine hQ_conc (1 / 2) (by norm_num) (by norm_num) hp₂_half ?_
      have hE2 : 4 ≤ E ^ 2 := by nlinarith
      have hE4_ge : (16 : ℝ) ≤ E ^ 4 := by nlinarith [show E ^ 4 = (E ^ 2) ^ 2 by ring]
      have hprod : (16 : ℝ) ≤ (4 - E) * E ^ 4 := by nlinarith
      have halg : 2 * Q (1 / 2) = (4 - E) * E ^ 4 - 5 * E + 4 := by
        dsimp only [Q, A]; ring
      linarith
    · push Not at hE3
      refine hQ_conc (1 / (E - 1)) (one_div_pos.mpr hEm1)
        ((div_le_one hEm1).mpr (by linarith))
        ((le_div_iff₀' hEm1).mpr hEp2) ?_
      have hfac : 0 ≤ (E - 3) * (2 * E ^ 3 + 4 * E ^ 2 + 9 * E + 24) :=
        mul_nonneg (by linarith) (by positivity)
      have halg : (E - 1) * Q (1 / (E - 1)) =
          (E - 3) * (2 * E ^ 3 + 4 * E ^ 2 + 9 * E + 24) + 70 := by
        dsimp only [Q, A]; field_simp [hEm1.ne']; ring
      exact nonneg_of_mul_nonneg_right (by linarith) hEm1
  have hQ_eq : Q p₂ = 2 * D - E * 2 - E * p₂ * D := by dsimp only [Q, D]; ring
  have hmulD : E * (p₁ + p₂) * D ≤ 2 * D := by
    have h1 : E * p₁ * D ≤ E * 2 :=
      (by ring : E * p₁ * D = E * (p₁ * D)).trans_le
        (mul_le_mul_of_nonneg_left hp₁_mul (by linarith))
    linarith
  exact le_of_mul_le_mul_right hmulD hD_pos

section ProductSpace

variable {ι : Type*} [Fintype ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]

/-- Strict upper-tail product inequality for functions with non-uniform differences on a supported
product domain `∏_i S_i`: `P(f ≤ m) * P(m + t < f) ≤ exp (-t^2 / (4 c))`. -/
theorem talagrand_nonuniform_product_upper_tail_on
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : ∀ i, Set (α i)} (hS_meas : ∀ i, MeasurableSet (S i))
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x ∈ Set.univ.pi S, ∀ i, 0 ≤ w x i)
    (hdiff : ∀ x ∈ Set.univ.pi S, ∀ y ∈ Set.univ.pi S,
      f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x ∈ Set.univ.pi S, ∑ i, (w x i) ^ 2 ≤ c)
    {m t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ m} * (Measure.pi μ).real {x | m + t < f x} ≤
      Real.exp (-(t ^ 2) / (4 * c)) := by
  set B := Set.univ.pi S
  set A := {y ∈ B | f y ≤ m}
  set E := {x | m + t < f x} ∩ B
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi hS_meas
  have hA_meas : MeasurableSet A := hB_meas.inter (measurableSet_le hf_meas measurable_const)
  have hE_meas : MeasurableSet E := (measurableSet_lt measurable_const hf_meas).inter hB_meas
  have hA_eq : (Measure.pi μ).real A = (Measure.pi μ).real {x | f x ≤ m} := by
    rw [show A = {x | f x ≤ m} ∩ B by ext x; simp [A, and_comm],
      measureReal_inter_pi_eq μ hS_meas hsupp]
  have hE_eq : (Measure.pi μ).real E = (Measure.pi μ).real {x | m + t < f x} :=
    measureReal_inter_pi_eq μ hS_meas hsupp _
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  set s : ℝ := t / Real.sqrt c
  have hs : 0 ≤ s := div_nonneg ht hsqrt_pos.le
  have hsub : E ⊆ (talagrandEnlargement A s)ᶜ := by
    rintro x ⟨hfx, hxB⟩ hxT
    rw [mem_talagrandEnlargement_iff] at hxT
    have hdist := le_talagrandConvexDist_of_nonuniform_diff_on (m := m) hc hw_nn hdiff hw_sq hxB
    have hlt : s < (f x - m) / Real.sqrt c :=
      div_lt_div_of_pos_right (by linarith [show m + t < f x from hfx]) hsqrt_pos
    have hofReal_lt : ENNReal.ofReal s < ENNReal.ofReal ((f x - m) / Real.sqrt c) :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hs hlt)).mpr hlt
    exact not_le.mpr (hofReal_lt.trans_le hdist) hxT
  calc (Measure.pi μ).real {x | f x ≤ m} * (Measure.pi μ).real {x | m + t < f x}
      = (Measure.pi μ).real A * (Measure.pi μ).real E := by rw [hA_eq, hE_eq]
    _ ≤ Real.exp (-(s ^ 2) / 4) :=
        talagrand_two_level_convexDist_concentration μ hA_meas hE_meas hs hsub
    _ = Real.exp (-(t ^ 2) / (4 * c)) := by
        congr 1; simp only [s, div_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne']

/-- Weak-inequality upper-tail product bound for functions with non-uniform differences on a
supported product domain `∏_i S_i`: `P(f ≤ m) * P(m + t ≤ f) ≤ exp (-t^2 / (4 c))`. -/
theorem talagrand_nonuniform_product_upper_tail_le_on
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : ∀ i, Set (α i)} (hS_meas : ∀ i, MeasurableSet (S i))
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x ∈ Set.univ.pi S, ∀ i, 0 ≤ w x i)
    (hdiff : ∀ x ∈ Set.univ.pi S, ∀ y ∈ Set.univ.pi S,
      f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x ∈ Set.univ.pi S, ∑ i, (w x i) ^ 2 ≤ c)
    {m t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ m} * (Measure.pi μ).real {x | m + t ≤ f x} ≤
      Real.exp (-(t ^ 2) / (4 * c)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [sq, mul_zero, neg_zero, zero_div, Real.exp_zero]
    have h1 : (Measure.pi μ).real {x | f x ≤ m} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have h2 : (Measure.pi μ).real {x | m + 0 ≤ f x} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    nlinarith [measureReal_nonneg (μ := Measure.pi μ) (s := {x | f x ≤ m}),
      measureReal_nonneg (μ := Measure.pi μ) (s := {x | m + 0 ≤ f x})]
  let seq : ℕ → ℝ := fun n ↦ t * (1 - 1 / ((n : ℝ) + 2))
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t) := by
    simpa [seq] using tendsto_const_nhds.mul h1
  have hrhs_tendsto : Filter.Tendsto (fun n ↦ Real.exp (-(seq n ^ 2) / (4 * c)))
      Filter.atTop (nhds (Real.exp (-(t ^ 2) / (4 * c)))) :=
    ((show Continuous (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (4 * c))) by
      fun_prop).tendsto t).comp hseq_tendsto
  refine ge_of_tendsto hrhs_tendsto (Filter.Eventually.of_forall fun n ↦ ?_)
  have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hfrac_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hpos_den).mpr (by linarith)
  have hseq_lt : seq n < t := by nlinarith [div_pos zero_lt_one hpos_den]
  have hsub : {x | m + t ≤ f x} ⊆ {x | m + seq n < f x} := fun x hx ↦ by
    change m + seq n < f x; linarith [show m + t ≤ f x from hx]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) measureReal_nonneg).trans
    (talagrand_nonuniform_product_upper_tail_on μ hS_meas hsupp hf_meas hc hw_nn hdiff hw_sq
      (mul_nonneg ht (by linarith)))

/-- Lower-tail product bound for functions with non-uniform differences on a supported product
domain `∏_i S_i`: `P(f ≤ m - t) * P(m ≤ f) ≤ exp (-t^2 / (4 c))`. -/
theorem talagrand_nonuniform_product_lower_tail_on
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : ∀ i, Set (α i)} (hS_meas : ∀ i, MeasurableSet (S i))
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x ∈ Set.univ.pi S, ∀ i, 0 ≤ w x i)
    (hdiff : ∀ x ∈ Set.univ.pi S, ∀ y ∈ Set.univ.pi S,
      f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x ∈ Set.univ.pi S, ∑ i, (w x i) ^ 2 ≤ c)
    {m t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ m - t} * (Measure.pi μ).real {x | m ≤ f x} ≤
      Real.exp (-(t ^ 2) / (4 * c)) := by
  simpa [sub_add_cancel] using
    talagrand_nonuniform_product_upper_tail_le_on μ hS_meas hsupp hf_meas hc hw_nn hdiff hw_sq
      (m := m - t) ht

/-- One-sided median upper-tail bound on a supported product domain `∏_i S_i`:
`P(M + t ≤ f) ≤ 2 * exp (-t^2 / (4 c))`. -/
theorem talagrand_nonuniform_product_median_upper_tail_on
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : ∀ i, Set (α i)} (hS_meas : ∀ i, MeasurableSet (S i))
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x ∈ Set.univ.pi S, ∀ i, 0 ≤ w x i)
    (hdiff : ∀ x ∈ Set.univ.pi S, ∀ y ∈ Set.univ.pi S,
      f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x ∈ Set.univ.pi S, ∑ i, (w x i) ^ 2 ≤ c)
    {M t : ℝ} (hM : ((Measure.pi μ).map f).IsMedian M) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | M + t ≤ f x} ≤ 2 * Real.exp (-(t ^ 2) / (4 * c)) := by
  obtain ⟨hM1, _⟩ := (isMedian_map_iff (Measure.pi μ) hf_meas M).mp hM
  have hup := talagrand_nonuniform_product_upper_tail_le_on μ hS_meas hsupp hf_meas hc hw_nn hdiff
    hw_sq (m := M) ht
  linarith [mul_le_mul_of_nonneg_right hM1
    (measureReal_nonneg (μ := Measure.pi μ) (s := {x | M + t ≤ f x}))]

/-- One-sided median lower-tail bound on a supported product domain `∏_i S_i`:
`P(f ≤ M - t) ≤ 2 * exp (-t^2 / (4 c))`. -/
theorem talagrand_nonuniform_product_median_lower_tail_on
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : ∀ i, Set (α i)} (hS_meas : ∀ i, MeasurableSet (S i))
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x ∈ Set.univ.pi S, ∀ i, 0 ≤ w x i)
    (hdiff : ∀ x ∈ Set.univ.pi S, ∀ y ∈ Set.univ.pi S,
      f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x ∈ Set.univ.pi S, ∑ i, (w x i) ^ 2 ≤ c)
    {M t : ℝ} (hM : ((Measure.pi μ).map f).IsMedian M) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ M - t} ≤ 2 * Real.exp (-(t ^ 2) / (4 * c)) := by
  obtain ⟨_, hM2⟩ := (isMedian_map_iff (Measure.pi μ) hf_meas M).mp hM
  have hlo := talagrand_nonuniform_product_lower_tail_on μ hS_meas hsupp hf_meas hc hw_nn hdiff
    hw_sq (m := M) ht
  linarith [mul_le_mul_of_nonneg_left hM2
    (measureReal_nonneg (μ := Measure.pi μ) (s := {x | f x ≤ M - t}))]

private lemma talagrand_nonuniform_product_median_sum_le_of_lt
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : ∀ i, Set (α i)} (hS_meas : ∀ i, MeasurableSet (S i))
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x ∈ Set.univ.pi S, ∀ i, 0 ≤ w x i)
    (hdiff : ∀ x ∈ Set.univ.pi S, ∀ y ∈ Set.univ.pi S,
      f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x ∈ Set.univ.pi S, ∑ i, (w x i) ^ 2 ≤ c)
    {M t u : ℝ} (hM : ((Measure.pi μ).map f).IsMedian M) (hu : 0 < u) (hut : u < t) :
    (Measure.pi μ).real {x | f x ≤ M - t} + (Measure.pi μ).real {x | M + t ≤ f x} ≤
      2 * Real.exp (-(u ^ 2) / (4 * c)) := by
  set P := Measure.pi μ
  set B := Set.univ.pi S
  set p₁ : ℝ := P.real {x | f x ≤ M - t}
  set p₂ : ℝ := P.real {x | M + t ≤ f x}
  set E : ℝ := Real.exp (u ^ 2 / (4 * c))
  have hE_pos : 0 < E := Real.exp_pos _
  have hrec : Real.exp (-(u ^ 2) / (4 * c)) = E⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hrec, ← div_eq_mul_inv, le_div_iff₀' hE_pos]
  by_cases hE2 : E < 2
  · have hsum_le : p₁ + p₂ ≤ 1 := by
      have hB_disj : Disjoint {x | f x ≤ M - t} {x | M + t ≤ f x} :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ by
          linarith [show f x ≤ M - t from h1, show M + t ≤ f x from h2]
      have hm2 : MeasurableSet {x | M + t ≤ f x} := measurableSet_le measurable_const hf_meas
      rw [← measureReal_union hB_disj hm2]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    nlinarith
  push Not at hE2
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi hS_meas
  set A := {y ∈ B | f y ≤ M}
  set A₁ := {y ∈ B | f y ≤ M - t}
  set C := {x ∈ B | M ≤ f x}
  set E₁ := {x ∈ B | M ≤ f x ∧ f x < M + t}
  set E₂ := {x ∈ B | M + t ≤ f x}
  have hA_meas : MeasurableSet A := hB_meas.inter (measurableSet_le hf_meas measurable_const)
  have hA₁_meas : MeasurableSet A₁ := hB_meas.inter (measurableSet_le hf_meas measurable_const)
  have hE₁_meas : MeasurableSet E₁ :=
    hB_meas.inter ((measurableSet_le measurable_const hf_meas).inter
      (measurableSet_lt hf_meas measurable_const))
  have hE₂_meas : MeasurableSet E₂ := hB_meas.inter (measurableSet_le measurable_const hf_meas)
  have hpA_eq : P.real A = P.real {x | f x ≤ M} := by
    rw [show A = {x | f x ≤ M} ∩ B by ext x; simp [A, and_comm],
      measureReal_inter_pi_eq μ hS_meas hsupp]
  have hpA₁_eq : P.real A₁ = p₁ := by
    rw [show A₁ = {x | f x ≤ M - t} ∩ B by ext x; simp [A₁, and_comm],
      measureReal_inter_pi_eq μ hS_meas hsupp]
  have hpC_eq : P.real C = P.real {x | M ≤ f x} := by
    rw [show C = {x | M ≤ f x} ∩ B by ext x; simp [C, and_comm],
      measureReal_inter_pi_eq μ hS_meas hsupp]
  have hp₂_eq : P.real E₂ = p₂ := by
    rw [show E₂ = {x | M + t ≤ f x} ∩ B by ext x; simp [E₂, and_comm],
      measureReal_inter_pi_eq μ hS_meas hsupp]
  have hpE₁_eq : P.real E₁ = P.real C - p₂ := by
    have hCE : C = E₁ ∪ E₂ := by
      ext x
      simp only [C, E₁, E₂, Set.mem_union, Set.mem_sep_iff]
      constructor
      · rintro ⟨hxB, hxM⟩
        rcases lt_or_ge (f x) (M + t) with hlt | hge
        · exact Or.inl ⟨hxB, hxM, hlt⟩
        · exact Or.inr ⟨hxB, hge⟩
      · rintro (⟨hxB, hxM, _⟩ | ⟨hxB, hxM⟩)
        · exact ⟨hxB, hxM⟩
        · exact ⟨hxB, by linarith⟩
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun x h1 h2 ↦
      not_le.mpr h1.2.2 h2.2
    rw [← hp₂_eq, hCE, measureReal_union hdisj hE₂_meas]
    ring
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  set s : ℝ := u / Real.sqrt c
  have hs_pos : 0 < s := div_pos hu hsqrt_pos
  have hE_eq_s : E = Real.exp (s ^ 2 / 4) := by
    dsimp only [E, s]
    congr 1; rw [div_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne']
  have hE4_eq_s : E ^ 4 = Real.exp ((2 * s) ^ 2 / 4) := by
    dsimp only [E, s]
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
    field_simp [hc.ne']
    norm_num
  have hsub_A : E₂ ⊆ (talagrandEnlargement A s)ᶜ := by
    rintro x ⟨hxB, hfx⟩ hxT
    rw [mem_talagrandEnlargement_iff] at hxT
    have hdist := le_talagrandConvexDist_of_nonuniform_diff_on (m := M) hc hw_nn hdiff hw_sq hxB
    have hlt : s < (f x - M) / Real.sqrt c :=
      div_lt_div_of_pos_right (by linarith [show M + t ≤ f x from hfx]) hsqrt_pos
    exact not_le.mpr (((ENNReal.ofReal_lt_ofReal_iff (hs_pos.trans hlt)).mpr hlt).trans_le hdist)
      hxT
  have hsub_A₁_1 : E₁ ⊆ (talagrandEnlargement A₁ s)ᶜ := by
    rintro x ⟨hxB, hfxM, _⟩ hxT
    rw [mem_talagrandEnlargement_iff] at hxT
    have hdist :=
      le_talagrandConvexDist_of_nonuniform_diff_on (m := M - t) hc hw_nn hdiff hw_sq hxB
    have hlt : s < (f x - (M - t)) / Real.sqrt c :=
      div_lt_div_of_pos_right (by linarith [show M ≤ f x from hfxM]) hsqrt_pos
    exact not_le.mpr (((ENNReal.ofReal_lt_ofReal_iff (hs_pos.trans hlt)).mpr hlt).trans_le hdist)
      hxT
  have hsub_A₁_2 : E₂ ⊆ (talagrandEnlargement A₁ (2 * s))ᶜ := by
    rintro x ⟨hxB, hfxt⟩ hxT
    rw [mem_talagrandEnlargement_iff] at hxT
    have hdist :=
      le_talagrandConvexDist_of_nonuniform_diff_on (m := M - t) hc hw_nn hdiff hw_sq hxB
    have hlt : 2 * s < (f x - (M - t)) / Real.sqrt c := by
      have hgt : 2 * u < f x - (M - t) := by linarith [show M + t ≤ f x from hfxt]
      calc 2 * s = (2 * u) / Real.sqrt c := by dsimp only [s]; ring
        _ < (f x - (M - t)) / Real.sqrt c := div_lt_div_of_pos_right hgt hsqrt_pos
    exact not_le.mpr (((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt).trans_le hdist) hxT
  have hineq₁ : P.real A * (1 + (E - 1) * p₂) ≤ 1 := by
    have htwo : P.real A * (1 + (Real.exp (0 ^ 2 / 4) - 1) * P.real ∅ +
        (Real.exp (s ^ 2 / 4) - 1) * P.real E₂) ≤ 1 :=
      talagrand_two_level_convexDist_ineq μ hA_meas MeasurableSet.empty hE₂_meas
        (Set.empty_disjoint E₂) le_rfl hs_pos.le (Set.empty_subset _) hsub_A
    simpa [hp₂_eq, hE_eq_s] using htwo
  have hineq₂ : p₁ * (1 + (E - 1) * (P.real C - p₂) + (E ^ 4 - 1) * p₂) ≤ 1 := by
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun x h1 h2 ↦
      not_le.mpr h1.2.2 h2.2
    have htwo : P.real A₁ * (1 + (Real.exp (s ^ 2 / 4) - 1) * P.real E₁ +
        (Real.exp ((2 * s) ^ 2 / 4) - 1) * P.real E₂) ≤ 1 :=
      talagrand_two_level_convexDist_ineq μ hA₁_meas hE₁_meas hE₂_meas
        hdisj hs_pos.le (by positivity) hsub_A₁_1 hsub_A₁_2
    rwa [hpA₁_eq, hpE₁_eq, hp₂_eq, ← hE_eq_s, ← hE4_eq_s] at htwo
  have hpA_p₂ : P.real A + p₂ ≤ 1 := by
    have hdisj : Disjoint A E₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ by
      linarith [show f x ≤ M from h1.2, show M + t ≤ f x from h2.2,
        show (0 : ℝ) < t from hu.trans hut]
    rw [← hp₂_eq, ← measureReal_union hdisj hE₂_meas]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  obtain ⟨hM1, hM2⟩ := (isMedian_map_iff P hf_meas M).mp hM
  rw [← hpA_eq] at hM1
  rw [← hpC_eq] at hM2
  exact two_level_median_algebra hE2 hM1 hM2 measureReal_nonneg measureReal_nonneg
    hpA_p₂ hineq₁ hineq₂

/-- Sharp two-sided median concentration on a supported product domain `∏_i S_i`:
`P(t ≤ |f - M|) ≤ 2 * exp (-t^2 / (4 c))`. -/
theorem talagrand_nonuniform_product_concentration_on
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : ∀ i, Set (α i)} (hS_meas : ∀ i, MeasurableSet (S i))
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x ∈ Set.univ.pi S, ∀ i, 0 ≤ w x i)
    (hdiff : ∀ x ∈ Set.univ.pi S, ∀ y ∈ Set.univ.pi S,
      f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x ∈ Set.univ.pi S, ∑ i, (w x i) ^ 2 ≤ c)
    {M t : ℝ} (hM : ((Measure.pi μ).map f).IsMedian M) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - M|} ≤ 2 * Real.exp (-(t ^ 2) / (4 * c)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  have hsub : {x | t ≤ |f x - M|} ⊆ {x | f x ≤ M - t} ∪ {x | M + t ≤ f x} := fun x hx ↦ by
    rcases le_abs.mp (show t ≤ |f x - M| from hx) with hpos | hneg
    · exact Or.inr (show M + t ≤ f x by linarith)
    · exact Or.inl (show f x ≤ M - t by linarith)
  have hunion : (Measure.pi μ).real {x | t ≤ |f x - M|} ≤
      (Measure.pi μ).real {x | f x ≤ M - t} + (Measure.pi μ).real {x | M + t ≤ f x} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  let seq : ℕ → ℝ := fun n ↦ t * (1 - 1 / ((n : ℝ) + 2))
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t) := by
    simpa [seq] using tendsto_const_nhds.mul h1
  have hrhs_tendsto : Filter.Tendsto (fun n ↦ 2 * Real.exp (-(seq n ^ 2) / (4 * c)))
      Filter.atTop (nhds (2 * Real.exp (-(t ^ 2) / (4 * c)))) :=
    ((show Continuous (fun u : ℝ ↦ 2 * Real.exp (-(u ^ 2) / (4 * c))) by
      fun_prop).tendsto t).comp hseq_tendsto
  refine hunion.trans (ge_of_tendsto hrhs_tendsto (Filter.Eventually.of_forall fun n ↦ ?_))
  have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hfrac_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hpos_den).mpr (by linarith)
  have hseq_pos : 0 < seq n := mul_pos ht_pos (by linarith)
  have hseq_lt : seq n < t := by nlinarith [div_pos zero_lt_one hpos_den]
  exact talagrand_nonuniform_product_median_sum_le_of_lt μ hS_meas hsupp hf_meas hc hw_nn hdiff
    hw_sq hM hseq_pos hseq_lt

/-- Upper-tail median concentration bound for a measurable function with non-uniform differences:
$\Pr(f - M \ge t) \le 2 \exp(-t^2 / (4 c))$. -/
theorem talagrand_nonuniform_product_median_upper_tail
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x i, 0 ≤ w x i)
    (hdiff : ∀ x y, f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x, ∑ i, (w x i) ^ 2 ≤ c)
    {M t : ℝ} (hM : ((Measure.pi μ).map f).IsMedian M) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | M + t ≤ f x} ≤ 2 * Real.exp (-(t ^ 2) / (4 * c)) :=
  talagrand_nonuniform_product_median_upper_tail_on μ (S := fun _ ↦ Set.univ)
    (fun _ ↦ MeasurableSet.univ) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    hf_meas hc (fun x _ i ↦ hw_nn x i) (fun x _ y _ ↦ hdiff x y) (fun x _ ↦ hw_sq x) hM ht

/-- Lower-tail median concentration bound for a measurable function with non-uniform differences:
$\Pr(f - M \le -t) \le 2 \exp(-t^2 / (4 c))$. -/
theorem talagrand_nonuniform_product_median_lower_tail
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x i, 0 ≤ w x i)
    (hdiff : ∀ x y, f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x, ∑ i, (w x i) ^ 2 ≤ c)
    {M t : ℝ} (hM : ((Measure.pi μ).map f).IsMedian M) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ M - t} ≤ 2 * Real.exp (-(t ^ 2) / (4 * c)) :=
  talagrand_nonuniform_product_median_lower_tail_on μ (S := fun _ ↦ Set.univ)
    (fun _ ↦ MeasurableSet.univ) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    hf_meas hc (fun x _ i ↦ hw_nn x i) (fun x _ y _ ↦ hdiff x y) (fun x _ ↦ hw_sq x) hM ht

/-- **Talagrand's non-uniform difference concentration inequality** (sharp constant `2`):
if $f(x) \le f(y) + \sum_{i : x_i \ne y_i} w_i(x)$ on $\prod_i \Omega_i$ with $w_i(x) \ge 0$ and
$\sum_i w_i(x)^2 \le c$ (`c > 0`), then for any median $M$ of $f$ and $t \ge 0$,
$\Pr(|f - M| \ge t) \le 2 \exp(-t^2 / (4 c))$. -/
theorem talagrand_nonuniform_product_concentration
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x i, 0 ≤ w x i)
    (hdiff : ∀ x y, f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x, ∑ i, (w x i) ^ 2 ≤ c)
    {M t : ℝ} (hM : ((Measure.pi μ).map f).IsMedian M) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - M|} ≤ 2 * Real.exp (-(t ^ 2) / (4 * c)) :=
  talagrand_nonuniform_product_concentration_on μ (S := fun _ ↦ Set.univ)
    (fun _ ↦ MeasurableSet.univ) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    hf_meas hc (fun x _ i ↦ hw_nn x i) (fun x _ y _ ↦ hdiff x y) (fun x _ ↦ hw_sq x) hM ht

/-- Existential-median form of Talagrand's non-uniform difference concentration inequality:
there exists a median `M` of `(Measure.pi μ).map f` satisfying
`P(t ≤ |f - M|) ≤ 2 * exp (-t^2 / (4 c))` for all `t ≥ 0`. -/
theorem talagrand_nonuniform_product_concentration_exists
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    {w : (∀ i, α i) → ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_nn : ∀ x i, 0 ≤ w x i)
    (hdiff : ∀ x y, f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x, ∑ i, (w x i) ^ 2 ≤ c) :
    ∃ M : ℝ, ((Measure.pi μ).map f).IsMedian M ∧
      ∀ {t : ℝ}, 0 ≤ t →
        (Measure.pi μ).real {x | t ≤ |f x - M|} ≤ 2 * Real.exp (-(t ^ 2) / (4 * c)) := by
  have : IsProbabilityMeasure ((Measure.pi μ).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  refine ⟨((Measure.pi μ).map f).quantile 2⁻¹,
    ((Measure.pi μ).map f).isMedian_quantile_half, fun ht ↦ ?_⟩
  exact talagrand_nonuniform_product_concentration μ hf_meas hc hw_nn hdiff hw_sq
    ((Measure.pi μ).map f).isMedian_quantile_half ht

omit [∀ i, StandardBorelSpace (α i)] in
/-- Boundary `c = 0` case of Talagrand's non-uniform difference inequality: if `w = 0`
(`∑ w^2 ≤ 0`), then `f` is constant, any median of `(Measure.pi μ).map f` equals its value,
and `P(t ≤ |f - M|) = 0` for all `t > 0`. -/
theorem talagrand_nonuniform_product_concentration_c_zero
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {w : (∀ i, α i) → ι → ℝ}
    (hdiff : ∀ x y, f x ≤ f y + ∑ i, Set.indicator {j | x j ≠ y j} (w x) i)
    (hw_sq : ∀ x, ∑ i, (w x i) ^ 2 ≤ 0)
    {M t : ℝ} (hM : ((Measure.pi μ).map f).IsMedian M) (ht : 0 < t) :
    (Measure.pi μ).real {x | t ≤ |f x - M|} = 0 := by
  have hf_const : ∀ x y, f x = f y := fun x y ↦ by
    have hzero : ∀ z i, w z i = 0 := fun z i ↦ by
      have hsq : (w z i) ^ 2 = 0 :=
        le_antisymm ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (w z j))
          (Finset.mem_univ i)).trans (hw_sq z)) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have hle1 := hdiff x y
    have hle2 := hdiff y x
    have hs1 : ∑ i, Set.indicator {j | x j ≠ y j} (w x) i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hzero x i]
    have hs2 : ∑ i, Set.indicator {j | y j ≠ x j} (w y) i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hzero y i]
    linarith
  have hne : Nonempty (∀ i, α i) := by
    by_contra h
    have hemp : (Set.univ : Set (∀ i, α i)) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun ⟨x, _⟩ ↦ h ⟨x⟩
    have hprob := probReal_univ (μ := Measure.pi μ)
    rw [hemp, measureReal_empty] at hprob
    norm_num at hprob
  obtain ⟨x₀⟩ := hne
  have hf_meas : Measurable f := by
    rw [show f = fun _ ↦ f x₀ from funext fun x ↦ hf_const x x₀]
    exact measurable_const
  have hM_eq : f x₀ = M := by
    obtain ⟨hM1, hM2⟩ := (isMedian_map_iff (Measure.pi μ) hf_meas M).mp hM
    have h1 : {x | f x ≤ M}.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty.mp hem, measureReal_empty] at hM1
      norm_num at hM1
    have h2 : {x | M ≤ f x}.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty.mp hem, measureReal_empty] at hM2
      norm_num at hM2
    obtain ⟨y₁, hy₁⟩ := h1
    obtain ⟨y₂, hy₂⟩ := h2
    have hle : f x₀ ≤ M := (hf_const x₀ y₁).symm ▸ hy₁
    have hge : M ≤ f x₀ := (hf_const x₀ y₂).symm ▸ hy₂
    linarith
  have hemp : {x | t ≤ |f x - M|} = ∅ := by
    ext x; simp [hf_const x x₀, hM_eq, ht]
  rw [hemp, measureReal_empty]

/-- Concrete non-vacuity witness for `talagrand_nonuniform_product_concentration` on
`Fin 2 → Bool` with `f x = (if x 0 then 1 else 0) + (if x 1 then 1 else 0)`, `w x i = 1`,
`c = 2`, and `M = 1`. -/
private theorem talagrand_nonuniform_product_finTwo_bool_witness :
    let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true
    have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
    let μ : Fin 2 → Measure Bool := fun _ ↦ ν
    let f : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 1 else 0) + (if x 1 then 1 else 0)
    ((Measure.pi μ).map f).IsMedian 1 ∧
      ∀ {t : ℝ}, 0 ≤ t →
        (Measure.pi μ).real {x | t ≤ |f x - 1|} ≤ 2 * Real.exp (-(t ^ 2) / 8) := by
  intro ν _ μ f
  have hmeas : Measurable f := Measurable.of_discrete
  have hw_nn : ∀ (x : Fin 2 → Bool) (_ : Fin 2), (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have hdiff : ∀ x y : Fin 2 → Bool,
      f x ≤ f y + ∑ i : Fin 2, Set.indicator {j | x j ≠ y j} (fun _ ↦ (1 : ℝ)) i := by
    intro x y
    rw [Fin.sum_univ_two]
    dsimp only [f]
    by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1 <;>
      cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp_all
  have hw_sq : ∀ _ : Fin 2 → Bool, ∑ _ : Fin 2, (1 : ℝ) ^ 2 ≤ 2 := fun _ ↦ by norm_num
  have hle_set : {x : Fin 2 → Bool | f x ≤ 1} = {fun _ ↦ true}ᶜ := by
    ext x
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [f, h0, h1, funext_iff]
  have hge_set : {x : Fin 2 → Bool | 1 ≤ f x} = {fun _ ↦ false}ᶜ := by
    ext x
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [f, h0, h1, funext_iff]
  have hsing_meas : ∀ y : Fin 2 → Bool, (Measure.pi μ).real {y} = 1 / 4 := fun y ↦ by
    have hpi : ({y} : Set (Fin 2 → Bool)) = Set.univ.pi (fun i ↦ ({y i} : Set Bool)) := by
      ext z; simp [funext_iff]
    rw [hpi, Measure.real, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
    have hν : ∀ b : Bool, (ν {b}).toReal = 1 / 2 := fun b ↦ by
      cases b <;> simp [ν, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [hν (y 0), hν (y 1)]
    norm_num
  have hM : ((Measure.pi μ).map f).IsMedian 1 := by
    rw [isMedian_map_iff (Measure.pi μ) hmeas 1, hle_set, hge_set,
      probReal_compl_eq_one_sub (measurableSet_singleton _),
      probReal_compl_eq_one_sub (measurableSet_singleton _),
      hsing_meas _, hsing_meas _]
    norm_num
  refine ⟨hM, fun {t} ht ↦ ?_⟩
  have hconc := talagrand_nonuniform_product_concentration μ hmeas (w := fun _ _ ↦ 1) (c := 2)
    (by norm_num) hw_nn hdiff hw_sq hM ht
  simpa [show (4 : ℝ) * 2 = 8 by norm_num] using hconc

end ProductSpace

end NonUniformConcentration

end ProbabilityTheory
