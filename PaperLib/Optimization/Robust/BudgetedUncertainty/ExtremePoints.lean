module

public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology

/-!
# Budgeted Polytopes: Extreme Points, Enumeration, and Attainment

Extreme-point structure, combinatorial enumeration, and extreme-point linear maximization over
`PaperLib.Optimization.budgetPolytope` and `PaperLib.Optimization.budgetedUncertaintySet`:

1. **Extreme points, integrality, and disjoint binary decomposition**:
   `PaperLib.Optimization.mem_extremePoints_budgetPolytope_iff`,
   `PaperLib.Optimization.mem_extremePoints_budgetPolytope_iff_isBinary_of_int`,
   `PaperLib.Optimization.mem_extremePoints_budgetPolytope_imp_exists_disjoint_binary`,
   `PaperLib.Optimization.mem_budgetPolytope_of_disjoint_binary`, finiteness, counting bounds, and
   Krein--Milman convex-hull representations
   (`PaperLib.Optimization.convexHull_extremePoints_budgetPolytope`,
   `PaperLib.Optimization.convexHull_image_extremePoints_budgetPolytope`).
2. **Coordinatewise maximal extreme points and exact enumeration**:
   `PaperLib.Optimization.maximalBudgetExtremePoints`, exact counting in fractional
   (`PaperLib.Optimization.ncard_maximalBudgetExtremePoints_of_not_int`) and integer
   (`PaperLib.Optimization.ncard_maximalBudgetExtremePoints_of_nat`) budget regimes.
3. **Maximal extreme-point linear maximization**:
   `PaperLib.Optimization.exists_mem_maximalBudgetExtremePoints_isGreatest_of_nonneg`.

## Main definitions

- `PaperLib.Optimization.maximalBudgetExtremePoints`: coordinatewise maximal extreme points of
  `PaperLib.Optimization.budgetPolytope`.

## Main results

- `PaperLib.Optimization.mem_extremePoints_budgetPolytope_iff`,
  `PaperLib.Optimization.mem_extremePoints_budgetPolytope_iff_isBinary_of_int`,
  `PaperLib.Optimization.mem_extremePoints_budgetPolytope_imp_exists_disjoint_binary`,
  `PaperLib.Optimization.mem_budgetPolytope_of_disjoint_binary`,
  `PaperLib.Optimization.finite_extremePoints_budgetPolytope`,
  `PaperLib.Optimization.ncard_extremePoints_budgetPolytope_le`,
  `PaperLib.Optimization.ncard_extremePoints_budgetPolytope_le_of_nat`,
  `PaperLib.Optimization.convexHull_extremePoints_budgetPolytope`,
  `PaperLib.Optimization.convexHull_image_extremePoints_budgetPolytope`.
- `PaperLib.Optimization.maximalBudgetExtremePoints_def`,
  `PaperLib.Optimization.mem_maximalBudgetExtremePoints_iff`,
  `PaperLib.Optimization.card_mul_choose_pred_eq_succ_mul_choose`,
  `PaperLib.Optimization.maximalBudgetExtremePoints_eq_sum_eq_of_lt_card`,
  `PaperLib.Optimization.ncard_maximalBudgetExtremePoints_of_not_int`,
  `PaperLib.Optimization.maximalBudgetExtremePoints_eq_binary_sum_eq_of_nat`,
  `PaperLib.Optimization.ncard_maximalBudgetExtremePoints_of_nat`.
- `PaperLib.Optimization.exists_mem_maximalBudgetExtremePoints_isGreatest_of_nonneg`.

## References

- D. Bertsimas and M. Sim, *The Price of Robustness*, Operations Research 52 (2004), 35--53,
  DOI:10.1287/opre.1030.0065.
- O. El Housni and V. Goyal, *On the Optimality of Affine Policies for Budgeted Uncertainty Sets*,
  Mathematics of Operations Research 46 (2021), 674--711, DOI:10.1287/moor.2020.1082.
* Carolin Bauerhenne, Jonathan Bard, Rainer Kolisch, *Robust Routing and Scheduling of Home
  Healthcare Workers: A Nested Branch-and-Price Approach*, arXiv:2407.06215 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one isBinary_ite)

namespace PaperLib.Optimization

/-! ### Extreme points, integrality, and disjoint binary decomposition -/

section ExtremePoints

variable {ι : Type*}

private lemma exists_int_sum_of_isBinary {s : Finset ι} {δ : ι → ℝ}
    (hbin : ∀ i ∈ s, IsBinary (δ i)) : ∃ m : ℤ, ∑ i ∈ s, δ i = (m : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t hat ih =>
    obtain ⟨m, hm⟩ := ih fun i hi ↦ hbin i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, hm]
    rcases hbin a (Finset.mem_insert_self a t) with ha | ha
    · exact ⟨m, by rw [ha, zero_add]⟩
    · exact ⟨m + 1, by rw [ha]; push_cast; ring⟩

private lemma card_filter_eq_one_eq_sum {s : Finset ι} {δ : ι → ℝ}
    [DecidablePred (fun i ↦ δ i = 1)] (hbin : ∀ i ∈ s, IsBinary (δ i)) :
    ((s.filter fun i ↦ δ i = 1).card : ℝ) = ∑ i ∈ s, δ i := by
  calc ((s.filter fun i ↦ δ i = 1).card : ℝ)
      = ∑ _i ∈ s.filter fun i ↦ δ i = 1, (1 : ℝ) := by simp
    _ = ∑ i ∈ s, if δ i = 1 then (1 : ℝ) else 0 := by rw [Finset.sum_filter]
    _ = ∑ i ∈ s, δ i := Finset.sum_congr rfl fun i hi ↦ by
        rcases hbin i hi with h | h <;> simp [h]

private lemma isBinary_of_ne_unique_frac {δ : ι → ℝ} {i₀ : ι}
    (hbox : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1)
    (huniq : ∀ i j, 0 < δ i → δ i < 1 → 0 < δ j → δ j < 1 → i = j)
    (hi0 : 0 < δ i₀) (hi1 : δ i₀ < 1) {j : ι} (hji : j ≠ i₀) :
    IsBinary (δ j) := by
  rcases (hbox j).1.eq_or_lt with hj0 | hj0
  · exact Or.inl hj0.symm
  · rcases (hbox j).2.eq_or_lt with hj1 | hj1
    · exact Or.inr hj1
    · exact absurd (huniq j i₀ hj0 hj1 hi0 hi1) hji

private lemma isBinary_of_forall_not_frac {δ : ι → ℝ} (hbox : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1)
    (hnofrac : ∀ k, 0 < δ k → 1 ≤ δ k) (k : ι) : IsBinary (δ k) := by
  rcases (hbox k).1.eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm (hbox k).2 (hnofrac k h0))

private lemma eq_zero_of_add_sub_mem_of_mem_extremePoints {s : Set (ι → ℝ)} {δ w : ι → ℝ}
    (hext : δ ∈ s.extremePoints ℝ) (hplus : δ + w ∈ s) (hminus : δ - w ∈ s) :
    w = 0 := by
  have hseg : δ ∈ openSegment ℝ (δ + w) (δ - w) :=
    ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, funext fun k ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have heq : δ + w = δ := hext.2 hplus hminus hseg
  exact funext fun k ↦ by
    have hk := congrFun heq k
    simp only [Pi.add_apply, Pi.zero_apply] at hk ⊢
    linarith

private def affineMapOfBudgetLocal (c_lo d : ι → ℝ) : (ι → ℝ) →ᵃ[ℝ] (ι → ℝ) where
  toFun := fun δ i ↦ c_lo i + d i * δ i
  linear :=
    { toFun := fun δ i ↦ d i * δ i
      map_add' := fun x y ↦ funext fun i ↦ by simp [mul_add]
      map_smul' := fun r x ↦ funext fun i ↦ by simp [mul_left_comm] }
  map_vadd' := fun p v ↦ funext fun i ↦ by simp [vadd_eq_add, mul_add]; ring

variable [Fintype ι]

private lemma eq_of_le_of_sum_le {δ δ' : ι → ℝ} (hle : δ ≤ δ')
    (hsum : ∑ i : ι, δ' i ≤ ∑ i : ι, δ i) : δ' = δ := by
  have hdiff_nonneg : 0 ≤ ∑ i : ι, (δ' i - δ i) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)
  have hdiff_nonpos : ∑ i : ι, (δ' i - δ i) ≤ 0 := by rw [Finset.sum_sub_distrib]; linarith
  have hdiff : ∑ i : ι, (δ' i - δ i) = 0 := le_antisymm hdiff_nonpos hdiff_nonneg
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)).mp hdiff
  exact funext fun i ↦ sub_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma sum_update_eq_add [DecidableEq ι] (δ : ι → ℝ) {i₀ : ι} (hi₀ : δ i₀ = 0) (α : ℝ) :
    ∑ i : ι, Function.update δ i₀ α i = (∑ i : ι, δ i) + α := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h2 : ∑ i ∈ Finset.univ.erase i₀, Function.update δ i₀ α i =
      ∑ i ∈ Finset.univ.erase i₀, δ i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  simp [h2, hi₀, add_comm]

private lemma add_sub_mem_budgetPolytope {Γ : ℝ} {δ w : ι → ℝ}
    (hbox_add : ∀ k, 0 ≤ δ k + w k ∧ δ k + w k ≤ 1)
    (hbox_sub : ∀ k, 0 ≤ δ k - w k ∧ δ k - w k ≤ 1)
    (hsum_add : ∑ k, δ k + ∑ k, w k ≤ Γ) (hsum_sub : ∑ k, δ k - ∑ k, w k ≤ Γ) :
    δ + w ∈ budgetPolytope ι Γ ∧ δ - w ∈ budgetPolytope ι Γ := by
  simp only [mem_budgetPolytope_iff, Pi.add_apply, Pi.sub_apply]
  refine ⟨⟨hbox_add, ?_⟩, ⟨hbox_sub, ?_⟩⟩
  · simpa only [Finset.sum_add_distrib] using hsum_add
  · simpa only [Finset.sum_sub_distrib] using hsum_sub

private lemma eq_of_frac_of_mem_extremePoints_budgetPolytope {Γ : ℝ} {δ : ι → ℝ}
    (hext : δ ∈ (budgetPolytope ι Γ).extremePoints ℝ) {i j : ι}
    (hi0 : 0 < δ i) (hi1 : δ i < 1) (hj0 : 0 < δ j) (hj1 : δ j < 1) : i = j := by
  classical
  have hmem' := mem_budgetPolytope_iff.mp hext.1
  by_contra hij
  let ε : ℝ := min (min (δ i) (1 - δ i)) (min (δ j) (1 - δ j))
  have hε : 0 < ε := lt_min (lt_min hi0 (sub_pos.mpr hi1)) (lt_min hj0 (sub_pos.mpr hj1))
  let w : ι → ℝ := fun k ↦ if k = i then ε else if k = j then -ε else 0
  have hsumw : ∑ k : ι, w k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, w k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      simp [w, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
    simp [w, Ne.symm hij, hrest]
  have ⟨hplus, hminus⟩ := add_sub_mem_budgetPolytope (Γ := Γ) (δ := δ) (w := w)
    (fun k ↦ by
      by_cases hki : k = i
      · subst hki; have h1 : ε ≤ 1 - δ k := (min_le_left _ _).trans (min_le_right _ _)
        simp only [w, ↓reduceIte]; constructor <;> linarith
      · by_cases hkj : k = j
        · subst hkj; have h1 : ε ≤ δ k := (min_le_right _ _).trans (min_le_left _ _)
          simp only [w, hki, ↓reduceIte]; constructor <;> linarith
        · simp only [w, hki, hkj, ↓reduceIte, add_zero]; exact hmem'.1 k)
    (fun k ↦ by
      by_cases hki : k = i
      · subst hki; have h1 : ε ≤ δ k := (min_le_left _ _).trans (min_le_left _ _)
        simp only [w, ↓reduceIte]; constructor <;> linarith
      · by_cases hkj : k = j
        · subst hkj; have h1 : ε ≤ 1 - δ k := (min_le_right _ _).trans (min_le_right _ _)
          simp only [w, hki, ↓reduceIte]; constructor <;> linarith
        · simp only [w, hki, hkj, ↓reduceIte, sub_zero]; exact hmem'.1 k)
    (by linarith [hmem'.2]) (by linarith [hmem'.2])
  have hw0 := congrFun (eq_zero_of_add_sub_mem_of_mem_extremePoints hext hplus hminus) i
  simp only [w, ↓reduceIte, Pi.zero_apply] at hw0; linarith

private lemma sum_eq_of_frac_of_mem_extremePoints_budgetPolytope {Γ : ℝ} {δ : ι → ℝ}
    (hext : δ ∈ (budgetPolytope ι Γ).extremePoints ℝ) {i : ι} (hi0 : 0 < δ i) (hi1 : δ i < 1) :
    ∑ k, δ k = Γ := by
  classical
  have hmem' := mem_budgetPolytope_iff.mp hext.1
  refine le_antisymm hmem'.2 (le_of_not_gt fun hlt ↦ ?_)
  let ε : ℝ := min (min (δ i) (1 - δ i)) (Γ - ∑ k : ι, δ k)
  have hε : 0 < ε := lt_min (lt_min hi0 (sub_pos.mpr hi1)) (sub_pos.mpr hlt)
  let w : ι → ℝ := fun k ↦ if k = i then ε else 0
  have hsumw : ∑ k : ι, w k = ε := by simp [w]
  have ⟨hplus, hminus⟩ := add_sub_mem_budgetPolytope (Γ := Γ) (δ := δ) (w := w)
    (fun k ↦ by
      by_cases hki : k = i
      · subst hki; have h1 : ε ≤ 1 - δ k := (min_le_left _ _).trans (min_le_right _ _)
        simp only [w, ↓reduceIte]; constructor <;> linarith
      · simp only [w, hki, ↓reduceIte, add_zero]; exact hmem'.1 k)
    (fun k ↦ by
      by_cases hki : k = i
      · subst hki; have h1 : ε ≤ δ k := (min_le_left _ _).trans (min_le_left _ _)
        simp only [w, ↓reduceIte]; constructor <;> linarith
      · simp only [w, hki, ↓reduceIte, sub_zero]; exact hmem'.1 k)
    (by linarith [min_le_right (min (δ i) (1 - δ i)) (Γ - ∑ k : ι, δ k)]) (by linarith [hmem'.2])
  have hw0 := congrFun (eq_zero_of_add_sub_mem_of_mem_extremePoints hext hplus hminus) i
  simp only [w, ↓reduceIte, Pi.zero_apply] at hw0; linarith

/-- **Characterization of extreme points of `budgetPolytope ι Γ`**: a point `δ` is an extreme point
of `Δ_Γ` if and only if `δ ∈ Δ_Γ`, at most one coordinate lies strictly inside `(0, 1)`, and
whenever such a fractional coordinate exists the budget constraint is tight (`∑ i, δ i = Γ`). -/
theorem mem_extremePoints_budgetPolytope_iff {Γ : ℝ} {δ : ι → ℝ} :
    δ ∈ (budgetPolytope ι Γ).extremePoints ℝ ↔
      δ ∈ budgetPolytope ι Γ ∧
        (∀ i j, 0 < δ i → δ i < 1 → 0 < δ j → δ j < 1 → i = j) ∧
        ((∃ i, 0 < δ i ∧ δ i < 1) → ∑ i, δ i = Γ) := by
  classical
  refine ⟨fun hext ↦ ⟨hext.1, fun _ _ ↦ eq_of_frac_of_mem_extremePoints_budgetPolytope hext,
    fun ⟨_, hi0, hi1⟩ ↦ sum_eq_of_frac_of_mem_extremePoints_budgetPolytope hext hi0 hi1⟩, ?_⟩
  rintro ⟨hmem, huniq, htight⟩
  have hmem' := mem_budgetPolytope_iff.mp hmem
  refine mem_extremePoints_iff_left.mpr ⟨hmem, fun x hx y hy hseg ↦ ?_⟩
  have hx' := mem_budgetPolytope_iff.mp hx
  have hy' := mem_budgetPolytope_iff.mp hy
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hcoord : ∀ k : ι, a * x k + b * y k = δ k := fun k ↦ by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb k
  have hbin_eq : ∀ k : ι, IsBinary (δ k) → x k = δ k := fun k hk ↦ by
    rcases hk with hk0 | hk1
    · have hax : 0 ≤ a * x k := mul_nonneg ha.le (hx'.1 k).1
      have hby : 0 ≤ b * y k := mul_nonneg hb.le (hy'.1 k).1
      have hsum0 : a * x k + b * y k = 0 := (hcoord k).trans hk0
      exact ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne').trans hk0.symm
    · have hax : 0 ≤ a * (1 - x k) := mul_nonneg ha.le (sub_nonneg.mpr (hx'.1 k).2)
      have hby : 0 ≤ b * (1 - y k) := mul_nonneg hb.le (sub_nonneg.mpr (hy'.1 k).2)
      have hsum0 : a * (1 - x k) + b * (1 - y k) = 0 := by
        have hk' := hcoord k; rw [hk1] at hk'; nlinarith
      have hx1 : 1 - x k = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
      exact (sub_eq_zero.mp hx1).symm.trans hk1.symm
  by_cases hfrac : ∃ i, 0 < δ i ∧ δ i < 1
  · obtain ⟨i₀, hi0, hi1⟩ := hfrac
    have htightEq : ∑ k : ι, δ k = Γ := htight ⟨i₀, hi0, hi1⟩
    have hsum_comb : a * (∑ k : ι, x k) + b * (∑ k : ι, y k) = Γ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ ↦ hcoord k).trans htightEq
    have hsum_x : ∑ k : ι, x k = Γ := by
      have hax : 0 ≤ a * (Γ - ∑ k : ι, x k) := mul_nonneg ha.le (sub_nonneg.mpr hx'.2)
      have hby : 0 ≤ b * (Γ - ∑ k : ι, y k) := mul_nonneg hb.le (sub_nonneg.mpr hy'.2)
      have h0 : a * (Γ - ∑ k : ι, x k) + b * (Γ - ∑ k : ι, y k) = 0 := by
        linear_combination Γ * hab - hsum_comb
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne')).symm
    have hne_eq : ∀ k : ι, k ≠ i₀ → x k = δ k := fun k hki ↦
      hbin_eq k (isBinary_of_ne_unique_frac hmem'.1 huniq hi0 hi1 hki)
    funext k
    by_cases hki : k = i₀
    · subst hki
      have h1 : x k + ∑ j ∈ Finset.univ.erase k, x j = Γ := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ k)]; exact hsum_x
      have h2 : δ k + ∑ j ∈ Finset.univ.erase k, δ j = Γ := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ k)]; exact htightEq
      have h3 : ∑ j ∈ Finset.univ.erase k, x j = ∑ j ∈ Finset.univ.erase k, δ j :=
        Finset.sum_congr rfl fun j hj ↦ hne_eq j (Finset.ne_of_mem_erase hj)
      linarith
    · exact hne_eq k hki
  · push Not at hfrac
    exact funext fun k ↦ hbin_eq k (isBinary_of_forall_not_frac hmem'.1 hfrac k)

/-- **Integer-budget integrality**: when `Γ = (k : ℝ)` for an integer `k : ℤ`, the extreme points
of `budgetPolytope ι (k : ℝ)` are precisely the binary vectors with coordinate sum at most `k`. -/
theorem mem_extremePoints_budgetPolytope_iff_isBinary_of_int {k : ℤ} {δ : ι → ℝ} :
    δ ∈ (budgetPolytope ι (k : ℝ)).extremePoints ℝ ↔
      (∀ i, IsBinary (δ i)) ∧ ∑ i, δ i ≤ (k : ℝ) := by
  classical
  rw [mem_extremePoints_budgetPolytope_iff, mem_budgetPolytope_iff]
  constructor
  · rintro ⟨⟨hbox, hsum⟩, huniq, htight⟩
    refine ⟨fun i ↦ ?_, hsum⟩
    rcases (hbox i).1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · rcases (hbox i).2.eq_or_lt with h1 | h1
      · exact Or.inr h1
      · exfalso
        have hrest : ∀ j ∈ Finset.univ.erase i, IsBinary (δ j) := fun j hj ↦
          isBinary_of_ne_unique_frac hbox huniq h0 h1 (Finset.ne_of_mem_erase hj)
        obtain ⟨m, hm⟩ := exists_int_sum_of_isBinary hrest
        have hsum_split : δ i + (m : ℝ) = (k : ℝ) := by
          rw [← hm, Finset.add_sum_erase _ _ (Finset.mem_univ i), htight ⟨i, h0, h1⟩]
        have hdi : δ i = ((k - m : ℤ) : ℝ) := by push_cast; linarith
        have hpos : (0 : ℤ) < k - m := by exact_mod_cast (hdi ▸ h0)
        have hlt1 : k - m < (1 : ℤ) := by exact_mod_cast (hdi ▸ h1)
        omega
  · rintro ⟨hbin, hsum⟩
    refine ⟨⟨fun i ↦ (hbin i).mem_Icc, hsum⟩, fun i _ hi0 hi1 _ _ ↦ ?_, fun ⟨i, hi0, hi1⟩ ↦ ?_⟩ <;>
      (rcases hbin i with h0 | h1 <;> linarith)

/-- **Disjoint binary decomposition of extreme points**: every extreme point `δ` of
`budgetPolytope ι Γ` decomposes as `δ i = u i + (Γ - ⌊Γ⌋) * v i` with binary `u, v`, disjoint
supports (`u i + v i ≤ 1`), `∑ i, u i ≤ ⌊Γ⌋`, and `∑ i, v i ≤ 1`. -/
theorem mem_extremePoints_budgetPolytope_imp_exists_disjoint_binary {Γ : ℝ}
    {δ : ι → ℝ} (hδ : δ ∈ (budgetPolytope ι Γ).extremePoints ℝ) :
    ∃ u v : ι → ℝ,
      (∀ i, IsBinary (u i)) ∧ (∀ i, IsBinary (v i)) ∧ (∀ i, u i + v i ≤ 1) ∧
      ∑ i, u i ≤ (⌊Γ⌋ : ℝ) ∧ ∑ i, v i ≤ 1 ∧ ∀ i, δ i = u i + (Γ - (⌊Γ⌋ : ℝ)) * v i := by
  classical
  obtain ⟨hmem, huniq, htight⟩ := mem_extremePoints_budgetPolytope_iff.mp hδ
  obtain ⟨hbox, hsum⟩ := mem_budgetPolytope_iff.mp hmem
  by_cases hfrac : ∃ i, 0 < δ i ∧ δ i < 1
  · obtain ⟨i₀, hi0, hi1⟩ := hfrac
    have hrest : ∀ j ∈ Finset.univ.erase i₀, IsBinary (δ j) := fun j hj ↦
      isBinary_of_ne_unique_frac hbox huniq hi0 hi1 (Finset.ne_of_mem_erase hj)
    obtain ⟨m, hm⟩ := exists_int_sum_of_isBinary hrest
    have hsplit : δ i₀ + (m : ℝ) = Γ := by
      rw [← hm, Finset.add_sum_erase _ _ (Finset.mem_univ i₀), htight ⟨i₀, hi0, hi1⟩]
    have hfloor : ⌊Γ⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    let u : ι → ℝ := fun i ↦ if i = i₀ then 0 else δ i
    let v : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
    refine ⟨u, v, fun i ↦ ?_, fun i ↦ isBinary_ite (i = i₀), fun i ↦ ?_, ?_, by simp [v],
      fun i ↦ ?_⟩
    · by_cases hi : i = i₀
      · simp [u, hi]
      · simp only [u, hi, ↓reduceIte]; exact hrest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    · by_cases hi : i = i₀
      · simp [u, v, hi]
      · simp only [u, v, hi, ↓reduceIte, add_zero]; exact (hbox i).2
    · have hsum_u : ∑ i : ι, u i = (m : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have heq : ∑ i ∈ Finset.univ.erase i₀, u i = ∑ i ∈ Finset.univ.erase i₀, δ i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [u, Finset.ne_of_mem_erase hi]
        simp [u, heq, hm]
      rw [hsum_u, hfloor]
    · by_cases hi : i = i₀
      · subst hi; simp only [u, v, ↓reduceIte, zero_add, mul_one]; rw [hfloor]; linarith
      · simp [u, v, hi]
  · push Not at hfrac
    have hbin : ∀ i : ι, IsBinary (δ i) := isBinary_of_forall_not_frac hbox hfrac
    obtain ⟨m, hm⟩ := exists_int_sum_of_isBinary (s := Finset.univ) fun i _ ↦ hbin i
    have hm_le : m ≤ ⌊Γ⌋ := Int.le_floor.mpr (hm ▸ hsum)
    refine ⟨δ, 0, hbin, fun _ ↦ isBinary_zero, fun i ↦ by simp [(hbin i).le_one], ?_, by simp,
      fun i ↦ by simp⟩
    rw [hm]; exact_mod_cast hm_le

/-- Converse of the disjoint binary decomposition: for any `Γ : ℝ` and binary vectors `u, v` with
disjoint supports (`u i + v i ≤ 1`), `∑ i, u i ≤ ⌊Γ⌋`, and `∑ i, v i ≤ 1`, the combination
`fun i ↦ u i + (Γ - ⌊Γ⌋) * v i` belongs to `budgetPolytope ι Γ`. -/
theorem mem_budgetPolytope_of_disjoint_binary {Γ : ℝ} {u v : ι → ℝ}
    (hu : ∀ i, IsBinary (u i)) (hv : ∀ i, IsBinary (v i)) (hdisj : ∀ i, u i + v i ≤ 1)
    (hsum_u : ∑ i, u i ≤ (⌊Γ⌋ : ℝ)) (hsum_v : ∑ i, v i ≤ 1) :
    (fun i ↦ u i + (Γ - (⌊Γ⌋ : ℝ)) * v i) ∈ budgetPolytope ι Γ := by
  rw [mem_budgetPolytope_iff]
  have hfrac0 : 0 ≤ Γ - (⌊Γ⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le Γ)
  have hfrac1 : Γ - (⌊Γ⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one Γ]
  refine ⟨fun i ↦ ⟨add_nonneg (hu i).nonneg (mul_nonneg hfrac0 (hv i).nonneg), ?_⟩, ?_⟩
  · linarith [mul_le_of_le_one_left (hv i).nonneg hfrac1, hdisj i]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [mul_le_of_le_one_right hfrac0 hsum_v]

/-- Sharpness of disjoint support `u i + v i ≤ 1`: on `Fin 2` with `Γ = 3 / 2`, the binary vectors
`u = ![1, 0]` and `v = ![1, 0]` satisfy `∑ u ≤ ⌊Γ⌋` and `∑ v ≤ 1`, yet
`fun i ↦ u i + (Γ - ⌊Γ⌋) * v i` has coordinate `0` equal to `3 / 2 > 1` and therefore leaves
`budgetPolytope (Fin 2) (3 / 2)`. -/
private theorem not_mem_budgetPolytope_without_disjoint_witness :
    let Γ : ℝ := 3 / 2
    let u : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![1, 0]
    (∀ i, IsBinary (u i)) ∧ (∀ i, IsBinary (v i)) ∧
      ∑ i, u i ≤ (⌊Γ⌋ : ℝ) ∧ ∑ i, v i ≤ 1 ∧
      (fun i ↦ u i + (Γ - (⌊Γ⌋ : ℝ)) * v i) ∉ budgetPolytope (Fin 2) Γ := by
  have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp,
    by rw [hfl, Fin.sum_univ_two]; norm_num, by rw [Fin.sum_univ_two]; norm_num, fun hmem ↦ ?_⟩
  have h0 := ((mem_budgetPolytope_iff.mp hmem).1 0).2
  simp only [hfl, Int.cast_one, Matrix.cons_val_zero] at h0; norm_num at h0

/-! ### Finiteness, enumeration bounds, and Krein--Milman representation -/

private noncomputable def extremePointFromDisjoint (Γ : ℝ) (S : Finset ι) (j : Option ι) :
    ι → ℝ :=
  let _ := Classical.decEq ι
  fun i ↦ (if i ∈ S then (1 : ℝ) else 0) + if j = some i then Γ - (⌊Γ⌋ : ℝ) else 0

private lemma extremePoints_budgetPolytope_subset_image_disjoint (Γ : ℝ) :
    (budgetPolytope ι Γ).extremePoints ℝ ⊆
      (fun p : Finset ι × Option ι ↦ extremePointFromDisjoint Γ p.1 p.2) ''
        (((Finset.univ.powerset.filter fun S : Finset ι ↦ S.card ≤ ⌊Γ⌋.toNat) : Set (Finset ι)) ×ˢ
          (Set.univ : Set (Option ι))) := by
  classical
  intro δ hδ
  have hΓ : 0 ≤ Γ := budgetPolytope_nonempty_iff.mp ⟨δ, extremePoints_subset hδ⟩
  obtain ⟨u, v, hu, hv, _hdisj, hsum_u, hsum_v, hdecomp⟩ :=
    mem_extremePoints_budgetPolytope_imp_exists_disjoint_binary hδ
  let S : Finset ι := Finset.univ.filter fun i ↦ u i = 1
  have hS_le : S.card ≤ ⌊Γ⌋.toNat := by
    have hfl0 : (0 : ℤ) ≤ ⌊Γ⌋ := Int.floor_nonneg.mpr hΓ
    have hScard : (S.card : ℝ) = ∑ i : ι, u i :=
      card_filter_eq_one_eq_sum (s := Finset.univ) fun i _ ↦ hu i
    have hcard_int : (S.card : ℤ) ≤ ⌊Γ⌋ := by exact_mod_cast hScard.trans_le hsum_u
    omega
  let T : Finset ι := Finset.univ.filter fun i ↦ v i = 1
  have hT_le : T.card ≤ 1 := by
    have hTcard : (T.card : ℝ) = ∑ i : ι, v i :=
      card_filter_eq_one_eq_sum (s := Finset.univ) fun i _ ↦ hv i
    exact_mod_cast hTcard.trans_le hsum_v
  have hj_exists : ∃ j : Option ι, ∀ i : ι, v i = if j = some i then 1 else 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT_le with h0 | h1
    · refine ⟨none, fun i ↦ ?_⟩
      simp only [reduceCtorEq, ↓reduceIte]
      exact (hv i).eq_zero_of_ne_one fun hvi ↦ by
        have : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty i this
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      refine ⟨some i₀, fun i ↦ ?_⟩
      by_cases hii : i₀ = i
      · subst hii
        have : i₀ ∈ T := by rw [hi₀]; exact Finset.mem_singleton_self i₀
        simp [(Finset.mem_filter.mp this).2]
      · simp only [Option.some.injEq, hii, ↓reduceIte]
        exact (hv i).eq_zero_of_ne_one fun hvi ↦ by
          have : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
          rw [hi₀, Finset.mem_singleton] at this; exact hii this.symm
  obtain ⟨j, hj⟩ := hj_exists
  refine ⟨(S, j), ⟨by simp [hS_le], Set.mem_univ j⟩, funext fun i ↦ ?_⟩
  rw [hdecomp i]
  have hui : (if i ∈ S then (1 : ℝ) else 0) = u i := by rcases hu i with h | h <;> simp [S, h]
  have hvi : (if j = some i then Γ - (⌊Γ⌋ : ℝ) else 0) = (Γ - (⌊Γ⌋ : ℝ)) * v i := by
    rw [hj i]; split_ifs <;> simp
  simp only [extremePointFromDisjoint, hui, hvi]

/-- The set of extreme points of `budgetPolytope ι Γ` is finite. -/
theorem finite_extremePoints_budgetPolytope (Γ : ℝ) :
    ((budgetPolytope ι Γ).extremePoints ℝ).Finite :=
  ((Finset.finite_toSet _).prod Set.finite_univ).image _ |>.subset
    (extremePoints_budgetPolytope_subset_image_disjoint Γ)

private lemma card_powerset_filter_le (m : ℕ) :
    (Finset.univ.powerset.filter fun S : Finset ι ↦ S.card ≤ m).card =
      ∑ k ∈ Finset.range (m + 1), Nat.choose (Fintype.card ι) k := by
  classical
  have hEq : (Finset.univ.powerset.filter fun S : Finset ι ↦ S.card ≤ m) =
      (Finset.range (m + 1)).biUnion fun k ↦ Finset.powersetCard k (Finset.univ : Finset ι) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨S.card, h, rfl⟩, fun ⟨k, hk, hSk⟩ ↦ hSk ▸ hk⟩
  rw [hEq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.card_powersetCard, Finset.card_univ]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun S h1 h2 ↦ hne ?_
    rw [← (Finset.mem_powersetCard.mp h1).2, (Finset.mem_powersetCard.mp h2).2]

/-- Explicit combinatorial upper bound on the number of extreme points of `budgetPolytope ι Γ`:
`ncard (extremePoints ℝ (budgetPolytope ι Γ)) ≤ (|ι| + 1) * ∑_{k=0}^{⌊Γ⌋.toNat} C(|ι|, k)`. -/
theorem ncard_extremePoints_budgetPolytope_le (Γ : ℝ) :
    Set.ncard ((budgetPolytope ι Γ).extremePoints ℝ) ≤
      (Fintype.card ι + 1) *
        ∑ k ∈ Finset.range (⌊Γ⌋.toNat + 1), Nat.choose (Fintype.card ι) k := by
  classical
  let A : Set (Finset ι × Option ι) :=
    ((Finset.univ.powerset.filter fun S : Finset ι ↦ S.card ≤ ⌊Γ⌋.toNat) : Set (Finset ι)) ×ˢ
      (Set.univ : Set (Option ι))
  have hAfin : A.Finite := (Finset.finite_toSet _).prod Set.finite_univ
  calc Set.ncard ((budgetPolytope ι Γ).extremePoints ℝ)
      ≤ Set.ncard ((fun p : Finset ι × Option ι ↦ extremePointFromDisjoint Γ p.1 p.2) '' A) :=
        Set.ncard_le_ncard (extremePoints_budgetPolytope_subset_image_disjoint Γ) (hAfin.image _)
    _ ≤ Set.ncard A := Set.ncard_image_le hAfin
    _ = Set.ncard ((Finset.univ.powerset.filter fun S : Finset ι ↦ S.card ≤ ⌊Γ⌋.toNat :
          Set (Finset ι))) * Set.ncard (Set.univ : Set (Option ι)) := Set.ncard_prod
    _ = (∑ k ∈ Finset.range (⌊Γ⌋.toNat + 1), Nat.choose (Fintype.card ι) k) *
          (Fintype.card ι + 1) := by
        rw [Set.ncard_coe_finset, card_powerset_filter_le, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_option]
    _ = (Fintype.card ι + 1) *
          ∑ k ∈ Finset.range (⌊Γ⌋.toNat + 1), Nat.choose (Fintype.card ι) k := mul_comm _ _

/-- Tighter combinatorial bound for natural-number budgets `Γ = (k₀ : ℝ)`:
`ncard (extremePoints ℝ (budgetPolytope ι (k₀ : ℝ))) ≤ ∑_{k=0}^{k₀} C(|ι|, k)`. -/
theorem ncard_extremePoints_budgetPolytope_le_of_nat (k₀ : ℕ) :
    Set.ncard ((budgetPolytope ι (k₀ : ℝ)).extremePoints ℝ) ≤
      ∑ k ∈ Finset.range (k₀ + 1), Nat.choose (Fintype.card ι) k := by
  classical
  let f : Finset ι → (ι → ℝ) := fun S i ↦ if i ∈ S then 1 else 0
  let B : Finset (Finset ι) := Finset.univ.powerset.filter fun S : Finset ι ↦ S.card ≤ k₀
  have hsub : (budgetPolytope ι (k₀ : ℝ)).extremePoints ℝ ⊆ f '' (B : Set (Finset ι)) := by
    intro δ hδ
    have hδ' : δ ∈ (budgetPolytope ι ((k₀ : ℤ) : ℝ)).extremePoints ℝ := by simpa using hδ
    obtain ⟨hbin, hsum⟩ := mem_extremePoints_budgetPolytope_iff_isBinary_of_int.mp hδ'
    let S : Finset ι := Finset.univ.filter fun i ↦ δ i = 1
    have hScard : (S.card : ℝ) = ∑ i : ι, δ i :=
      card_filter_eq_one_eq_sum (s := Finset.univ) fun i _ ↦ hbin i
    have hSle : S.card ≤ k₀ := by
      have : (S.card : ℝ) ≤ (k₀ : ℝ) := by rw [hScard]; exact_mod_cast hsum
      exact_mod_cast this
    refine ⟨S, by simp [B, hSle], funext fun i ↦ ?_⟩
    rcases hbin i with h | h <;> simp [f, S, h]
  calc Set.ncard ((budgetPolytope ι (k₀ : ℝ)).extremePoints ℝ)
      ≤ Set.ncard (f '' (B : Set (Finset ι))) :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet B).image f)
    _ ≤ Set.ncard (B : Set (Finset ι)) := Set.ncard_image_le (Finset.finite_toSet B)
    _ = ∑ k ∈ Finset.range (k₀ + 1), Nat.choose (Fintype.card ι) k := by
        rw [Set.ncard_coe_finset, card_powerset_filter_le]

/-- **Krein--Milman / Minkowski representation of `budgetPolytope ι Γ`**: the budgeted polytope is
the exact (unclosed) convex hull of its finite set of extreme points. -/
theorem convexHull_extremePoints_budgetPolytope (Γ : ℝ) :
    convexHull ℝ ((budgetPolytope ι Γ).extremePoints ℝ) = budgetPolytope ι Γ := by
  have hclosed : IsClosed (convexHull ℝ ((budgetPolytope ι Γ).extremePoints ℝ)) :=
    (finite_extremePoints_budgetPolytope Γ).isClosed_convexHull ℝ
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints (isCompact_budgetPolytope Γ) (convex_budgetPolytope Γ)

/-- **Krein--Milman representation of `budgetedUncertaintySet c_lo d Γ`**: the budgeted uncertainty
set is the convex hull of the affine image of the extreme points of `budgetPolytope ι Γ`. -/
theorem convexHull_image_extremePoints_budgetPolytope (c_lo d : ι → ℝ) (Γ : ℝ) :
    convexHull ℝ ((fun δ i ↦ c_lo i + d i * δ i) '' (budgetPolytope ι Γ).extremePoints ℝ) =
      budgetedUncertaintySet c_lo d Γ := by
  have h1 : (fun δ i ↦ c_lo i + d i * δ i) '' (budgetPolytope ι Γ).extremePoints ℝ =
      affineMapOfBudgetLocal c_lo d '' (budgetPolytope ι Γ).extremePoints ℝ := rfl
  rw [h1, ← (affineMapOfBudgetLocal c_lo d).image_convexHull,
    convexHull_extremePoints_budgetPolytope, budgetedUncertaintySet_def]
  rfl

end ExtremePoints

/-! ### Maximal extreme points and exact combinatorial enumeration -/

section MaximalExtremePoints

/-- Coordinatewise maximal extreme points of `budgetPolytope ι Γ`:
extreme points `δ` such that no extreme point `δ'` strictly dominates `δ` coordinatewise. -/
@[expose] def maximalBudgetExtremePoints (ι : Type*) [Fintype ι] (Γ : ℝ) : Set (ι → ℝ) :=
  {δ ∈ (budgetPolytope ι Γ).extremePoints ℝ |
    ∀ δ' ∈ (budgetPolytope ι Γ).extremePoints ℝ, δ ≤ δ' → δ' = δ}

lemma maximalBudgetExtremePoints_def (ι : Type*) [Fintype ι] (Γ : ℝ) :
    maximalBudgetExtremePoints ι Γ =
      {δ ∈ (budgetPolytope ι Γ).extremePoints ℝ |
        ∀ δ' ∈ (budgetPolytope ι Γ).extremePoints ℝ, δ ≤ δ' → δ' = δ} := rfl

variable {ι : Type*} [Fintype ι]

@[grind =]
lemma mem_maximalBudgetExtremePoints_iff {Γ : ℝ} {δ : ι → ℝ} :
    δ ∈ maximalBudgetExtremePoints ι Γ ↔
      δ ∈ (budgetPolytope ι Γ).extremePoints ℝ ∧
        ∀ δ' ∈ (budgetPolytope ι Γ).extremePoints ℝ, δ ≤ δ' → δ' = δ := Iff.rfl

/-- Combinatorial identity `n * C(n - 1, k) = (k + 1) * C(n, k + 1)` valid for all `n, k : ℕ`
with `k < n`. -/
theorem card_mul_choose_pred_eq_succ_mul_choose {n k : ℕ} (hkn : k < n) :
    n * Nat.choose (n - 1) k = (k + 1) * Nat.choose n (k + 1) := by
  cases n with
  | zero => exact absurd hkn (Nat.not_lt_zero k)
  | succ m => simp only [Nat.add_sub_cancel]; linarith [Nat.add_one_mul_choose_eq m k]

/-- For any `Γ < Fintype.card ι`, the coordinatewise maximal extreme points of
`budgetPolytope ι Γ` are precisely the extreme points with tight budget `∑ i, δ i = Γ`. -/
theorem maximalBudgetExtremePoints_eq_sum_eq_of_lt_card {Γ : ℝ}
    (hΓcard : Γ < (Fintype.card ι : ℝ)) :
    maximalBudgetExtremePoints ι Γ =
      {δ ∈ (budgetPolytope ι Γ).extremePoints ℝ | ∑ i, δ i = Γ} := by
  classical
  ext δ
  simp only [mem_maximalBudgetExtremePoints_iff, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hδ
  obtain ⟨hmem, _huniq, htight⟩ := mem_extremePoints_budgetPolytope_iff.mp hδ
  obtain ⟨hbox, hsum_le⟩ := mem_budgetPolytope_iff.mp hmem
  constructor
  · intro hmax
    refine le_antisymm hsum_le (le_of_not_gt fun hlt ↦ ?_)
    have hbin : ∀ i : ι, IsBinary (δ i) := fun i ↦ by
      rcases (hbox i).1.eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      · rcases (hbox i).2.eq_or_lt with h1 | h1
        · exact Or.inr h1
        · exact absurd (htight ⟨i, h0, h1⟩) hlt.ne
    have hzero : ∃ i₀ : ι, δ i₀ = 0 := by
      by_contra hall; push Not at hall
      have hone : ∀ i : ι, δ i = 1 := fun i ↦ (hbin i).eq_one_of_ne_zero (hall i)
      have hsum : ∑ i : ι, δ i = (Fintype.card ι : ℝ) := by simp [hone]
      linarith
    obtain ⟨i₀, hi₀⟩ := hzero
    let α : ℝ := min 1 (Γ - ∑ i : ι, δ i)
    have hα_pos : 0 < α := lt_min zero_lt_one (sub_pos.mpr hlt)
    have hα_le1 : α ≤ 1 := min_le_left _ _
    let δ' : ι → ℝ := Function.update δ i₀ α
    have hsum' : ∑ i : ι, δ' i = (∑ i : ι, δ i) + α := sum_update_eq_add δ hi₀ α
    have hδ'_mem : δ' ∈ budgetPolytope ι Γ := by
      rw [mem_budgetPolytope_iff]
      refine ⟨fun i ↦ ?_, by linarith [min_le_right (1 : ℝ) (Γ - ∑ k : ι, δ k)]⟩
      by_cases hi : i = i₀
      · subst hi; simp [δ', hα_pos.le, hα_le1]
      · simp only [δ', Function.update_of_ne hi]; exact hbox i
    have hne_bin : ∀ i, 0 < δ' i → δ' i < 1 → i = i₀ := fun i hi0 hi1 ↦ by
      by_contra hne; simp only [δ', Function.update_of_ne hne] at hi0 hi1
      rcases hbin i with h0 | h1 <;> linarith
    have hδ'_ext : δ' ∈ (budgetPolytope ι Γ).extremePoints ℝ := by
      rw [mem_extremePoints_budgetPolytope_iff]
      refine ⟨hδ'_mem, fun i j hi0 hi1 hj0 hj1 ↦ (hne_bin i hi0 hi1).trans (hne_bin j hj0 hj1).symm,
        fun ⟨i, hi0, hi1⟩ ↦ ?_⟩
      have hi' := hne_bin i hi0 hi1; subst hi'
      simp only [δ', Function.update_self] at hi1
      rcases min_cases (1 : ℝ) (Γ - ∑ k : ι, δ k) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hle : δ ≤ δ' := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [δ', hi₀, hα_pos.le]
      · simp [δ', Function.update_of_ne hi]
    have h0 := congrFun (hmax δ' hδ'_ext hle) i₀
    simp only [δ', Function.update_self] at h0; linarith
  · intro hsum δ' hδ' hle
    exact eq_of_le_of_sum_le hle
      (hsum.symm ▸ (mem_budgetPolytope_iff.mp (extremePoints_subset hδ')).2)

private lemma image_fractionalExtremeMap_eq {Γ : ℝ} (hΓ0 : 0 < Γ) (hnotint : ∀ z : ℤ, Γ ≠ (z : ℝ)) :
    let P : Finset (ι × Finset ι) :=
      let _ := Classical.decEq ι
      (Finset.univ.sigma fun i₀ : ι ↦ Finset.powersetCard ⌊Γ⌋.toNat (Finset.univ.erase i₀)).map
        ⟨fun p ↦ (p.1, p.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
    let φ : ι × Finset ι → (ι → ℝ) :=
      let _ := Classical.decEq ι
      fun p i ↦ if i = p.1 then Γ - (⌊Γ⌋ : ℝ) else if i ∈ p.2 then 1 else 0
    φ '' (P : Set (ι × Finset ι)) =
        {δ ∈ (budgetPolytope ι Γ).extremePoints ℝ | ∑ i, δ i = Γ} ∧
      Set.InjOn φ (P : Set (ι × Finset ι)) := by
  classical
  intro P φ
  have hfl_cast : (⌊Γ⌋.toNat : ℝ) = (⌊Γ⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hΓ0.le)
  have hfrac_pos : 0 < Γ - (⌊Γ⌋ : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le Γ) (Ne.symm (hnotint ⌊Γ⌋)))
  have hfrac_lt1 : Γ - (⌊Γ⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one Γ]
  have hmemP : ∀ (i₀ : ι) (S : Finset ι), (i₀, S) ∈ P ↔ i₀ ∉ S ∧ S.card = ⌊Γ⌋.toNat := by
    intro i₀ S
    simp only [P, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨_, _⟩, ⟨hsub, hcard⟩, hEq⟩ ↦ ?_, fun ⟨hnotmem, hcard⟩ ↦ ?_⟩
    · cases hEq; exact ⟨fun hi ↦ (Finset.mem_erase.mp (hsub hi)).1 rfl, hcard⟩
    · refine ⟨⟨i₀, S⟩, ⟨fun j hj ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩, hcard⟩, rfl⟩
      rintro rfl; exact hnotmem hj
  refine ⟨?_, ?_⟩
  · ext δ
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i₀, S⟩, hp, rfl⟩
      obtain ⟨hnotmem, hScard⟩ := (hmemP i₀ S).mp hp
      have hsum : ∑ i : ι, φ (i₀, S) i = Γ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have h2 : ∑ i ∈ Finset.univ.erase i₀, φ (i₀, S) i = (S.card : ℝ) := by
          calc ∑ i ∈ Finset.univ.erase i₀, φ (i₀, S) i
              = ∑ i ∈ Finset.univ.erase i₀, if i ∈ S then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun i hi ↦ by simp [φ, Finset.ne_of_mem_erase hi]
            _ = ∑ i : ι, if i ∈ S then (1 : ℝ) else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; simp [hnotmem]
            _ = (S.card : ℝ) := by simp
        simp only [φ, ↓reduceIte, h2, hScard, hfl_cast]; ring
      refine ⟨mem_extremePoints_budgetPolytope_iff.mpr
        ⟨mem_budgetPolytope_iff.mpr ⟨fun i ↦ ?_, hsum.le⟩,
          fun i j hi0 hi1 hj0 hj1 ↦ ?_, fun _ ↦ hsum⟩, hsum⟩
      · by_cases hi : i = i₀
        · subst hi; simp only [φ, ↓reduceIte]; exact ⟨hfrac_pos.le, hfrac_lt1.le⟩
        · by_cases hiS : i ∈ S <;> simp [φ, hi, hiS]
      · have hne : ∀ k, 0 < φ (i₀, S) k → φ (i₀, S) k < 1 → k = i₀ := fun k hk0 hk1 ↦ by
          by_contra hne; by_cases hkS : k ∈ S <;> simp [φ, hne, hkS] at hk0 hk1
        exact (hne i hi0 hi1).trans (hne j hj0 hj1).symm
    · rintro ⟨hδ, hsum⟩
      obtain ⟨hmem, huniq, _⟩ := mem_extremePoints_budgetPolytope_iff.mp hδ
      obtain ⟨hbox, _⟩ := mem_budgetPolytope_iff.mp hmem
      have hfrac : ∃ i₀ : ι, 0 < δ i₀ ∧ δ i₀ < 1 := by
        by_contra hall; push Not at hall
        obtain ⟨m, hm⟩ := exists_int_sum_of_isBinary (s := Finset.univ)
          fun i _ ↦ isBinary_of_forall_not_frac hbox hall i
        exact hnotint m (hsum.symm.trans hm)
      obtain ⟨i₀, hi0, hi1⟩ := hfrac
      have hrest : ∀ j ∈ Finset.univ.erase i₀, IsBinary (δ j) := fun j hj ↦
        isBinary_of_ne_unique_frac hbox huniq hi0 hi1 (Finset.ne_of_mem_erase hj)
      let S : Finset ι := (Finset.univ.erase i₀).filter fun j ↦ δ j = 1
      have hsplit : δ i₀ + (S.card : ℝ) = Γ := by
        rw [card_filter_eq_one_eq_sum hrest, Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hsum]
      have hfloor_eq : ⌊Γ⌋ = (S.card : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hScard : S.card = ⌊Γ⌋.toNat := by omega
      have hdi0 : δ i₀ = Γ - (⌊Γ⌋ : ℝ) := by rw [hfloor_eq]; push_cast; linarith
      refine ⟨(i₀, S), (hmemP i₀ S).mpr ⟨by simp [S], hScard⟩, funext fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp [φ, hdi0]
      · rcases hrest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) with h | h <;>
          simp [φ, hi, S, h]
  · rintro ⟨i₁, S₁⟩ h1 ⟨i₂, S₂⟩ h2 hEq
    obtain ⟨hn1, _⟩ := (hmemP i₁ S₁).mp h1
    obtain ⟨hn2, _⟩ := (hmemP i₂ S₂).mp h2
    have hi : i₁ = i₂ := by
      by_contra hne; have hval := congrFun hEq i₁
      by_cases hiS : i₁ ∈ S₂ <;> simp only [φ, ↓reduceIte, hne, hiS] at hval <;> linarith
    subst hi; congr 1; ext j
    by_cases hji : j = i₁
    · subst hji; simp [hn1, hn2]
    · have hval := congrFun hEq j
      by_cases h1j : j ∈ S₁ <;> by_cases h2j : j ∈ S₂ <;> simp [φ, hji, h1j, h2j] at hval ⊢

/-- Exact cardinality of `maximalBudgetExtremePoints ι Γ` for non-integer `Γ ∈ (0, |ι|)`:
every maximal extreme point chooses one fractional coordinate `i₀ ∈ ι` (receiving `Γ - ⌊Γ⌋`) and
`⌊Γ⌋.toNat` unit coordinates from `ι \ {i₀}`, yielding
`|ι| * C(|ι| - 1, ⌊Γ⌋.toNat) = (⌊Γ⌋.toNat + 1) * C(|ι|, ⌊Γ⌋.toNat + 1)`. -/
theorem ncard_maximalBudgetExtremePoints_of_not_int {Γ : ℝ}
    (hΓ0 : 0 < Γ) (hΓcard : Γ < (Fintype.card ι : ℝ)) (hnotint : ∀ z : ℤ, Γ ≠ (z : ℝ)) :
    Set.ncard (maximalBudgetExtremePoints ι Γ) =
      Fintype.card ι * Nat.choose (Fintype.card ι - 1) ⌊Γ⌋.toNat ∧
      Fintype.card ι * Nat.choose (Fintype.card ι - 1) ⌊Γ⌋.toNat =
        (⌊Γ⌋.toNat + 1) * Nat.choose (Fintype.card ι) (⌊Γ⌋.toNat + 1) := by
  classical
  have hfl_cast : (⌊Γ⌋.toNat : ℝ) = (⌊Γ⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hΓ0.le)
  have hfl_lt_card : ⌊Γ⌋.toNat < Fintype.card ι := by
    have : (⌊Γ⌋.toNat : ℝ) < (Fintype.card ι : ℝ) := by
      rw [hfl_cast]; exact (Int.floor_le Γ).trans_lt hΓcard
    exact_mod_cast this
  refine ⟨?_, card_mul_choose_pred_eq_succ_mul_choose hfl_lt_card⟩
  rw [maximalBudgetExtremePoints_eq_sum_eq_of_lt_card hΓcard]
  obtain ⟨himg, hinj⟩ := image_fractionalExtremeMap_eq (ι := ι) hΓ0 hnotint
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma]
  calc ∑ i₀ : ι, (Finset.powersetCard ⌊Γ⌋.toNat (Finset.univ.erase i₀)).card
      = ∑ _i₀ : ι, Nat.choose (Fintype.card ι - 1) ⌊Γ⌋.toNat :=
        Finset.sum_congr rfl fun i₀ _ ↦ by
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ]
    _ = Fintype.card ι * Nat.choose (Fintype.card ι - 1) ⌊Γ⌋.toNat := by simp

/-- For an integer budget `Γ = (k : ℝ)` with `k ≤ Fintype.card ι`, the coordinatewise maximal
extreme points of `budgetPolytope ι (k : ℝ)` are precisely the binary vectors of weight `k`. -/
theorem maximalBudgetExtremePoints_eq_binary_sum_eq_of_nat {k : ℕ} (hk : k ≤ Fintype.card ι) :
    maximalBudgetExtremePoints ι (k : ℝ) =
      {δ : ι → ℝ | (∀ i, IsBinary (δ i)) ∧ ∑ i, δ i = (k : ℝ)} := by
  classical
  ext δ
  simp only [mem_maximalBudgetExtremePoints_iff, Set.mem_ofPred_eq]
  have hext_iff : ∀ x : ι → ℝ, x ∈ (budgetPolytope ι (k : ℝ)).extremePoints ℝ ↔
      (∀ i, IsBinary (x i)) ∧ ∑ i, x i ≤ (k : ℝ) := fun x ↦ by
    simpa using mem_extremePoints_budgetPolytope_iff_isBinary_of_int (k := (k : ℤ)) (δ := x)
  rw [hext_iff]
  constructor
  · rintro ⟨⟨hbin, hsum⟩, hmax⟩
    refine ⟨hbin, le_antisymm hsum (le_of_not_gt fun hlt ↦ ?_)⟩
    let S : Finset ι := Finset.univ.filter fun i ↦ δ i = 1
    have hScard : (S.card : ℝ) = ∑ i : ι, δ i :=
      card_filter_eq_one_eq_sum (s := Finset.univ) fun i _ ↦ hbin i
    have hSlt : S.card < k := by exact_mod_cast hScard.trans_lt hlt
    have hex : ∃ i₀ : ι, i₀ ∉ S := by
      by_contra hall; push Not at hall
      have hSlt_card : S.card < Fintype.card ι := hSlt.trans_le hk
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hSlt_card
      exact lt_irrefl _ hSlt_card
    obtain ⟨i₀, hi₀⟩ := hex
    have hdi₀ : δ i₀ = 0 := (hbin i₀).eq_zero_of_ne_one fun h1 ↦
      hi₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h1⟩)
    let δ' : ι → ℝ := Function.update δ i₀ 1
    have hsum' : ∑ i : ι, δ' i = (∑ i : ι, δ i) + 1 := sum_update_eq_add δ hdi₀ 1
    have hδ'_ext : δ' ∈ (budgetPolytope ι (k : ℝ)).extremePoints ℝ := by
      rw [hext_iff]
      refine ⟨fun i ↦ ?_, by rw [hsum', ← hScard]; exact_mod_cast (hSlt : S.card + 1 ≤ k)⟩
      by_cases hi : i = i₀
      · subst hi; simp [δ']
      · simp only [δ', Function.update_of_ne hi]; exact hbin i
    have hle : δ ≤ δ' := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [δ', hdi₀]
      · simp [δ', Function.update_of_ne hi]
    have h0 := congrFun (hmax δ' hδ'_ext hle) i₀
    simp only [δ', Function.update_self, hdi₀] at h0; norm_num at h0
  · rintro ⟨hbin, hsum⟩
    exact ⟨⟨hbin, hsum.le⟩, fun δ' hδ' hle ↦
      eq_of_le_of_sum_le hle (hsum.symm ▸ ((hext_iff δ').mp hδ').2)⟩

/-- Exact cardinality of `maximalBudgetExtremePoints ι (k : ℝ)` for `k : ℕ`, `k ≤ Fintype.card ι`:
there are exactly `Nat.choose (Fintype.card ι) k` maximal extreme points. -/
theorem ncard_maximalBudgetExtremePoints_of_nat {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Set.ncard (maximalBudgetExtremePoints ι (k : ℝ)) = Nat.choose (Fintype.card ι) k := by
  classical
  rw [maximalBudgetExtremePoints_eq_binary_sum_eq_of_nat hk]
  let P : Finset (Finset ι) := Finset.powersetCard k (Finset.univ : Finset ι)
  let φ : Finset ι → (ι → ℝ) := fun S i ↦ if i ∈ S then 1 else 0
  have himg : φ '' (P : Set (Finset ι)) =
      {δ : ι → ℝ | (∀ i, IsBinary (δ i)) ∧ ∑ i, δ i = (k : ℝ)} := by
    ext δ
    simp only [Set.mem_image, Finset.mem_coe, P, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_ofPred_eq]
    refine ⟨fun ⟨S, hScard, hEq⟩ ↦ hEq ▸ ⟨fun i ↦ isBinary_ite (i ∈ S), by simp [φ, hScard]⟩, ?_⟩
    rintro ⟨hbin, hsum⟩
    let S : Finset ι := Finset.univ.filter fun i ↦ δ i = 1
    have hScard_real : (S.card : ℝ) = (k : ℝ) :=
      (card_filter_eq_one_eq_sum (s := Finset.univ) fun i _ ↦ hbin i).trans hsum
    refine ⟨S, by exact_mod_cast hScard_real, funext fun i ↦ ?_⟩
    rcases hbin i with h | h <;> simp [φ, S, h]
  have hinj : Set.InjOn φ (P : Set (Finset ι)) := fun S₁ _ S₂ _ hEq ↦ by
    ext i; have hi := congrFun hEq i
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [φ, h1, h2] at hi ⊢
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ]

end MaximalExtremePoints

/-! ### Maximal extreme-point linear maximization -/

section ExtremeLinearMax

variable {ι : Type*} [Fintype ι]

/-- When `a` is coordinatewise nonnegative and `0 ≤ Γ`, linear maximization over
`budgetPolytope ι Γ` is attained at a coordinatewise maximal extreme point
`δ* ∈ maximalBudgetExtremePoints ι Γ`. -/
theorem exists_mem_maximalBudgetExtremePoints_isGreatest_of_nonneg {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∃ δStar ∈ maximalBudgetExtremePoints ι Γ,
      IsGreatest ((fun δ ↦ ∑ i, a i * δ i) '' budgetPolytope ι Γ) (∑ i, a i * δStar i) := by
  classical
  obtain ⟨δ₀, hδ₀_ext, hδ₀_max⟩ := exists_mem_extremePoints_budgetPolytope_isGreatest hΓ a
  let S : Finset (ι → ℝ) :=
    ((finite_extremePoints_budgetPolytope Γ).toFinset).filter fun δ ↦ δ₀ ≤ δ
  have hSne : S.Nonempty := ⟨δ₀, Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr hδ₀_ext, le_rfl⟩⟩
  obtain ⟨δStar, hδStar_S, hδStar_max⟩ := S.exists_max_image (fun δ ↦ ∑ i : ι, δ i) hSne
  have hδStar_ext : δStar ∈ (budgetPolytope ι Γ).extremePoints ℝ :=
    (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hδStar_S).1
  have hδ₀_le : δ₀ ≤ δStar := (Finset.mem_filter.mp hδStar_S).2
  have hδStar_maximal : δStar ∈ maximalBudgetExtremePoints ι Γ :=
    ⟨hδStar_ext, fun δ' hδ'_ext hle ↦ eq_of_le_of_sum_le hle (hδStar_max δ' (Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr hδ'_ext, hδ₀_le.trans hle⟩))⟩
  have hval_ge : ∑ i : ι, a i * δ₀ i ≤ ∑ i : ι, a i * δStar i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hδ₀_le i) (ha i)
  refine ⟨δStar, hδStar_maximal, ⟨δStar, extremePoints_subset hδStar_ext, rfl⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  exact (hδ₀_max.2 ⟨δ, hδ, rfl⟩).trans hval_ge

end ExtremeLinearMax

/-! ### Nontrivial `Fin 3` witnesses -/

section ExtremeWitnesses

/-- Concrete `Fin 3` witness contrasting fractional budget `Γ = 3 / 2` (which yields `6` maximal
extreme points) with integer budget `Γ = 1` (which yields `3 ≠ 6` maximal extreme points). -/
private theorem fin3_maximalBudgetExtremePoints_witnesses :
    Set.ncard (maximalBudgetExtremePoints (Fin 3) (3 / 2 : ℝ)) = 6 ∧
      Set.ncard (maximalBudgetExtremePoints (Fin 3) (1 : ℝ)) = 3 := by
  have hnotint : ∀ z : ℤ, (3 / 2 : ℝ) ≠ (z : ℝ) := fun z hz ↦ by
    have h2 : (3 : ℝ) = (2 * z : ℤ) := by push_cast; linarith
    have h2z : (3 : ℤ) = 2 * z := by exact_mod_cast h2
    omega
  have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  have h1 := (ncard_maximalBudgetExtremePoints_of_not_int (ι := Fin 3) (Γ := 3 / 2)
    (by norm_num) (by norm_num) hnotint).1
  rw [hfl] at h1
  have h2 := ncard_maximalBudgetExtremePoints_of_nat (ι := Fin 3) (k := 1) (by decide)
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Positive and negative `Fin 3` witnesses for extreme points of `budgetPolytope` and
membership in `budgetedUncertaintySet`. -/
private theorem fin3_budgetPolytope_and_uncertainty_witnesses :
    (![1, (1 / 2 : ℝ), 0] ∈ (budgetPolytope (Fin 3) (3 / 2 : ℝ)).extremePoints ℝ) ∧
      (![(1 / 2 : ℝ), (1 / 2 : ℝ), 0] ∉ (budgetPolytope (Fin 3) (3 / 2 : ℝ)).extremePoints ℝ) ∧
      (![(12 : ℝ), 11, 10] ∈
        budgetedUncertaintySet (fun _ : Fin 3 ↦ (10 : ℝ)) (fun _ : Fin 3 ↦ (2 : ℝ)) (3 / 2 : ℝ)) ∧
      (![(12 : ℝ), 12, 12] ∉ budgetedUncertaintySet
        (fun _ : Fin 3 ↦ (10 : ℝ)) (fun _ : Fin 3 ↦ (2 : ℝ)) (3 / 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_extremePoints_budgetPolytope_iff, mem_budgetPolytope_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_three]; norm_num⟩,
      fun i j hi0 hi1 hj0 hj1 ↦ by fin_cases i <;> fin_cases j <;> simp at hi0 hi1 hj0 hj1 ⊢,
      fun _ ↦ by rw [Fin.sum_univ_three]; norm_num⟩
  · rw [mem_extremePoints_budgetPolytope_iff]
    rintro ⟨_, huniq, _⟩
    exact absurd (huniq 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · rw [mem_budgetedUncertaintySet_iff]
    refine ⟨![1, 1 / 2, 0], ⟨fun i ↦ by fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_three]; norm_num⟩, fun i ↦ by fin_cases i <;> norm_num⟩
  · rw [mem_budgetedUncertaintySet_iff]
    rintro ⟨δ, hδ, hc⟩
    have h0 : δ 0 = 1 := by have := hc 0; norm_num at this; linarith
    have h1 : δ 1 = 1 := by have := hc 1; norm_num at this; linarith
    have h2 : δ 2 = 1 := by have := hc 2; norm_num at this; linarith
    have hsum := hδ.2
    rw [Fin.sum_univ_three, h0, h1, h2] at hsum
    norm_num at hsum

end ExtremeWitnesses

end PaperLib.Optimization
