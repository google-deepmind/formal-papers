/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Probability.StochasticProcess.RandomPowerSeries
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import all PaperLib.Probability.StochasticProcess.RandomPowerSeries
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Data.Nat.Choose.Central

/-!
# Complex Littlewood–Offord Anti-Concentration for Rademacher Sums

This module develops real and complex small-ball anti-concentration inequalities for Rademacher
linear forms on the finite Boolean hypercube `ProbabilityTheory.uniformBoolCubeMeasure` and on the
infinite Rademacher sequence space `ProbabilityTheory.rademacherMeasure`.

## Main declarations

- `ProbabilityTheory.rademacherBoolSign`, `ProbabilityTheory.rademacherBoolSign_def`,
  `ProbabilityTheory.rademacherCoeff_eq`, `ProbabilityTheory.rademacherMeasure_eq_infinitePi`:
  Boolean sign `±1` API and exposed bridges for `ProbabilityTheory.rademacherCoeff` and
  `ProbabilityTheory.rademacherMeasure`.
- `ProbabilityTheory.ncard_boolCube_rademacherSum_mem_le_choose`,
  `ProbabilityTheory.littlewood_offord_real_rademacher_mem_le`,
  `ProbabilityTheory.littlewood_offord_real_rademacher_Ico_le`,
  `ProbabilityTheory.littlewood_offord_real_rademacher_Ioc_le`,
  `ProbabilityTheory.littlewood_offord_real_rademacher_abs_sub_lt_le`,
  `ProbabilityTheory.littlewood_offord_real_rademacher_abs_sub_le_one`:
  Sperner anti-concentration bounds for real `±1` Rademacher sums falling into intervals of width
  `< 2 r` and radius-`1` balls under step lower bound `1 / √2`.
- `ProbabilityTheory.littlewood_offord_complex_ball_le`,
  `ProbabilityTheory.littlewood_offord_complex_ball_le_of_le`,
  `ProbabilityTheory.littlewood_offord_complex_ball_smul_le_of_le`:
  complex Littlewood–Offord small-ball inequalities with bound `2 √2 / √(|S| + 1)`.
- `ProbabilityTheory.measurePreserving_restrict_rademacherMeasure`,
  `ProbabilityTheory.rademacherSplitEquiv`,
  `ProbabilityTheory.measurePreserving_rademacherSplitEquiv`,
  `ProbabilityTheory.rademacherMeasure_complex_ball_le`,
  `ProbabilityTheory.rademacherMeasure_complex_ball_sub_measurable_le`,
  `ProbabilityTheory.rademacherMeasure_complex_ball_sub_prefix_le`,
  `ProbabilityTheory.rademacherMeasure_tsum_complex_ball_le`:
  finite-coordinate projections and block-splitting of `ProbabilityTheory.rademacherMeasure`,
  yielding conditioned complex Littlewood–Offord bounds for finite blocks and convergent infinite
  Rademacher series.
- `ProbabilityTheory.littlewood_offord_complex_fin2_witness`,
  `ProbabilityTheory.littlewood_offord_complex_zero_sharpness_witness`,
  `ProbabilityTheory.rademacherMeasure_complex_ball_sub_measurable_witness`:
  concrete `[Nontrivial]` positive and hypothesis-sharpness witnesses.

## References

* Marcus Michelen, Oren Yakir, *Dragon curves in Littlewood roots*, arXiv:2606.25440 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal Finset

/-! ### 1. Rademacher Boolean sign and sequence bridges -/

section RademacherSign

/-- Symmetric Rademacher sign `±1` associated with a Boolean value: `1` for `true` and `-1` for
`false`. -/
@[expose] def rademacherBoolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `ProbabilityTheory.rademacherBoolSign`. -/
theorem rademacherBoolSign_def (b : Bool) :
    rademacherBoolSign b = if b then 1 else -1 :=
  rfl

@[simp, grind =]
theorem rademacherBoolSign_true : rademacherBoolSign true = 1 :=
  rfl

@[simp, grind =]
theorem rademacherBoolSign_false : rademacherBoolSign false = -1 :=
  rfl

@[simp, grind =]
theorem rademacherBoolSign_not (b : Bool) :
    rademacherBoolSign (!b) = -rademacherBoolSign b := by
  cases b <;> simp

@[simp]
theorem abs_rademacherBoolSign (b : Bool) : |rademacherBoolSign b| = 1 := by
  cases b <;> norm_num

@[simp]
theorem rademacherBoolSign_sq (b : Bool) : rademacherBoolSign b ^ 2 = 1 := by
  cases b <;> norm_num

@[simp]
theorem rademacherBoolSign_ne_zero (b : Bool) : rademacherBoolSign b ≠ 0 := by
  cases b <;> norm_num

/-- Multiplication by `rademacherBoolSign b` matches the conditional `if b then 1 else -1`. -/
theorem rademacherBoolSign_mul_eq_ite (b : Bool) (x : ℝ) :
    rademacherBoolSign b * x = (if b then (1 : ℝ) else -1) * x := by
  cases b <;> simp

/-- Real scalar multiplication by `rademacherBoolSign b` on `ℂ` matches multiplication by
`if b then (1 : ℂ) else -1`. -/
theorem rademacherBoolSign_smul_complex (b : Bool) (c : ℂ) :
    rademacherBoolSign b • c = (if b then (1 : ℂ) else -1) * c := by
  cases b <;> simp

/-- Explicit conditional formula for `ProbabilityTheory.rademacherCoeff`. -/
theorem rademacherCoeff_eq (j : ℕ) (ω : ℕ → Bool) :
    rademacherCoeff j ω = if ω j then (1 : ℂ) else -1 := by
  exact rfl

/-- Bridge expressing `ProbabilityTheory.rademacherCoeff` via `rademacherBoolSign`. -/
theorem rademacherCoeff_eq_ofReal (j : ℕ) (ω : ℕ → Bool) :
    rademacherCoeff j ω = ((rademacherBoolSign (ω j) : ℝ) : ℂ) := by
  rw [rademacherCoeff_eq, rademacherBoolSign_def]
  cases ω j <;> simp

@[simp]
theorem norm_rademacherCoeff (j : ℕ) (ω : ℕ → Bool) : ‖rademacherCoeff j ω‖ = 1 := by
  rw [rademacherCoeff_eq]
  cases ω j <;> norm_num

/-- Each coordinate `rademacherCoeff j` is Borel measurable on `ℕ → Bool`. -/
theorem rademacherCoeff_measurable (j : ℕ) : Measurable (rademacherCoeff j) := by
  have hfun : rademacherCoeff j = fun ω ↦ if ω j then (1 : ℂ) else -1 := by
    ext ω; exact rademacherCoeff_eq j ω
  rw [hfun]
  exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℂ) else -1)).comp
    (measurable_pi_apply j)

/-- Explicit infinite-product representation of `ProbabilityTheory.rademacherMeasure`. -/
theorem rademacherMeasure_eq_infinitePi :
    rademacherMeasure =
      Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by
  exact rfl

/-- The Rademacher coordinate sequence `rademacherCoeff` is mutually independent under
`rademacherMeasure`. -/
theorem rademacherCoeff_iIndepFun : iIndepFun rademacherCoeff rademacherMeasure := by
  rw [rademacherMeasure_eq_infinitePi]
  have hfun : rademacherCoeff = fun j ω ↦ if ω j then (1 : ℂ) else -1 := by
    ext j ω; exact rademacherCoeff_eq j ω
  rw [hfun]
  exact (iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)).comp
    (fun _ (b : Bool) ↦ if b then (1 : ℂ) else -1) fun _ ↦ measurable_of_countable _

end RademacherSign

/-! ### 2. Real Rademacher small-ball bounds via Sperner's theorem -/

section RealRademacher

private lemma rademacherBoolSign_sum_sub_of_subset {ι : Type*} [Fintype ι]
    {S : Finset ι} {v : ι → ℝ} {r : ℝ} (hr : 0 < r) (hv : ∀ j ∈ S, r ≤ |v j|)
    {x₁ x₂ : ι → Bool} (houtside : ∀ j ∉ S, x₁ j = x₂ j)
    (hsub : Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x₁ j.val else !x₁ j.val) ⊂
      Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x₂ j.val else !x₂ j.val)) :
    2 * r ≤ (∑ j, rademacherBoolSign (x₂ j) * v j) - ∑ j, rademacherBoolSign (x₁ j) * v j := by
  classical
  let A := Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x₁ j.val else !x₁ j.val)
  let B := Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x₂ j.val else !x₂ j.val)
  change A ⊂ B at hsub
  have hdiff :
      (∑ j, rademacherBoolSign (x₂ j) * v j) - (∑ j, rademacherBoolSign (x₁ j) * v j) =
        ∑ j : S, (rademacherBoolSign (x₂ j.val) - rademacherBoolSign (x₁ j.val)) * v j.val := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have hzero : ∑ j ∈ Finset.univ.filter (· ∉ S),
        (rademacherBoolSign (x₂ j) * v j - rademacherBoolSign (x₁ j) * v j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [houtside j (Finset.mem_filter.mp hj).2, sub_self]
    rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  have hterm : ∀ j : S,
      (rademacherBoolSign (x₂ j.val) - rademacherBoolSign (x₁ j.val)) * v j.val =
        if j ∈ B \ A then 2 * |v j.val| else 0 := by
    intro j
    have hvne : v j.val ≠ 0 := abs_pos.mp (hr.trans_le (hv j.val j.property))
    have hjAB : j ∈ A → j ∈ B := fun h ↦ hsub.subset h
    by_cases hpos : 0 < v j.val
    · have hjA : j ∈ A ↔ x₁ j.val = true := by simp [A, hpos]
      have hjB : j ∈ B ↔ x₂ j.val = true := by simp [B, hpos]
      cases hx₁ : x₁ j.val <;> cases hx₂ : x₂ j.val
      · simp [hjA, hjB, hx₁, hx₂]
      · have hmem : j ∈ B \ A := Finset.mem_sdiff.mpr ⟨hjB.mpr hx₂, by simp [hjA, hx₁]⟩
        simp only [hmem, ↓reduceIte, rademacherBoolSign_false, rademacherBoolSign_true]
        rw [abs_of_pos hpos]
        ring
      · exfalso; exact absurd (hjAB (hjA.mpr hx₁)) (by simp [hjB, hx₂])
      · simp [hjA, hjB, hx₁, hx₂]
    · have hneg : v j.val < 0 := lt_of_le_of_ne (not_lt.mp hpos) hvne
      have hjA : j ∈ A ↔ x₁ j.val = false := by simp [A, hpos]
      have hjB : j ∈ B ↔ x₂ j.val = false := by simp [B, hpos]
      cases hx₁ : x₁ j.val <;> cases hx₂ : x₂ j.val
      · simp [hjA, hjB, hx₁, hx₂]
      · exfalso; exact absurd (hjAB (hjA.mpr hx₁)) (by simp [hjB, hx₂])
      · have hmem : j ∈ B \ A := Finset.mem_sdiff.mpr ⟨hjB.mpr hx₂, by simp [hjA, hx₁]⟩
        simp only [hmem, ↓reduceIte, rademacherBoolSign_false, rademacherBoolSign_true]
        rw [abs_of_neg hneg]
        ring
      · simp [hjA, hjB, hx₁, hx₂]
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilter : Finset.univ.filter (· ∈ B \ A) = B \ A := by ext j; simp
  rw [hfilter]
  obtain ⟨j₀, hj₀B, hj₀A⟩ := (Finset.ssubset_iff_of_subset hsub.subset).mp hsub
  have hj₀ : j₀ ∈ B \ A := Finset.mem_sdiff.mpr ⟨hj₀B, hj₀A⟩
  have hle : 2 * r ≤ 2 * |v j₀.val| := mul_le_mul_of_nonneg_left (hv j₀.val j₀.property) zero_le_two
  exact hle.trans (Finset.single_le_sum (fun j _ ↦ mul_nonneg zero_le_two (abs_nonneg
      (v j.val))) hj₀)

/-- Sperner counting bound for real Rademacher sums landing in any set `P` of diameter strictly
less than `2 * r`, when `∀ j ∈ S, r ≤ |v j|` with `0 < r`. -/
theorem ncard_boolCube_rademacherSum_mem_le_choose {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → ℝ) {r : ℝ} (hr : 0 < r) (hv : ∀ j ∈ S, r ≤ |v j|)
    {P : Set ℝ} (hP : ∀ u ∈ P, ∀ w ∈ P, w - u < 2 * r) :
    {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ P}.ncard ≤
      2 ^ (Fintype.card ι - S.card) * S.card.choose (S.card / 2) := by
  classical
  let T : Finset (ι → Bool) :=
    Finset.univ.filter (fun x ↦ (∑ j, rademacherBoolSign (x j) * v j) ∈ P)
  have hTcard : {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ P}.ncard = T.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [T]
  rw [hTcard]
  let outside : (ι → Bool) → ({j : ι // j ∉ S} → Bool) := fun x j ↦ x j.val
  let toSubset : (ι → Bool) → Finset S :=
    fun x ↦ Finset.univ.filter (fun j : S ↦ if 0 < v j.val then x j.val else !x j.val)
  have hfiber : ∀ y : {j : ι // j ∉ S} → Bool,
      (T.filter (fun x ↦ outside x = y)).card ≤ S.card.choose (S.card / 2) := by
    intro y
    let Ty := T.filter (fun x ↦ outside x = y)
    have hinj : Set.InjOn toSubset (Ty : Set (ι → Bool)) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      ext j
      by_cases hj : j ∈ S
      · have hjmem := Finset.ext_iff.mp hEq ⟨j, hj⟩
        simp only [toSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
        split_ifs at hjmem with hpos
        · cases hx₁ : x₁ j <;> cases hx₂ : x₂ j <;> simp_all
        · exact Bool.not_inj (by simpa using hjmem)
      · have hy₁ : outside x₁ = y := (Finset.mem_filter.mp hx₁).2
        have hy₂ : outside x₂ = y := (Finset.mem_filter.mp hx₂).2
        exact congrFun (hy₁.trans hy₂.symm) ⟨j, hj⟩
    have hanti :
        IsAntichain (· ⊆ ·) ((Ty.image toSubset : Finset (Finset S)) : Set (Finset S)) := by
      intro A hA B hB hne hAB
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        T, Ty] at hA hB
      obtain ⟨x₁, ⟨⟨_, hx₁mem⟩, hy₁⟩, rfl⟩ := hA
      obtain ⟨x₂, ⟨⟨_, hx₂mem⟩, hy₂⟩, rfl⟩ := hB
      have houtside : ∀ j ∉ S, x₁ j = x₂ j := fun j hj ↦
        congrFun (hy₁.trans hy₂.symm) ⟨j, hj⟩
      have hge := rademacherBoolSign_sum_sub_of_subset hr hv houtside (lt_of_le_of_ne hAB hne)
      have hlt := hP _ hx₁mem _ hx₂mem
      linarith
    rw [← Finset.card_image_of_injOn hinj]
    simpa [Fintype.card_coe] using hanti.sperner
  calc T.card
    _ = ∑ y : {j : ι // j ∉ S} → Bool, (T.filter (fun x ↦ outside x = y)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (outside x))]
    _ ≤ ∑ _ : {j : ι // j ∉ S} → Bool, S.card.choose (S.card / 2) :=
      Finset.sum_le_sum fun y _ ↦ hfiber y
    _ = 2 ^ (Fintype.card ι - S.card) * S.card.choose (S.card / 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
      have hcard_compl : Fintype.card {j : ι // j ∉ S} = Fintype.card ι - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      rw [hcard_compl]

/-- Unconditional square-root counting bound for real Rademacher sums in any set `P` of diameter
`< 2 * r`, with `∀ j ∈ S, r ≤ |v j|` and `0 < r`. -/
theorem sqrt_add_one_mul_ncard_boolCube_rademacherSum_mem_le {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → ℝ) {r : ℝ} (hr : 0 < r) (hv : ∀ j ∈ S, r ≤ |v j|)
    {P : Set ℝ} (hP : ∀ u ∈ P, ∀ w ∈ P, w - u < 2 * r) :
    Real.sqrt (S.card + 1) *
        ({x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ P}.ncard : ℝ) ≤
      2 ^ Fintype.card ι := by
  have hm_le : S.card ≤ Fintype.card ι := S.card_le_univ
  have hcount :
      ({x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ P}.ncard : ℝ) ≤
        2 ^ (Fintype.card ι - S.card) * (S.card.choose (S.card / 2) : ℝ) := by
    exact_mod_cast ncard_boolCube_rademacherSum_mem_le_choose S v hr hv hP
  have hbinom : (S.card.choose (S.card / 2) : ℝ) * Real.sqrt (S.card + 1) ≤ 2 ^ S.card :=
    Nat.choose_middle_mul_sqrt_le_two_pow S.card
  calc Real.sqrt ((S.card : ℝ) + 1) *
        ({x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ P}.ncard : ℝ)
    _ ≤ Real.sqrt ((S.card : ℝ) + 1) *
          (2 ^ (Fintype.card ι - S.card) * (S.card.choose (S.card / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount (Real.sqrt_nonneg _)
    _ = 2 ^ (Fintype.card ι - S.card) *
          ((S.card.choose (S.card / 2) : ℝ) * Real.sqrt (S.card + 1)) := by
      ring
    _ ≤ 2 ^ (Fintype.card ι - S.card) * 2 ^ S.card :=
      mul_le_mul_of_nonneg_left hbinom (by positivity)
    _ = 2 ^ Fintype.card ι := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]

/-- Probability bound for a real Rademacher sum landing in any set `P` of diameter `< 2 * r`
under `uniformBoolCubeMeasure ι`. -/
theorem littlewood_offord_real_rademacher_mem_le {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → ℝ) {r : ℝ} (hr : 0 < r) (hv : ∀ j ∈ S, r ≤ |v j|)
    {P : Set ℝ} (hP : ∀ u ∈ P, ∀ w ∈ P, w - u < 2 * r) :
    (uniformBoolCubeMeasure ι).real {x | (∑ j, rademacherBoolSign (x j) * v j) ∈ P} ≤
      1 / Real.sqrt (S.card + 1) := by
  rw [uniformBoolCubeMeasure_real_apply, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [one_mul, mul_comm] using sqrt_add_one_mul_ncard_boolCube_rademacherSum_mem_le S v hr hv hP

private lemma rademacher_ite_sum_eq_boolSign {ι : Type*} [Fintype ι]
    (x : ι → Bool) (v : ι → ℝ) :
    (∑ j, (if x j then (1 : ℝ) else -1) * v j) = ∑ j, rademacherBoolSign (x j) * v j := by
  refine Finset.sum_congr rfl fun j _ ↦ (rademacherBoolSign_mul_eq_ite (x j) (v j)).symm

/-- Half-open interval `[a, b)` small-ball bound for real Rademacher sums when `b - a < 2 * r`
and `∀ j ∈ S, r ≤ |v j|` (`0 < r`). -/
theorem littlewood_offord_real_rademacher_Ico_le {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → ℝ) {r : ℝ} (hr : 0 < r) (hv : ∀ j ∈ S, r ≤ |v j|)
    {a b : ℝ} (hab : b - a < 2 * r) :
    (uniformBoolCubeMeasure ι).real
        {x | a ≤ (∑ j, (if x j then (1 : ℝ) else -1) * v j) ∧
          (∑ j, (if x j then (1 : ℝ) else -1) * v j) < b} ≤
      1 / Real.sqrt (S.card + 1) := by
  have heq :
      {x : ι → Bool | a ≤ (∑ j, (if x j then (1 : ℝ) else -1) * v j) ∧
          (∑ j, (if x j then (1 : ℝ) else -1) * v j) < b} =
        {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Ico a b} := by
    ext x
    simp_rw [rademacher_ite_sum_eq_boolSign]
    simp
  rw [heq]
  exact littlewood_offord_real_rademacher_mem_le S v hr hv
    fun u hu w hw ↦ by linarith [hu.1, hw.2]

/-- Half-open interval `(a, b]` small-ball bound for real Rademacher sums when `b - a < 2 * r`
and `∀ j ∈ S, r ≤ |v j|` (`0 < r`). -/
theorem littlewood_offord_real_rademacher_Ioc_le {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → ℝ) {r : ℝ} (hr : 0 < r) (hv : ∀ j ∈ S, r ≤ |v j|)
    {a b : ℝ} (hab : b - a < 2 * r) :
    (uniformBoolCubeMeasure ι).real
        {x | a < (∑ j, (if x j then (1 : ℝ) else -1) * v j) ∧
          (∑ j, (if x j then (1 : ℝ) else -1) * v j) ≤ b} ≤
      1 / Real.sqrt (S.card + 1) := by
  have heq :
      {x : ι → Bool | a < (∑ j, (if x j then (1 : ℝ) else -1) * v j) ∧
          (∑ j, (if x j then (1 : ℝ) else -1) * v j) ≤ b} =
        {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Ioc a b} := by
    ext x
    simp_rw [rademacher_ite_sum_eq_boolSign]
    simp
  rw [heq]
  exact littlewood_offord_real_rademacher_mem_le S v hr hv
    fun u hu w hw ↦ by linarith [hu.1, hw.2]

/-- Open interval `|s(x) - a| < r` small-ball bound for real Rademacher sums when
`∀ j ∈ S, r ≤ |v j|` (`0 < r`). -/
theorem littlewood_offord_real_rademacher_abs_sub_lt_le {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → ℝ) {r : ℝ} (hr : 0 < r) (hv : ∀ j ∈ S, r ≤ |v j|) (a : ℝ) :
    (uniformBoolCubeMeasure ι).real
        {x | |(∑ j, (if x j then (1 : ℝ) else -1) * v j) - a| < r} ≤
      1 / Real.sqrt (S.card + 1) := by
  have heq :
      {x : ι → Bool | |(∑ j, (if x j then (1 : ℝ) else -1) * v j) - a| < r} =
        {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Ioo (a - r) (a + r)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, rademacher_ite_sum_eq_boolSign, abs_sub_lt_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [heq]
  exact littlewood_offord_real_rademacher_mem_le S v hr hv
    fun u hu w hw ↦ by linarith [hu.1, hw.2]

/-- Closed unit-ball bound for real Rademacher sums: when `1 / √2 ≤ |v j|` for all `j ∈ S`,
`P(|∑ (±1) v_j - ζ| ≤ 1) ≤ 2 / √(|S| + 1)` by covering `[ζ - 1, ζ + 1]` with two intervals of
length `1 < √2`. -/
theorem littlewood_offord_real_rademacher_abs_sub_le_one {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → ℝ) (hv : ∀ j ∈ S, 1 / Real.sqrt 2 ≤ |v j|) (ζ : ℝ) :
    (uniformBoolCubeMeasure ι).real
        {x | |(∑ j, (if x j then (1 : ℝ) else -1) * v j) - ζ| ≤ 1} ≤
      2 / Real.sqrt (S.card + 1) := by
  have hr : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have htwo_r : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    simp [sq]
  have h1 : (ζ - (ζ - 1)) < 2 * (1 / Real.sqrt 2) := by rw [htwo_r]; linarith
  have h2 : ((ζ + 1) - ζ) < 2 * (1 / Real.sqrt 2) := by rw [htwo_r]; linarith
  have hunion :
      {x : ι → Bool | |(∑ j, (if x j then (1 : ℝ) else -1) * v j) - ζ| ≤ 1} ⊆
        {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Ico (ζ - 1) ζ} ∪
        {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Icc ζ (ζ + 1)} := by
    intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc,
      ← rademacher_ite_sum_eq_boolSign]
    have hx' : ζ - 1 ≤ (∑ j, (if x j then (1 : ℝ) else -1) * v j) ∧
        (∑ j, (if x j then (1 : ℝ) else -1) * v j) ≤ ζ + 1 := by
      have habs := abs_le.mp (show |(∑ j, (if x j then (1 : ℝ) else -1) * v j) - ζ| ≤ 1 from hx)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    rcases lt_or_ge (∑ j, (if x j then (1 : ℝ) else -1) * v j) ζ with hlt | hge
    · exact Or.inl ⟨hx'.1, hlt⟩
    · exact Or.inr ⟨hge, hx'.2⟩
  have hmono := measureReal_mono hunion (measure_ne_top (uniformBoolCubeMeasure ι) _)
  have hsubadd := measureReal_union_le (μ := uniformBoolCubeMeasure ι)
    {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Ico (ζ - 1) ζ}
    {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Icc ζ (ζ + 1)}
  have hb1 : (uniformBoolCubeMeasure ι).real
      {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Ico (ζ - 1) ζ} ≤
      1 / Real.sqrt (S.card + 1) :=
    littlewood_offord_real_rademacher_mem_le S v hr hv
      fun u hu w hw ↦ by linarith [hu.1, hw.2]
  have hb2 : (uniformBoolCubeMeasure ι).real
      {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Icc ζ (ζ + 1)} ≤
      1 / Real.sqrt (S.card + 1) :=
    littlewood_offord_real_rademacher_mem_le S v hr hv
      fun u hu w hw ↦ by linarith [hu.1, hw.2]
  calc (uniformBoolCubeMeasure ι).real
        {x | |(∑ j, (if x j then (1 : ℝ) else -1) * v j) - ζ| ≤ 1}
    _ ≤ (uniformBoolCubeMeasure ι).real
          ({x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Ico (ζ - 1) ζ} ∪
            {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Icc ζ (ζ + 1)}) := hmono
    _ ≤ (uniformBoolCubeMeasure ι).real
          {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Ico (ζ - 1) ζ} +
        (uniformBoolCubeMeasure ι).real
          {x : ι → Bool | (∑ j, rademacherBoolSign (x j) * v j) ∈ Set.Icc ζ (ζ + 1)} := hsubadd
    _ ≤ 1 / Real.sqrt (S.card + 1) + 1 / Real.sqrt (S.card + 1) := add_le_add hb1 hb2
    _ = 2 / Real.sqrt (S.card + 1) := by ring

end RealRademacher

/-! ### 3. Complex Littlewood–Offord small-ball inequalities -/

section ComplexLittlewoodOfford

private lemma sum_ite_complex_re {ι : Type*} [Fintype ι] (x : ι → Bool) (c : ι → ℂ) :
    (∑ j, (if x j then (1 : ℂ) else -1) * c j).re =
      ∑ j, (if x j then (1 : ℝ) else -1) * (c j).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases x j <;> simp

private lemma sum_ite_complex_im {ι : Type*} [Fintype ι] (x : ι → Bool) (c : ι → ℂ) :
    (∑ j, (if x j then (1 : ℂ) else -1) * c j).im =
      ∑ j, (if x j then (1 : ℝ) else -1) * (c j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases x j <;> simp

private lemma inv_sqrt_add_one_le_sqrt_two_div {m n : ℕ} (hmn : n ≤ 2 * m) :
    (2 : ℝ) / Real.sqrt (m + 1) ≤ 2 * Real.sqrt 2 / Real.sqrt (n + 1) := by
  have hm_pos : 0 < Real.sqrt ((m : ℝ) + 1) := by positivity
  have hn_pos : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ hm_pos hn_pos]
  have hle : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by
    have hmnR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hmn
    linarith
  have hsqrt : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) := by
    calc Real.sqrt ((n : ℝ) + 1)
      _ ≤ Real.sqrt (2 * ((m : ℝ) + 1)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) := Real.sqrt_mul zero_le_two _
  calc 2 * Real.sqrt ((n : ℝ) + 1)
    _ ≤ 2 * (Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hsqrt zero_le_two
    _ = 2 * Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) := by ring

/-- **Complex Littlewood–Offord small-ball inequality** (unit scale): if `1 ≤ ‖c j‖` for all
`j ∈ S`, then for any `ζ : ℂ`,
`(uniformBoolCubeMeasure ι).real {x | ‖(∑ j, (±1) * c j) - ζ‖ ≤ 1} ≤ 2 √2 / √(|S| + 1)`. -/
theorem littlewood_offord_complex_ball_le {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (S : Finset ι) (ζ : ℂ) (hc : ∀ j ∈ S, 1 ≤ ‖c j‖) :
    (uniformBoolCubeMeasure ι).real
        {x | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - ζ‖ ≤ 1} ≤
      2 * Real.sqrt 2 / Real.sqrt (S.card + 1) := by
  classical
  let Sre : Finset ι := S.filter (fun j ↦ 1 / Real.sqrt 2 ≤ |(c j).re|)
  let Sim : Finset ι := S.filter (fun j ↦ 1 / Real.sqrt 2 ≤ |(c j).im|)
  have hcov : S ⊆ Sre ∪ Sim := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot
    push Not at hnot
    have hre : |(c j).re| < 1 / Real.sqrt 2 := hnot.1 hj
    have him : |(c j).im| < 1 / Real.sqrt 2 := hnot.2 hj
    have hsq_half : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hre_sq : (c j).re ^ 2 < 1 / 2 := by
      have hsq : |(c j).re| ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg (c j).re]) hre
      simpa [sq_abs, hsq_half] using hsq
    have him_sq : (c j).im ^ 2 < 1 / 2 := by
      have hsq : |(c j).im| ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg (c j).im]) him
      simpa [sq_abs, hsq_half] using hsq
    have hnorm_sq : 1 ≤ ‖c j‖ ^ 2 := one_le_pow₀ (hc j hj)
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hnorm_sq
    linarith
  have hcard_le : S.card ≤ Sre.card + Sim.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le Sre Sim)
  rcases le_total Sim.card Sre.card with hre_ge | him_ge
  · have hsub :
        {x : ι → Bool | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - ζ‖ ≤ 1} ⊆
          {x : ι → Bool | |(∑ j, (if x j then (1 : ℝ) else -1) * (c j).re) - ζ.re| ≤ 1} := by
      intro x hx
      have hle := (Complex.abs_re_le_norm
        ((∑ j, (if x j then (1 : ℂ) else -1) * c j) - ζ)).trans hx
      rw [Complex.sub_re, sum_ite_complex_re] at hle
      exact hle
    have h1 := measureReal_mono hsub (measure_ne_top (uniformBoolCubeMeasure ι) _)
    have h2 := littlewood_offord_real_rademacher_abs_sub_le_one Sre (fun j ↦ (c j).re)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2) ζ.re
    exact h1.trans (h2.trans (inv_sqrt_add_one_le_sqrt_two_div (by omega)))
  · have hsub :
        {x : ι → Bool | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - ζ‖ ≤ 1} ⊆
          {x : ι → Bool | |(∑ j, (if x j then (1 : ℝ) else -1) * (c j).im) - ζ.im| ≤ 1} := by
      intro x hx
      have hle := (Complex.abs_im_le_norm
        ((∑ j, (if x j then (1 : ℂ) else -1) * c j) - ζ)).trans hx
      rw [Complex.sub_im, sum_ite_complex_im] at hle
      exact hle
    have h1 := measureReal_mono hsub (measure_ne_top (uniformBoolCubeMeasure ι) _)
    have h2 := littlewood_offord_real_rademacher_abs_sub_le_one Sim (fun j ↦ (c j).im)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2) ζ.im
    exact h1.trans (h2.trans (inv_sqrt_add_one_le_sqrt_two_div (by omega)))

/-- **Scaled complex Littlewood–Offord small-ball inequality**: for any radius `R > 0`, if
`R ≤ ‖c j‖` for all `j ∈ S`, then for any `ζ : ℂ`,
`(uniformBoolCubeMeasure ι).real {x | ‖(∑ j, (±1) * c j) - ζ‖ ≤ R} ≤ 2 √2 / √(|S| + 1)`. -/
theorem littlewood_offord_complex_ball_le_of_le {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (S : Finset ι) (ζ : ℂ) {R : ℝ} (hR : 0 < R) (hc : ∀ j ∈ S, R ≤ ‖c j‖) :
    (uniformBoolCubeMeasure ι).real
        {x | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - ζ‖ ≤ R} ≤
      2 * Real.sqrt 2 / Real.sqrt (S.card + 1) := by
  let c' : ι → ℂ := fun j ↦ c j / (R : ℂ)
  let ζ' : ℂ := ζ / (R : ℂ)
  have hc' : ∀ j ∈ S, 1 ≤ ‖c' j‖ := fun j hj ↦ by
    simp only [c', norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (one_le_div hR).mpr (hc j hj)
  have heq :
      {x : ι → Bool | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - ζ‖ ≤ R} =
        {x : ι → Bool | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c' j) - ζ'‖ ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, c', ζ', ← mul_div_assoc, ← Finset.sum_div, ← sub_div, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
  rw [heq]
  exact littlewood_offord_complex_ball_le c' S ζ' hc'

/-- Complex Littlewood–Offord small-ball inequality expressed with
`rademacherBoolSign (x j) • c j`. -/
theorem littlewood_offord_complex_ball_smul_le_of_le {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (S : Finset ι) (ζ : ℂ) {R : ℝ} (hR : 0 < R) (hc : ∀ j ∈ S, R ≤ ‖c j‖) :
    (uniformBoolCubeMeasure ι).real
        {x | ‖(∑ j, rademacherBoolSign (x j) • c j) - ζ‖ ≤ R} ≤
      2 * Real.sqrt 2 / Real.sqrt (S.card + 1) := by
  have heq :
      {x : ι → Bool | ‖(∑ j, rademacherBoolSign (x j) • c j) - ζ‖ ≤ R} =
        {x : ι → Bool | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - ζ‖ ≤ R} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hsum : (∑ j, rademacherBoolSign (x j) • c j) =
        ∑ j, (if x j then (1 : ℂ) else -1) * c j :=
      Finset.sum_congr rfl fun j _ ↦ rademacherBoolSign_smul_complex (x j) (c j)
    rw [hsum]
  rw [heq]
  exact littlewood_offord_complex_ball_le_of_le c S ζ hR hc

end ComplexLittlewoodOfford

/-! ### 4. Infinite Rademacher projections, block splitting, and conditioned tail bounds -/

section InfiniteRademacher

private lemma isProbabilityMeasure_uniformOfFinset_bool :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_bool, Nat.cast_two]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma bernoulliMeasure_half_eq_uniformOfFinset :
    bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ =
      Measure.uniformOfFinset (Finset.univ : Finset Bool) := by
  classical
  have := isProbabilityMeasure_uniformOfFinset_bool
  have hp : ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) = 1 / 2 := rfl
  ext s hs
  have hreal :
      (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real s =
        (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real s := by
    conv_rhs => rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hfilt : Finset.univ.filter (· ∈ s) = Finset.univ := by
        ext b; cases b <;> simp [ht, hf]
      rw [bernoulliMeasure_real_apply_of_mem_of_mem _ hs ht hf, hfilt,
        Finset.card_univ, Fintype.card_bool]
      norm_num
    · have hfilt : Finset.univ.filter (· ∈ s) = {true} := by
        ext b; cases b <;> simp [ht, hf]
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ hs ht hf, hfilt, hp,
        Finset.card_singleton, Finset.card_univ, Fintype.card_bool]
      norm_num
    · have hfilt : Finset.univ.filter (· ∈ s) = {false} := by
        ext b; cases b <;> simp [ht, hf]
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ hs ht hf, hfilt, hp,
        Finset.card_singleton, Finset.card_univ, Fintype.card_bool]
      norm_num
    · have hfilt : Finset.univ.filter (· ∈ s) = ∅ := by
        ext b; cases b <;> simp [ht, hf]
      rw [bernoulliMeasure_real_apply_of_notMem_of_notMem _ hs ht hf, hfilt,
        Finset.card_empty, Finset.card_univ, Fintype.card_bool]
      norm_num
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ s), ← measureReal_def, hreal, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ s)]

/-- Projecting `ProbabilityTheory.rademacherMeasure` onto any finite index subset `S : Finset ℕ`
is measure-preserving onto `ProbabilityTheory.uniformBoolCubeMeasure S`. -/
theorem measurePreserving_restrict_rademacherMeasure (S : Finset ℕ) :
    MeasurePreserving S.restrict rademacherMeasure (uniformBoolCubeMeasure S) := by
  refine ⟨Finset.measurable_restrict S, ?_⟩
  rw [rademacherMeasure_eq_infinitePi, uniformBoolCubeMeasure_def]
  simp_rw [bernoulliMeasure_half_eq_uniformOfFinset]
  exact Measure.infinitePi_map_restrict
    (μ := fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
    (hμ := fun _ ↦ isProbabilityMeasure_uniformOfFinset_bool)

/-- Measurable equivalence splitting `ℕ → Bool` along a finite index set `S : Finset ℕ` into
the coordinates inside `S` and the complementary tail coordinates outside `S`. -/
@[expose] def rademacherSplitEquiv (S : Finset ℕ) :
    (ℕ → Bool) ≃ᵐ (S → Bool) × ({k : ℕ // k ∉ S} → Bool) where
  toFun ω := (fun j ↦ ω j.val, fun k ↦ ω k.val)
  invFun p k := if hk : k ∈ S then p.1 ⟨k, hk⟩ else p.2 ⟨k, hk⟩
  left_inv ω := by ext k; by_cases hk : k ∈ S <;> simp [hk]
  right_inv p := by
    ext j
    · simp [j.property]
    · simp [j.property]
  measurable_toFun := Measurable.prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro k
    by_cases hk : k ∈ S
    · have hfn : (fun p : (S → Bool) × ({k : ℕ // k ∉ S} → Bool) ↦
          if hk' : k ∈ S then p.1 ⟨k, hk'⟩ else p.2 ⟨k, hk'⟩) =
          fun p ↦ p.1 ⟨k, hk⟩ := funext fun p ↦ by simp [hk]
      change Measurable fun p : (S → Bool) × ({k : ℕ // k ∉ S} → Bool) ↦
          if hk' : k ∈ S then p.1 ⟨k, hk'⟩ else p.2 ⟨k, hk'⟩
      rw [hfn]
      exact (measurable_pi_apply (⟨k, hk⟩ : S)).comp measurable_fst
    · have hfn : (fun p : (S → Bool) × ({k : ℕ // k ∉ S} → Bool) ↦
          if hk' : k ∈ S then p.1 ⟨k, hk'⟩ else p.2 ⟨k, hk'⟩) =
          fun p ↦ p.2 ⟨k, hk⟩ := funext fun p ↦ by simp [hk]
      change Measurable fun p : (S → Bool) × ({k : ℕ // k ∉ S} → Bool) ↦
          if hk' : k ∈ S then p.1 ⟨k, hk'⟩ else p.2 ⟨k, hk'⟩
      rw [hfn]
      exact (measurable_pi_apply (⟨k, hk⟩ : {k : ℕ // k ∉ S})).comp measurable_snd

@[simp]
theorem rademacherSplitEquiv_apply (S : Finset ℕ) (ω : ℕ → Bool) :
    rademacherSplitEquiv S ω = (fun j : S ↦ ω j.val, fun k : {k : ℕ // k ∉ S} ↦ ω k.val) :=
  rfl

@[simp]
theorem rademacherSplitEquiv_symm_apply (S : Finset ℕ)
    (p : (S → Bool) × ({k : ℕ // k ∉ S} → Bool)) (k : ℕ) :
    (rademacherSplitEquiv S).symm p k =
      if hk : k ∈ S then p.1 ⟨k, hk⟩ else p.2 ⟨k, hk⟩ :=
  rfl

/-- Splitting `ProbabilityTheory.rademacherMeasure` along `S : Finset ℕ` via
`rademacherSplitEquiv S` yields the product of `uniformBoolCubeMeasure S` and the complementary
infinite Bernoulli product measure on `{k : ℕ // k ∉ S} → Bool`. -/
theorem measurePreserving_rademacherSplitEquiv (S : Finset ℕ) :
    MeasurePreserving (rademacherSplitEquiv S) rademacherMeasure
      ((uniformBoolCubeMeasure S).prod
        (Measure.infinitePi fun _ : {k : ℕ // k ∉ S} ↦
          bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)) := by
  refine ⟨(rademacherSplitEquiv S).measurable, ?_⟩
  have hind : IndepFun (fun ω (j : S) ↦ ω j.val) (fun ω (k : {k : ℕ // k ∉ S}) ↦ ω k.val)
      rademacherMeasure := by
    rw [rademacherMeasure_eq_infinitePi]
    exact (iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)).indepFun_set
      (S : Set ℕ) ((S : Set ℕ)ᶜ) disjoint_compl_right fun i ↦ measurable_pi_apply i
  have hprod := hind.map_prod_eq_prod_map_map
    (measurable_pi_iff.mpr fun j : S ↦ measurable_pi_apply j.val).aemeasurable
    (measurable_pi_iff.mpr fun k : {k : ℕ // k ∉ S} ↦ measurable_pi_apply k.val).aemeasurable
  have hto : ⇑(rademacherSplitEquiv S) =
      fun ω ↦ (fun j : S ↦ ω j.val, fun k : {k : ℕ // k ∉ S} ↦ ω k.val) := rfl
  have hfst : Measure.map (fun (ω : ℕ → Bool) (j : S) ↦ ω j.val) rademacherMeasure =
      uniformBoolCubeMeasure S :=
    (measurePreserving_restrict_rademacherMeasure S).map_eq
  rw [hto, hprod, hfst]
  congr 1
  rw [rademacherMeasure_eq_infinitePi]
  exact Measure.infinitePi_map_restrict' (I := (S : Set ℕ)ᶜ)
    (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)

/-- Finite-block complex Littlewood–Offord bound on `ProbabilityTheory.rademacherMeasure`. -/
theorem rademacherMeasure_complex_ball_le (S : Finset ℕ) (c : ℕ → ℂ) (ζ : ℂ)
    {R : ℝ} (hR : 0 < R) (hc : ∀ j ∈ S, R ≤ ‖c j‖) :
    rademacherMeasure.real {ω | ‖(∑ j ∈ S, rademacherCoeff j ω * c j) - ζ‖ ≤ R} ≤
      2 * Real.sqrt 2 / Real.sqrt (S.card + 1) := by
  have heq :
      {ω : ℕ → Bool | ‖(∑ j ∈ S, rademacherCoeff j ω * c j) - ζ‖ ≤ R} =
        S.restrict ⁻¹'
          {x : S → Bool | ‖(∑ j : S, (if x j then (1 : ℂ) else -1) * c j.val) - ζ‖ ≤ R} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsum : (∑ j ∈ S, rademacherCoeff j ω * c j) =
        ∑ j : S, (if S.restrict ω j then (1 : ℂ) else -1) * c j.val := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rademacherCoeff_eq]
      rfl
    rw [hsum]
  rw [heq, (measurePreserving_restrict_rademacherMeasure S).measureReal_preimage
    (Set.Finite.measurableSet (Set.toFinite _)).nullMeasurableSet]
  simpa [Finset.card_univ, Fintype.card_coe] using
    littlewood_offord_complex_ball_le_of_le (fun j : S ↦ c j.val) Finset.univ ζ hR
      fun j _ ↦ hc j.val j.property

/-- Conditioned complex Littlewood–Offord bound on `ProbabilityTheory.rademacherMeasure`: if `Z`
is measurable and depends only on coordinates outside `S`, then
`rademacherMeasure.real {ω | ‖(∑ j ∈ S, rademacherCoeff j ω * c j) - Z ω‖ ≤ R}` is at most
`2 √2 / √(|S| + 1)`. -/
theorem rademacherMeasure_complex_ball_sub_measurable_le (S : Finset ℕ) (c : ℕ → ℂ)
    {R : ℝ} (hR : 0 < R) (hc : ∀ j ∈ S, R ≤ ‖c j‖)
    {Z : (ℕ → Bool) → ℂ} (hZm : Measurable Z)
    (hZ : ∀ ω₁ ω₂, (∀ k ∉ S, ω₁ k = ω₂ k) → Z ω₁ = Z ω₂) :
    rademacherMeasure.real {ω | ‖(∑ j ∈ S, rademacherCoeff j ω * c j) - Z ω‖ ≤ R} ≤
      2 * Real.sqrt 2 / Real.sqrt (S.card + 1) := by
  let ν₁ : Measure (S → Bool) := uniformBoolCubeMeasure S
  let ν₂ : Measure ({k : ℕ // k ∉ S} → Bool) :=
    Measure.infinitePi fun _ : {k : ℕ // k ∉ S} ↦
      bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let E : Set (ℕ → Bool) := {ω | ‖(∑ j ∈ S, rademacherCoeff j ω * c j) - Z ω‖ ≤ R}
  have hsum_meas : Measurable (fun ω : ℕ → Bool ↦ ∑ j ∈ S, rademacherCoeff j ω * c j) :=
    Finset.measurable_sum S fun j _ ↦ (rademacherCoeff_measurable j).mul_const (c j)
  have hE_meas : MeasurableSet E :=
    measurableSet_le (hsum_meas.sub hZm).norm measurable_const
  let E' : Set ((S → Bool) × ({k : ℕ // k ∉ S} → Bool)) := (rademacherSplitEquiv S).symm ⁻¹' E
  have hE'_meas : MeasurableSet E' :=
    hE_meas.preimage (rademacherSplitEquiv S).symm.measurable
  have hmp := measurePreserving_rademacherSplitEquiv S
  have hE_pre : E = rademacherSplitEquiv S ⁻¹' E' := by
    ext ω
    change ω ∈ E ↔ (rademacherSplitEquiv S).symm (rademacherSplitEquiv S ω) ∈ E
    rw [(rademacherSplitEquiv S).symm_apply_apply]
  rw [show rademacherMeasure.real E = (ν₁.prod ν₂).real E' by
    rw [hE_pre, hmp.measureReal_preimage hE'_meas.nullMeasurableSet]]
  have hfiber : ∀ y : {k : ℕ // k ∉ S} → Bool,
      ν₁ ((fun x : S → Bool ↦ (x, y)) ⁻¹' E') ≤
        ENNReal.ofReal (2 * Real.sqrt 2 / Real.sqrt (S.card + 1)) := by
    intro y
    let ζ : ℂ := Z ((rademacherSplitEquiv S).symm (fun _ ↦ false, y))
    have hslice : ((fun x : S → Bool ↦ (x, y)) ⁻¹' E') =
        {x : S → Bool | ‖(∑ j : S, (if x j then (1 : ℂ) else -1) * c j.val) - ζ‖ ≤ R} := by
      ext x
      simp only [Set.mem_preimage, E', E, Set.mem_ofPred_eq]
      have hZxy : Z ((rademacherSplitEquiv S).symm (x, y)) = ζ := by
        refine hZ _ _ fun k hk ↦ ?_
        simp [hk]
      have hsum_xy : (∑ j ∈ S, rademacherCoeff j ((rademacherSplitEquiv S).symm (x, y)) * c j) =
          ∑ j : S, (if x j then (1 : ℂ) else -1) * c j.val := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [rademacherCoeff_eq, j.property]
      rw [hZxy, hsum_xy]
    rw [hslice, ← ENNReal.ofReal_toReal (measure_ne_top ν₁ _), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [ν₁, Finset.card_univ, Fintype.card_coe] using
      littlewood_offord_complex_ball_le_of_le (fun j : S ↦ c j.val) Finset.univ ζ hR
        fun j _ ↦ hc j.val j.property
  have hprod_le : (ν₁.prod ν₂) E' ≤
      ENNReal.ofReal (2 * Real.sqrt 2 / Real.sqrt (S.card + 1)) := by
    rw [Measure.prod_apply_symm hE'_meas]
    calc ∫⁻ y, ν₁ ((fun x : S → Bool ↦ (x, y)) ⁻¹' E') ∂ν₂
      _ ≤ ∫⁻ _ : {k : ℕ // k ∉ S} → Bool,
            ENNReal.ofReal (2 * Real.sqrt 2 / Real.sqrt (S.card + 1)) ∂ν₂ :=
        lintegral_mono hfiber
      _ = ENNReal.ofReal (2 * Real.sqrt 2 / Real.sqrt (S.card + 1)) := by simp
  have hbound_nn : 0 ≤ 2 * Real.sqrt 2 / Real.sqrt (S.card + 1) :=
    div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg _)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
    (ENNReal.toReal_ofReal hbound_nn)

/-- Prefix-conditioned complex Littlewood–Offord bound on `ProbabilityTheory.rademacherMeasure`:
if `S` consists of indices strictly above `m` and `Z` depends only on the prefix
`Fin (m + 1) → Bool`, then the probability that `‖∑_{j ∈ S} ε_j c_j - Z(ω_{≤m})‖ ≤ R` is at
most `2 √2 / √(|S| + 1)`. -/
theorem rademacherMeasure_complex_ball_sub_prefix_le (m : ℕ) (S : Finset ℕ)
    (hS : ∀ j ∈ S, m < j) (c : ℕ → ℂ) {R : ℝ} (hR : 0 < R) (hc : ∀ j ∈ S, R ≤ ‖c j‖)
    (Z : (Fin (m + 1) → Bool) → ℂ) :
    rademacherMeasure.real
        {ω | ‖(∑ j ∈ S, rademacherCoeff j ω * c j) -
          Z (fun i : Fin (m + 1) ↦ ω i.val)‖ ≤ R} ≤
      2 * Real.sqrt 2 / Real.sqrt (S.card + 1) := by
  let Z' : (ℕ → Bool) → ℂ := fun ω ↦ Z (fun i : Fin (m + 1) ↦ ω i.val)
  have hZm : Measurable Z' :=
    (measurable_of_finite Z).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
  have hZ : ∀ ω₁ ω₂, (∀ k ∉ S, ω₁ k = ω₂ k) → Z' ω₁ = Z' ω₂ := by
    intro ω₁ ω₂ hω
    refine congrArg Z (funext fun i ↦ ?_)
    exact hω i.val fun hi ↦ by have := hS i.val hi; omega
  exact rademacherMeasure_complex_ball_sub_measurable_le S c hR hc hZm hZ

/-- Infinite-series complex Littlewood–Offord bound on `ProbabilityTheory.rademacherMeasure`:
for any summable sequence `a : ℕ → ℂ`, any finite subset `S` with `∀ k ∈ S, R ≤ ‖a k‖` (`R > 0`),
and any measurable `Z` depending only on coordinates outside `S`,
`rademacherMeasure.real {ω | ‖(∑' k, rademacherCoeff k ω * a k) - Z ω‖ ≤ R} ≤ 2 √2 / √(|S| + 1)`. -/
theorem rademacherMeasure_tsum_complex_ball_le {a : ℕ → ℂ} (ha : Summable a)
    (S : Finset ℕ) {R : ℝ} (hR : 0 < R) (hc : ∀ k ∈ S, R ≤ ‖a k‖)
    {Z : (ℕ → Bool) → ℂ} (hZm : Measurable Z)
    (hZ : ∀ ω₁ ω₂, (∀ k ∉ S, ω₁ k = ω₂ k) → Z ω₁ = Z ω₂) :
    rademacherMeasure.real {ω | ‖(∑' k, rademacherCoeff k ω * a k) - Z ω‖ ≤ R} ≤
      2 * Real.sqrt 2 / Real.sqrt (S.card + 1) := by
  let g : (ℕ → Bool) → ℕ → ℂ := fun ω k ↦ if k ∈ S then 0 else rademacherCoeff k ω * a k
  have hg_sum : ∀ ω : ℕ → Bool, Summable (g ω) := fun ω ↦ by
    refine ha.norm.of_norm_bounded fun k ↦ ?_
    by_cases hk : k ∈ S
    · simp [g, hk]
    · simp [g, hk]
  have hf_sum : ∀ ω : ℕ → Bool, Summable (fun k ↦ rademacherCoeff k ω * a k) := fun ω ↦
    ha.norm.of_norm_bounded fun k ↦ by simp
  let Z' : (ℕ → Bool) → ℂ := fun ω ↦ Z ω - ∑' k, g ω k
  have hg_meas : Measurable (fun ω : ℕ → Bool ↦ ∑' k, g ω k) := by
    refine measurable_of_tendsto_metrizable
      (f := fun N ω ↦ ∑ k ∈ Finset.range N, g ω k) ?_ ?_
    · intro N
      refine Finset.measurable_sum (Finset.range N) fun k _ ↦ ?_
      by_cases hk : k ∈ S
      · simp [g, hk]
      · simpa [g, hk] using (rademacherCoeff_measurable k).mul_const (a k)
    · rw [tendsto_pi_nhds]
      intro ω
      exact (hg_sum ω).hasSum.tendsto_sum_nat
  have hZ'm : Measurable Z' := hZm.sub hg_meas
  have hZ' : ∀ ω₁ ω₂, (∀ k ∉ S, ω₁ k = ω₂ k) → Z' ω₁ = Z' ω₂ := by
    intro ω₁ ω₂ hω
    have hZeq : Z ω₁ = Z ω₂ := hZ ω₁ ω₂ hω
    have hgeq : g ω₁ = g ω₂ := by
      ext k
      by_cases hk : k ∈ S
      · simp [g, hk]
      · simp [g, hk, rademacherCoeff_eq, hω k hk]
    simp [Z', hZeq, hgeq]
  have heq :
      {ω : ℕ → Bool | ‖(∑' k, rademacherCoeff k ω * a k) - Z ω‖ ≤ R} =
        {ω : ℕ → Bool | ‖(∑ j ∈ S, rademacherCoeff j ω * a j) - Z' ω‖ ≤ R} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    let fS : ℕ → ℂ := fun k ↦ if k ∈ S then rademacherCoeff k ω * a k else 0
    have hfS_sum : Summable fS := summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [fS, hk]
    have hsplit : (∑' k, rademacherCoeff k ω * a k) =
        (∑ j ∈ S, rademacherCoeff j ω * a j) + ∑' k, g ω k := by
      have hadd : (fun k ↦ rademacherCoeff k ω * a k) = fun k ↦ fS k + g ω k := by
        ext k; by_cases hk : k ∈ S <;> simp [fS, g, hk]
      have hfS_tsum : (∑' k, fS k) = ∑ j ∈ S, rademacherCoeff j ω * a j := by
        rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [fS, hk]]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [fS, hj]
      conv_lhs => rw [hadd, hfS_sum.tsum_add (hg_sum ω), hfS_tsum]
    have hsub : (∑' k, rademacherCoeff k ω * a k) - Z ω =
        (∑ j ∈ S, rademacherCoeff j ω * a j) - Z' ω := by
      rw [hsplit]; simp [Z']; ring
    rw [hsub]
  rw [heq]
  exact rademacherMeasure_complex_ball_sub_measurable_le S a hR hc hZ'm hZ'

end InfiniteRademacher

/-! ### 5. Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness on `Fin 2`: for `c = ![1, Complex.I]` and
`ζ = 1 + Complex.I`, the probability that `‖∑ j, (±1) * c j - ζ‖ ≤ 1` equals `1 / 4`, satisfying
`1 / 4 ≤ 2 √2 / √3`. -/
theorem littlewood_offord_complex_fin2_witness :
    let c : Fin 2 → ℂ := ![1, Complex.I]
    Nontrivial (Fin 2) ∧ (∀ j : Fin 2, 1 ≤ ‖c j‖) ∧
      (uniformBoolCubeMeasure (Fin 2)).real
          {x | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - (1 + Complex.I)‖ ≤ 1} = 1 / 4 ∧
      (uniformBoolCubeMeasure (Fin 2)).real
          {x | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - (1 + Complex.I)‖ ≤ 1} ≤
        2 * Real.sqrt 2 / Real.sqrt ((Finset.univ : Finset (Fin 2)).card + 1) := by
  intro c
  have hc : ∀ j : Fin 2, 1 ≤ ‖c j‖ := fun j ↦ by
    fin_cases j <;> simp [c]
  have hevent :
      {x : Fin 2 → Bool | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - (1 + Complex.I)‖ ≤ 1} =
        ({![true, true]} : Set (Fin 2 → Bool)) := by
    ext x
    simp only [Fin.sum_univ_two, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · constructor
      · intro h
        exfalso
        have hre := (Complex.abs_re_le_norm _).trans h
        simp [c] at hre
        norm_num at hre
      · intro h; have h0 := congrFun h 0; simp_all
    · constructor
      · intro h
        exfalso
        have hre := (Complex.abs_re_le_norm _).trans h
        simp [c] at hre
        norm_num at hre
      · intro h; have h0 := congrFun h 0; simp_all
    · constructor
      · intro h
        exfalso
        have him := (Complex.abs_im_le_norm _).trans h
        simp [c] at him
        norm_num at him
      · intro h; have h0 := congrFun h 0; simp_all
    · constructor
      · intro _; ext j; fin_cases j <;> simp [hx0, hx1]
      · intro _; simp [c]
  have hprob :
      (uniformBoolCubeMeasure (Fin 2)).real
          {x | ‖(∑ j, (if x j then (1 : ℂ) else -1) * c j) - (1 + Complex.I)‖ ≤ 1} = 1 / 4 := by
    rw [hevent, uniformBoolCubeMeasure_real_singleton]
    norm_num
  refine ⟨inferInstance, hc, hprob, ?_⟩
  exact littlewood_offord_complex_ball_le c Finset.univ (1 + Complex.I) fun j _ ↦ hc j

/-- Hypothesis-sharpness witness on `Fin 8`: for `c = 0`, `S = Finset.univ`, and `ζ = 0`, the
event probability is `1` whereas `2 √2 / √(8 + 1) = 2 √2 / 3 < 1`. Thus neither the coefficient
lower bound `∀ j ∈ S, 1 ≤ ‖c j‖` in `littlewood_offord_complex_ball_le` nor strict positivity
`0 < R` in `littlewood_offord_complex_ball_le_of_le` can be omitted. -/
theorem littlewood_offord_complex_zero_sharpness_witness :
    Nontrivial (Fin 8) ∧
      (uniformBoolCubeMeasure (Fin 8)).real
          {x | ‖(∑ j, (if x j then (1 : ℂ) else -1) * (0 : ℂ)) - 0‖ ≤ 1} = 1 ∧
      2 * Real.sqrt 2 / Real.sqrt ((Finset.univ : Finset (Fin 8)).card + 1) < 1 := by
  have hevent :
      {x : Fin 8 → Bool | ‖(∑ j, (if x j then (1 : ℂ) else -1) * (0 : ℂ)) - 0‖ ≤ 1} =
        Set.univ := by
    ext x; simp
  have hprob :
      (uniformBoolCubeMeasure (Fin 8)).real
          {x | ‖(∑ j, (if x j then (1 : ℂ) else -1) * (0 : ℂ)) - 0‖ ≤ 1} = 1 := by
    rw [hevent]; simp [measureReal_def]
  have hlt : 2 * Real.sqrt 2 / Real.sqrt ((Finset.univ : Finset (Fin 8)).card + 1) < 1 := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hsqrt9 : Real.sqrt ((8 : ℝ) + 1) = 3 := by
      rw [show (8 : ℝ) + 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show ((8 : ℕ) : ℝ) + 1 = 8 + 1 by norm_num, hsqrt9, div_lt_one (by norm_num)]
    have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  exact ⟨inferInstance, hprob, hlt⟩

/-- Joint non-vacuity witness for `rademacherMeasure_complex_ball_sub_measurable_le` with a
non-constant random shift `Z ω = rademacherCoeff 0 ω` outside `S = {1, 2}`. -/
theorem rademacherMeasure_complex_ball_sub_measurable_witness :
    let S : Finset ℕ := {1, 2}
    let Z : (ℕ → Bool) → ℂ := fun ω ↦ rademacherCoeff 0 ω
    (∀ j ∈ S, (1 : ℝ) ≤ ‖(1 : ℂ)‖) ∧ Measurable Z ∧
      (∀ ω₁ ω₂, (∀ k ∉ S, ω₁ k = ω₂ k) → Z ω₁ = Z ω₂) ∧
      rademacherMeasure.real {ω | ‖(∑ j ∈ S, rademacherCoeff j ω * (1 : ℂ)) - Z ω‖ ≤ 1} ≤
        2 * Real.sqrt 2 / Real.sqrt (S.card + 1) := by
  intro S Z
  have hc : ∀ j ∈ S, (1 : ℝ) ≤ ‖(1 : ℂ)‖ := fun _ _ ↦ by simp
  have hZm : Measurable Z := rademacherCoeff_measurable 0
  have hZ : ∀ ω₁ ω₂, (∀ k ∉ S, ω₁ k = ω₂ k) → Z ω₁ = Z ω₂ := fun ω₁ ω₂ hω ↦ by
    have h0 : (0 : ℕ) ∉ S := by simp [S]
    simp [Z, rademacherCoeff_eq, hω 0 h0]
  exact ⟨hc, hZm, hZ, rademacherMeasure_complex_ball_sub_measurable_le S _ zero_lt_one hc hZm hZ⟩

end Witnesses

end ProbabilityTheory
