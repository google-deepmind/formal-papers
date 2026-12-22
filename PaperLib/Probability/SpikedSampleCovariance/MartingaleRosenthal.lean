module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Even-Order Martingale Rosenthal Inequalities on Product Spaces

This file develops product-space `splice` martingales, Doob's `L^p` maximal inequality, and the
even-order Burkholder–Rosenthal inequality for functions of independent coordinates:

- `ProbabilityTheory.measurePreserving_subsetSplice`, `ProbabilityTheory.measurePreserving_splice`,
  `ProbabilityTheory.measurePreserving_update`: product-measure invariance of splicing and updates.
- `ProbabilityTheory.integral_sup_abs_piCondExp_pow_le`: Doob's `L^p` maximal inequality for
  product-space conditional expectations `ProbabilityTheory.piCondExp`.
- `ProbabilityTheory.integral_sub_mean_pow_two_mul_le_pi`: even-order Burkholder–Rosenthal
  inequality on `Measure.pi μ`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Product-space `splice` martingales and Burkholder–Rosenthal -/

section ProductMartingale

/-- Splices two `ι`-indexed tuples along a subset `S`: takes `u i` for `i ∈ S` and `v i`
for `i ∉ S`. -/
def subsetSplice {ι E : Type*} [DecidableEq ι] (S : Finset ι) (u v : ι → E) : ι → E :=
  fun i ↦ if i ∈ S then u i else v i

/-- Prefix splice on `Fin n`: takes `y i` for `i.val < k` and `y' i` for `k ≤ i.val`. -/
def splice {n : ℕ} {E : Type*} (k : ℕ) (y y' : Fin n → E) : Fin n → E :=
  fun i ↦ if i.val < k then y i else y' i

/-- Explicit product-space conditional expectation given the first `k` coordinates. -/
def piCondExp {n : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin n → Measure E)
    (k : ℕ) (f : (Fin n → E) → ℝ) (y : Fin n → E) : ℝ :=
  ∫ y', f (splice k y y') ∂Measure.pi μ

/-- Single-coordinate expectation integrating out coordinate `j` while holding all others fixed. -/
def coordExpect {n : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin n → Measure E)
    (j : Fin n) (f : (Fin n → E) → ℝ) (y : Fin n → E) : ℝ :=
  ∫ u, f (Function.update y j u) ∂(μ j)

/-- Explicit constant in the even-order Burkholder–Rosenthal inequality for moment `2 * m`. -/
def burkholderEvenConst (m : ℕ) : ℝ :=
  2 * (2 ^ (2 * m) * (8 : ℝ)) ^ m + 2 ^ (2 * m + 1)

theorem subsetSplice_apply {ι E : Type*} [DecidableEq ι] (S : Finset ι)
    (u v : ι → E) (i : ι) :
    subsetSplice S u v i = if i ∈ S then u i else v i := by rfl

theorem splice_apply {n : ℕ} {E : Type*} (k : ℕ) (y y' : Fin n → E) (i : Fin n) :
    splice k y y' i = if i.val < k then y i else y' i := by rfl

theorem piCondExp_def {n : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin n → Measure E)
    (k : ℕ) (f : (Fin n → E) → ℝ) (y : Fin n → E) :
    piCondExp μ k f y = ∫ y', f (splice k y y') ∂Measure.pi μ := by rfl

theorem coordExpect_def {n : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin n → Measure E)
    (j : Fin n) (f : (Fin n → E) → ℝ) (y : Fin n → E) :
    coordExpect μ j f y = ∫ u, f (Function.update y j u) ∂(μ j) := by rfl

theorem burkholderEvenConst_def (m : ℕ) :
    burkholderEvenConst m = 2 * (2 ^ (2 * m) * (8 : ℝ)) ^ m + 2 ^ (2 * m + 1) := by rfl

@[simp] theorem burkholderEvenConst_zero : burkholderEvenConst 0 = 4 := by
  norm_num [burkholderEvenConst]

theorem burkholderEvenConst_pos (m : ℕ) : 0 < burkholderEvenConst m := by
  rw [burkholderEvenConst_def]; positivity

@[simp] theorem splice_zero {n : ℕ} {E : Type*} (y y' : Fin n → E) :
    splice 0 y y' = y' := by
  funext i; simp [splice]

@[simp] theorem splice_of_ge {n : ℕ} {E : Type*} {k : ℕ} (hk : n ≤ k) (y y' : Fin n → E) :
    splice k y y' = y := by
  funext i; simp [splice, lt_of_lt_of_le i.isLt hk]

@[simp] theorem piCondExp_zero {n : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin n → Measure E)
    (f : (Fin n → E) → ℝ) (y : Fin n → E) :
    piCondExp μ 0 f y = ∫ y', f y' ∂Measure.pi μ := by
  simp [piCondExp]

@[simp] theorem piCondExp_of_ge {n : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin n → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] {k : ℕ} (hk : n ≤ k) (f : (Fin n → E) → ℝ)
    (y : Fin n → E) :
    piCondExp μ k f y = f y := by
  simp [piCondExp, splice_of_ge hk]

private lemma nonneg_of_abs_le_pi {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → E) → ℝ} {C : ℝ} (hf_bdd : ∀ y, |f y| ≤ C) : 0 ≤ C :=
  (abs_nonneg _).trans (hf_bdd fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some)

theorem measurable_subsetSplice {ι E : Type*} [DecidableEq ι] [MeasurableSpace E]
    (S : Finset ι) : Measurable (fun p : (ι → E) × (ι → E) ↦ subsetSplice S p.1 p.2) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases hi : i ∈ S
  · have heq : (fun p : (ι → E) × (ι → E) ↦ subsetSplice S p.1 p.2 i) =
        fun p ↦ p.1 i := by funext p; simp [subsetSplice, hi]
    rw [heq]; exact (measurable_pi_apply i).comp measurable_fst
  · have heq : (fun p : (ι → E) × (ι → E) ↦ subsetSplice S p.1 p.2 i) =
        fun p ↦ p.2 i := by funext p; simp [subsetSplice, hi]
    rw [heq]; exact (measurable_pi_apply i).comp measurable_snd

theorem measurable_splice {n : ℕ} {E : Type*} [MeasurableSpace E] (k : ℕ) :
    Measurable (fun p : (Fin n → E) × (Fin n → E) ↦ splice k p.1 p.2) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases hi : i.val < k
  · have heq : (fun p : (Fin n → E) × (Fin n → E) ↦ splice k p.1 p.2 i) =
        fun p ↦ p.1 i := by funext p; simp [splice, hi]
    rw [heq]; exact (measurable_pi_apply i).comp measurable_fst
  · have heq : (fun p : (Fin n → E) × (Fin n → E) ↦ splice k p.1 p.2 i) =
        fun p ↦ p.2 i := by funext p; simp [splice, hi]
    rw [heq]; exact (measurable_pi_apply i).comp measurable_snd

theorem measurePreserving_subsetSplice {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ι) :
    MeasurePreserving (fun p : (ι → E) × (ι → E) ↦ subsetSplice S p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_subsetSplice S, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_subsetSplice S) (MeasurableSet.univ_pi hs)]
  let A : Set (ι → E) := Set.univ.pi (fun i ↦ if i ∈ S then s i else Set.univ)
  let B : Set (ι → E) := Set.univ.pi (fun i ↦ if i ∈ S then Set.univ else s i)
  have hpre : (fun p : (ι → E) × (ι → E) ↦ subsetSplice S p.1 p.2) ⁻¹' Set.univ.pi s =
      A ×ˢ B := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, A, B, subsetSplice]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · split_ifs with hi
        · simpa [hi] using h i
        · trivial
      · split_ifs with hi
        · trivial
        · simpa [hi] using h i
    · rintro ⟨hu, hv⟩ i
      split_ifs with hi
      · simpa [hi] using hu i
      · simpa [hi] using hv i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi]

theorem measurePreserving_splice {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) :
    MeasurePreserving (fun p : (Fin n → E) × (Fin n → E) ↦ splice k p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have heq : (fun p : (Fin n → E) × (Fin n → E) ↦ splice k p.1 p.2) =
      (fun p ↦ subsetSplice (Finset.univ.filter fun i : Fin n ↦ i.val < k) p.1 p.2) := by
    funext ⟨u, v⟩ i; simp [splice, subsetSplice]
  rw [heq]
  exact measurePreserving_subsetSplice μ _

theorem measurePreserving_update {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (j : Fin n) :
    MeasurePreserving (fun p : (Fin n → E) × E ↦ Function.update p.1 j p.2)
      ((Measure.pi μ).prod (μ j)) (Measure.pi μ) := by
  have hmeas : Measurable (fun p : (Fin n → E) × E ↦ Function.update p.1 j p.2) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : i = j
    · subst hi; simpa using measurable_snd
    · have heq : (fun p : (Fin n → E) × E ↦ Function.update p.1 j p.2 i) =
          fun p ↦ p.1 i := by funext p; simp [Function.update_of_ne hi]
      rw [heq]; exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let A : Set (Fin n → E) := Set.univ.pi (fun i ↦ if i = j then Set.univ else s i)
  have hpre : (fun p : (Fin n → E) × E ↦ Function.update p.1 j p.2) ⁻¹' Set.univ.pi s =
      A ×ˢ s j := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, A]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, by simpa using h j⟩
      by_cases hi : i = j
      · simp [hi]
      · simpa [hi, Function.update_of_ne hi] using h i
    · rintro ⟨hu, hv⟩ i
      by_cases hi : i = j
      · subst hi; simpa using hv
      · simpa [Function.update_of_ne hi, hi] using hu i
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (if i = j then Set.univ else s i))
    (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (s i))
    (Finset.mem_univ j)]
  simp only [↓reduceIte, measure_univ, one_mul, mul_comm (μ j (s j))]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]

theorem measurable_piCondExp {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ)
    {f : (Fin n → E) → ℝ} (hf : Measurable f) :
    Measurable (piCondExp μ k f) :=
  ((hf.comp (measurable_splice k)).stronglyMeasurable.integral_prod_right').measurable

theorem measurable_coordExpect {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (j : Fin n)
    {f : (Fin n → E) → ℝ} (hf : Measurable f) :
    Measurable (coordExpect μ j f) := by
  have hmeas : Measurable (fun p : (Fin n → E) × E ↦ f (Function.update p.1 j p.2)) :=
    hf.comp (measurePreserving_update μ j).measurable
  exact (hmeas.stronglyMeasurable.integral_prod_right').measurable

theorem abs_piCondExp_le {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ)
    {f : (Fin n → E) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ y, |f y| ≤ C)
    (y : Fin n → E) :
    |piCondExp μ k f y| ≤ C := by
  rw [piCondExp_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y', ‖f (splice k y y')‖ ∂Measure.pi μ
      ≤ ∫ _y', C ∂Measure.pi μ := by
        by_cases hint : Integrable (fun y' ↦ ‖f (splice k y y')‖) (Measure.pi μ)
        · exact integral_mono hint (integrable_const C) fun y' ↦ by
            rw [Real.norm_eq_abs]; exact hf_bdd _
        · rw [integral_undef hint, integral_const]; simpa using hC
    _ = C := by simp

theorem piCondExp_splice_eq {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) (k : ℕ) (f : (Fin n → E) → ℝ) (y y' : Fin n → E) :
    piCondExp μ k f (splice k y y') = piCondExp μ k f y := by
  simp only [piCondExp_def]
  congr 1; funext z; congr 1; funext i
  by_cases hi : i.val < k <;> simp [splice, hi]

theorem piCondExp_succ_eq_of_indep_coord {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) (j : Fin n) {h : (Fin n → E) → ℝ}
    (hh : ∀ y u, h (Function.update y j u) = h y) (y : Fin n → E) :
    piCondExp μ (j.val + 1) h y = piCondExp μ j.val h y := by
  simp only [piCondExp_def]
  congr 1; funext y'
  have hup : splice (j.val + 1) y y' = Function.update (splice j.val y y') j (y j) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp [splice]
    · rw [Function.update_of_ne hij]
      have hne : i.val ≠ j.val := fun hval ↦ hij (Fin.ext hval)
      simp only [splice]
      have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
      simp [hiff]
  rw [hup, hh]

theorem integral_mul_piCondExp {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ)
    {f g : (Fin n → E) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Cf Cg : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf) (hg_bdd : ∀ y, |g y| ≤ Cg)
    (hg_dep : ∀ y y', g (splice k y y') = g y) :
    ∫ y, g y * piCondExp μ k f y ∂Measure.pi μ = ∫ y, g y * f y ∂Measure.pi μ := by
  have hCg : 0 ≤ Cg := nonneg_of_abs_le_pi μ hg_bdd
  have hprod_int : Integrable
      (fun p : (Fin n → E) × (Fin n → E) ↦ g p.1 * f (splice k p.1 p.2))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
    refine Integrable.of_bound
      ((hg.comp measurable_fst).mul (hf.comp (measurable_splice k))).aestronglyMeasurable
      (Cg * Cf) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hg_bdd _) (hf_bdd _) (abs_nonneg _) hCg
  calc ∫ y, g y * piCondExp μ k f y ∂Measure.pi μ
      = ∫ y, ∫ y', g y * f (splice k y y') ∂Measure.pi μ ∂Measure.pi μ := by
        congr 1; funext y; rw [piCondExp_def, ← integral_const_mul]
    _ = ∫ p, g p.1 * f (splice k p.1 p.2) ∂((Measure.pi μ).prod (Measure.pi μ)) :=
        (integral_prod _ hprod_int).symm
    _ = ∫ p, g (splice k p.1 p.2) * f (splice k p.1 p.2)
          ∂((Measure.pi μ).prod (Measure.pi μ)) := by
        congr 1; funext p; rw [hg_dep]
    _ = ∫ y, g y * f y ∂Measure.pi μ := by
        conv_rhs => rw [← (measurePreserving_splice μ k).map_eq]
        exact (integral_map (measurable_splice k).aemeasurable
          (hg.mul hf).aestronglyMeasurable).symm

theorem integral_piCondExp {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ)
    {f : (Fin n → E) → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf) :
    ∫ y, piCondExp μ k f y ∂Measure.pi μ = ∫ y, f y ∂Measure.pi μ := by
  simpa using integral_mul_piCondExp μ k hf measurable_const hf_bdd
    (g := fun _ ↦ (1 : ℝ)) (Cg := 1) (fun _ ↦ by norm_num) (fun _ _ ↦ rfl)

theorem piCondExp_piCondExp {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] {k l : ℕ} (hkl : k ≤ l)
    {f : (Fin n → E) → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf)
    (y : Fin n → E) :
    piCondExp μ k (piCondExp μ l f) y = piCondExp μ k f y := by
  have hprod_int : Integrable
      (fun p : (Fin n → E) × (Fin n → E) ↦ f (splice l (splice k y p.1) p.2))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
    have hmeas : Measurable (fun p : (Fin n → E) × (Fin n → E) ↦
        splice l (splice k y p.1) p.2) :=
      (measurable_splice l).comp
        (((measurable_splice k).comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd)
    refine Integrable.of_bound (hf.comp hmeas).aestronglyMeasurable Cf (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]; exact hf_bdd _
  have hsp : ∀ p : (Fin n → E) × (Fin n → E),
      splice l (splice k y p.1) p.2 = splice k y (splice l p.1 p.2) := fun p ↦ by
    funext i; simp only [splice]
    by_cases hik : i.val < k
    · have hil : i.val < l := lt_of_lt_of_le hik hkl
      simp [hik, hil]
    · simp [hik]
  calc piCondExp μ k (piCondExp μ l f) y
      = ∫ y', ∫ y'', f (splice l (splice k y y') y'') ∂Measure.pi μ ∂Measure.pi μ := rfl
    _ = ∫ p, f (splice l (splice k y p.1) p.2) ∂((Measure.pi μ).prod (Measure.pi μ)) :=
        (integral_prod _ hprod_int).symm
    _ = ∫ p, f (splice k y (splice l p.1 p.2)) ∂((Measure.pi μ).prod (Measure.pi μ)) := by
        congr 1; funext p; rw [hsp]
    _ = ∫ z, f (splice k y z) ∂Measure.pi μ := by
        conv_rhs => rw [← (measurePreserving_splice μ l).map_eq]
        exact (integral_map (measurable_splice l).aemeasurable
          (hf.comp ((measurable_splice k).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable).symm
    _ = piCondExp μ k f y := rfl

theorem piCondExp_eq_piCondExp_coordExpect {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] {k : ℕ} {j : Fin n}
    (hkj : k ≤ j.val) {f : (Fin n → E) → ℝ} (hf : Measurable f) {Cf : ℝ}
    (hf_bdd : ∀ y, |f y| ≤ Cf) (y : Fin n → E) :
    piCondExp μ k f y = piCondExp μ k (coordExpect μ j f) y := by
  have hprod_int : Integrable
      (fun p : (Fin n → E) × E ↦ f (Function.update (splice k y p.1) j p.2))
      ((Measure.pi μ).prod (μ j)) := by
    have hmeas : Measurable (fun p : (Fin n → E) × E ↦
        Function.update (splice k y p.1) j p.2) :=
      (measurePreserving_update μ j).measurable.comp
        (((measurable_splice k).comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd)
    refine Integrable.of_bound (hf.comp hmeas).aestronglyMeasurable Cf (ae_of_all _ fun _ ↦ ?_)
    rw [Real.norm_eq_abs]; exact hf_bdd _
  have hcomm : ∀ p : (Fin n → E) × E,
      Function.update (splice k y p.1) j p.2 =
        splice k y (Function.update p.1 j p.2) := fun p ↦ by
    funext i
    rcases eq_or_ne i j with rfl | hij
    · have hnot : ¬ i.val < k := not_lt.mpr hkj
      simp [splice, hnot]
    · simp [Function.update_of_ne hij, splice]
  symm
  calc piCondExp μ k (coordExpect μ j f) y
      = ∫ y', ∫ u, f (Function.update (splice k y y') j u) ∂(μ j) ∂Measure.pi μ := rfl
    _ = ∫ p, f (Function.update (splice k y p.1) j p.2) ∂((Measure.pi μ).prod (μ j)) :=
        (integral_prod _ hprod_int).symm
    _ = ∫ p, f (splice k y (Function.update p.1 j p.2)) ∂((Measure.pi μ).prod (μ j)) := by
        congr 1; funext p; rw [hcomm]
    _ = ∫ z, f (splice k y z) ∂Measure.pi μ := by
        conv_rhs => rw [← (measurePreserving_update μ j).map_eq]
        exact (integral_map (measurePreserving_update μ j).measurable.aemeasurable
          (hf.comp ((measurable_splice k).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable).symm
    _ = piCondExp μ k f y := rfl

theorem integral_coordExpect {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (j : Fin n)
    {f : (Fin n → E) → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf) :
    ∫ y, coordExpect μ j f y ∂Measure.pi μ = ∫ y, f y ∂Measure.pi μ := by
  have h0 := piCondExp_eq_piCondExp_coordExpect μ (Nat.zero_le j.val) hf hf_bdd
    (fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some)
  simpa [piCondExp_zero] using h0.symm

theorem pow_piCondExp_le {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (k m : ℕ)
    {f : (Fin n → E) → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y)
    {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf) (y : Fin n → E) :
    (piCondExp μ k f y) ^ m ≤ piCondExp μ k (fun z ↦ (f z) ^ m) y := by
  have hf_int : Integrable (fun y' ↦ f (splice k y y')) (Measure.pi μ) :=
    Integrable.of_bound (hf.comp ((measurable_splice k).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable Cf
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hf_bdd _))
  have hfm_int : Integrable (fun y' ↦ (f (splice k y y')) ^ m) (Measure.pi μ) :=
    Integrable.of_bound ((hf.comp ((measurable_splice k).comp
      (measurable_const.prodMk measurable_id))).pow_const m).aestronglyMeasurable (Cf ^ m)
      (ae_of_all _ fun y' ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd _) m)
  exact (convexOn_pow m).map_integral_le (continuousOn_pow m) isClosed_Ici
    (ae_of_all _ fun y' ↦ hf_nn _) hf_int hfm_int

theorem sq_piCondExp_le {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ)
    {f : (Fin n → E) → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf)
    (y : Fin n → E) :
    (piCondExp μ k f y) ^ 2 ≤ piCondExp μ k (fun z ↦ (f z) ^ 2) y := by
  have hf_int : Integrable (fun y' ↦ f (splice k y y')) (Measure.pi μ) :=
    Integrable.of_bound (hf.comp ((measurable_splice k).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable Cf
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hf_bdd _))
  have hf2_int : Integrable (fun y' ↦ (f (splice k y y')) ^ 2) (Measure.pi μ) :=
    Integrable.of_bound ((hf.comp ((measurable_splice k).comp
      (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable (Cf ^ 2)
      (ae_of_all _ fun y' ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd _) 2)
  exact (Even.convexOn_pow (by decide : Even 2)).map_integral_le (continuousOn_pow 2)
    isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) hf_int hf2_int

/-! #### Doob's maximal inequality for `piCondExp` -/

private lemma abs_piCondExp_le_piCondExp_abs {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) (k : ℕ) (f : (Fin n → E) → ℝ) (y : Fin n → E) :
    |piCondExp μ k f y| ≤ piCondExp μ k (fun z ↦ |f z|) y := by
  simpa only [piCondExp_def, Real.norm_eq_abs] using
    norm_integral_le_integral_norm (fun y' ↦ f (splice k y y'))

private lemma measurable_finset_sup'_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfun : (fun x ↦ (t.cons a ha).sup' ⟨a, Finset.mem_cons_self a t⟩ fun i ↦ f i x) =
        fun x ↦ f a x ⊔ t.sup' ht fun i ↦ f i x := by
      funext x; exact Finset.sup'_cons ht (fun i ↦ f i x)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma doob_weak_max_ineq_piCondExp {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → E) → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf)
    {t : ℝ} (ht : 0 ≤ t) :
    let Mstar : (Fin n → E) → ℝ := fun y ↦
      Finset.univ.sup' ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
        (fun k : Fin (n + 1) ↦ |piCondExp μ k.val f y|)
    ENNReal.ofReal t * (Measure.pi μ) {y | t ≤ Mstar y} ≤
      ∫⁻ y in {y | t ≤ Mstar y}, ENNReal.ofReal |f y| ∂Measure.pi μ := by
  intro Mstar
  have hCf : 0 ≤ Cf := nonneg_of_abs_le_pi μ hf_bdd
  let M : ℕ → (Fin n → E) → ℝ := fun k y ↦ |piCondExp μ k f y|
  have hM_meas (k : ℕ) : Measurable (M k) :=
    continuous_abs.measurable.comp (measurable_piCondExp μ k hf)
  have hM_dep (k : ℕ) (y y' : Fin n → E) : M k (splice k y y') = M k y := by
    simp [M, piCondExp_splice_eq]
  let A : Fin (n + 1) → Set (Fin n → E) := fun k ↦
    {y | t ≤ M k.val y ∧ ∀ j : Fin (n + 1), j < k → M j.val y < t}
  have hA_meas (k : Fin (n + 1)) : MeasurableSet (A k) := by
    have h1 : MeasurableSet {y | t ≤ M k.val y} :=
      measurableSet_le measurable_const (hM_meas k.val)
    have h2 : MeasurableSet {y | ∀ j : Fin (n + 1), j < k → M j.val y < t} := by
      have heq : {y | ∀ j : Fin (n + 1), j < k → M j.val y < t} =
          ⋂ j : {j : Fin (n + 1) // j < k}, {y | M j.val.val y < t} := by
        ext y; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ measurableSet_lt (hM_meas j.val.val) measurable_const
    exact h1.inter h2
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦
      Set.disjoint_left.2 fun y hyi hyj ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact not_le_of_gt (hyj.2 i hlt) hyi.1
    · exact not_le_of_gt (hyi.2 j hgt) hyj.1
  have hA_union : (⋃ k : Fin (n + 1), A k) = {y | t ≤ Mstar y} := by
    ext y
    have hsup : t ≤ Mstar y ↔ ∃ k : Fin (n + 1), t ≤ M k.val y := by
      simpa [Mstar, M] using (Finset.le_sup'_iff (s := Finset.univ)
        (H := ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩)
        (f := fun k : Fin (n + 1) ↦ |piCondExp μ k.val f y|) (a := t))
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A, hsup]
    constructor
    · rintro ⟨k, hk, _⟩; exact ⟨k, hk⟩
    · intro hex
      classical
      let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ t ≤ M k.val y
      have hS_ne : S.Nonempty := by
        rcases hex with ⟨k, hk⟩
        exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
      let k₀ := S.min' hS_ne
      refine ⟨k₀, (Finset.mem_filter.1 (S.min'_mem hS_ne)).2, fun j hj ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
      exact not_le_of_gt hj (S.min'_le j hjS)
  have hA_dep (k : Fin (n + 1)) (y y' : Fin n → E) :
      (A k).indicator (fun _ ↦ (1 : ℝ)) (splice k.val y y') =
        (A k).indicator (fun _ ↦ (1 : ℝ)) y := by
    have hmem : splice k.val y y' ∈ A k ↔ y ∈ A k := by
      simp only [A, Set.mem_ofPred_eq]
      have hsub : ∀ j : Fin (n + 1), j ≤ k → M j.val (splice k.val y y') = M j.val y := by
        intro j hjk
        have hsp : splice j.val (splice k.val y y') = fun z ↦ splice j.val y z := by
          funext z i; simp only [splice]
          by_cases hij : i.val < j.val
          · have hik : i.val < k.val := lt_of_lt_of_le hij hjk
            simp [hij, hik]
          · simp [hij]
        simp only [M, piCondExp_def, hsp]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [hsub k le_rfl] at h1, fun j hj ↦ by
          have hj2 := h2 j hj; rwa [hsub j hj.le] at hj2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [hsub k le_rfl], fun j hj ↦ by rw [hsub j hj.le]; exact h2 j hj⟩
    by_cases hy : y ∈ A k
    · rw [Set.indicator_of_mem (hmem.2 hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hmem.1 hy), Set.indicator_of_notMem hy]
  have hterm (k : Fin (n + 1)) :
      ENNReal.ofReal t * (Measure.pi μ) (A k) ≤
        ∫⁻ y in A k, ENNReal.ofReal |f y| ∂Measure.pi μ := by
    have hind_meas : Measurable ((A k).indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator (hA_meas k)
    have hind_bdd : ∀ y, |(A k).indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := fun y ↦ by
      by_cases hy : y ∈ A k <;> simp [hy]
    have hstep1 : t * (Measure.pi μ).real (A k) ≤
        ∫ y, (A k).indicator (fun _ ↦ (1 : ℝ)) y * |f y| ∂Measure.pi μ := by
      have h1 : t * (Measure.pi μ).real (A k) =
          ∫ y, (A k).indicator (fun _ ↦ (1 : ℝ)) y * t ∂Measure.pi μ := by
        rw [integral_mul_const, integral_indicator_const _ (hA_meas k)]
        simp [Measure.real, mul_comm]
      have h2 : ∫ y, (A k).indicator (fun _ ↦ (1 : ℝ)) y * t ∂Measure.pi μ ≤
          ∫ y, (A k).indicator (fun _ ↦ (1 : ℝ)) y * piCondExp μ k.val (fun z ↦ |f z|) y
            ∂Measure.pi μ := by
        have hce_m := measurable_piCondExp μ k.val (continuous_abs.measurable.comp hf)
        refine integral_mono
          (Integrable.of_bound (hind_meas.mul measurable_const).aestronglyMeasurable t
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
              exact mul_le_of_le_one_left ht (hind_bdd y)))
          (Integrable.of_bound (hind_meas.mul hce_m).aestronglyMeasurable Cf
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul (hind_bdd y)
                (abs_piCondExp_le μ k.val hCf (fun z ↦ by simpa using hf_bdd z) y)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul Cf)))
          fun y ↦ ?_
        by_cases hy : y ∈ A k
        · simp only [Set.indicator_of_mem hy, one_mul]
          exact hy.1.trans (abs_piCondExp_le_piCondExp_abs μ k.val f y)
        · simp [Set.indicator_of_notMem hy]
      have h3 : ∫ y, (A k).indicator (fun _ ↦ (1 : ℝ)) y *
              piCondExp μ k.val (fun z ↦ |f z|) y ∂Measure.pi μ =
            ∫ y, (A k).indicator (fun _ ↦ (1 : ℝ)) y * |f y| ∂Measure.pi μ :=
        integral_mul_piCondExp μ k.val (continuous_abs.measurable.comp hf) hind_meas
          (fun z ↦ by simpa using hf_bdd z) hind_bdd (hA_dep k)
      linarith
    have hrhs_eq : ∫ y, (A k).indicator (fun _ ↦ (1 : ℝ)) y * |f y| ∂Measure.pi μ =
        ∫ y in A k, |f y| ∂Measure.pi μ := by
      rw [← integral_indicator (hA_meas k)]
      congr 1; funext y
      by_cases hy : y ∈ A k <;> simp [hy]
    rw [hrhs_eq] at hstep1
    have hfin : (Measure.pi μ) (A k) ≠ ∞ := measure_ne_top _ _
    have hnn_int : IntegrableOn (fun y ↦ |f y|) (A k) (Measure.pi μ) :=
      (Integrable.of_bound (continuous_abs.measurable.comp hf).aestronglyMeasurable Cf
        (ae_of_all _ fun z ↦ by simpa using hf_bdd z)).integrableOn
    calc ENNReal.ofReal t * (Measure.pi μ) (A k)
        = ENNReal.ofReal (t * (Measure.pi μ).real (A k)) := by
          rw [ENNReal.ofReal_mul ht, Measure.real, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (∫ y in A k, |f y| ∂Measure.pi μ) := ENNReal.ofReal_le_ofReal hstep1
      _ = ∫⁻ y in A k, ENNReal.ofReal |f y| ∂Measure.pi μ :=
          ofReal_integral_eq_lintegral_ofReal hnn_int (ae_of_all _ fun _ ↦ abs_nonneg _)
  rw [← hA_union, measure_iUnion hA_disj hA_meas, lintegral_iUnion hA_meas hA_disj,
    tsum_fintype, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hterm k

/-- **Doob's `L^p` maximal inequality** for product-space conditional expectations `piCondExp`:
for any bounded measurable `f : (Fin n → E) → ℝ` and integer `p ≥ 2`,
`∫ (max_{k ≤ n} |piCondExp μ k f|)^p ≤ (p / (p - 1))^p * ∫ |f|^p`. -/
theorem integral_sup_abs_piCondExp_pow_le {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → E) → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf)
    {p : ℕ} (hp : 2 ≤ p) :
    let Mstar : (Fin n → E) → ℝ := fun y ↦
      Finset.univ.sup' ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
        (fun k : Fin (n + 1) ↦ |piCondExp μ k.val f y|)
    ∫ y, (Mstar y) ^ p ∂Measure.pi μ ≤
      ((p : ℝ) / ((p : ℝ) - 1)) ^ p * ∫ y, |f y| ^ p ∂Measure.pi μ := by
  intro Mstar
  have hCf : 0 ≤ Cf := nonneg_of_abs_le_pi μ hf_bdd
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hMstar_meas : Measurable Mstar :=
    measurable_finset_sup'_apply Finset.univ ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
      (fun (k : Fin (n + 1)) (y : Fin n → E) ↦ |piCondExp μ k.val f y|)
      (fun k _ ↦ continuous_abs.measurable.comp (measurable_piCondExp μ k.val hf))
  have hMstar_nn : ∀ y, 0 ≤ Mstar y := fun y ↦
    le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun k : Fin (n + 1) ↦ |piCondExp μ k.val f y|)
        (Finset.mem_univ ⟨0, Nat.succ_pos n⟩))
  have hMstar_bdd : ∀ y, Mstar y ≤ Cf := fun y ↦
    Finset.sup'_le _ _ fun k _ ↦ abs_piCondExp_le μ k.val hCf hf_bdd y
  have hMstar_p_int : Integrable (fun y ↦ (Mstar y) ^ p) (Measure.pi μ) :=
    Integrable.of_bound (hMstar_meas.pow_const p).aestronglyMeasurable (Cf ^ p)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hMstar_nn y) p)]
        exact pow_le_pow_left₀ (hMstar_nn y) (hMstar_bdd y) p)
  have hfp_int : Integrable (fun y ↦ |f y| ^ p) (Measure.pi μ) :=
    Integrable.of_bound ((continuous_abs.measurable.comp hf).pow_const p).aestronglyMeasurable
      (Cf ^ p) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd y) p)
  have hcross_nn (y : Fin n → E) :
      0 ≤ (p : ℝ) / ((p : ℝ) - 1) * (|f y| * (Mstar y) ^ (p - 1)) :=
    mul_nonneg (div_nonneg hp_pos.le hp1_pos.le)
      (mul_nonneg (abs_nonneg _) (pow_nonneg (hMstar_nn y) _))
  have hcross_int : Integrable
      (fun y ↦ (p : ℝ) / ((p : ℝ) - 1) * (|f y| * (Mstar y) ^ (p - 1))) (Measure.pi μ) :=
    Integrable.of_bound
      (measurable_const.mul ((continuous_abs.measurable.comp hf).mul
        (hMstar_meas.pow_const (p - 1)))).aestronglyMeasurable
      ((p : ℝ) / ((p : ℝ) - 1) * (Cf * Cf ^ (p - 1))) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hcross_nn y)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hf_bdd y) (pow_le_pow_left₀ (hMstar_nn y) (hMstar_bdd y) _)
            (pow_nonneg (hMstar_nn y) _) hCf)
          (div_nonneg hp_pos.le hp1_pos.le))
  have hkey_lin :
      ∫⁻ y, ENNReal.ofReal ((Mstar y) ^ p) ∂Measure.pi μ ≤
        ∫⁻ y, ENNReal.ofReal ((p : ℝ) / ((p : ℝ) - 1) * (|f y| * (Mstar y) ^ (p - 1)))
          ∂Measure.pi μ := by
    have hlayer := lintegral_comp_eq_lintegral_meas_le_mul (Measure.pi μ)
      (ae_of_all _ hMstar_nn) hMstar_meas.aemeasurable
      (g := fun t : ℝ ↦ (p : ℝ) * t ^ (p - 1))
      (fun t _ ↦ (continuous_const.mul (continuous_pow (p - 1))).intervalIntegrable 0 t)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦
        mul_nonneg hp_pos.le (pow_nonneg ht.le _)))
    have hLHS : ∀ y, ∫ t in (0 : ℝ)..Mstar y, (p : ℝ) * t ^ (p - 1) =
        (Mstar y) ^ p := fun y ↦ by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
      have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hsub, zero_pow (by omega), sub_zero, hcast]
      field_simp [hp_pos.ne']
    simp_rw [hLHS] at hlayer
    rw [hlayer]
    have hstep1 :
        ∫⁻ t in Ioi (0 : ℝ), (Measure.pi μ) {y | t ≤ Mstar y} *
            ENNReal.ofReal ((p : ℝ) * t ^ (p - 1)) ≤
          ∫⁻ t in Ioi (0 : ℝ),
            (∫⁻ y in {y | t ≤ Mstar y}, ENNReal.ofReal |f y| ∂Measure.pi μ) *
              ENNReal.ofReal ((p : ℝ) * t ^ (p - 2)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_nn : 0 ≤ t := le_of_lt ht
      have hpow : (p : ℝ) * t ^ (p - 1) = t * ((p : ℝ) * t ^ (p - 2)) := by
        have h1 : p - 1 = (p - 2) + 1 := by omega
        rw [h1, pow_succ]; ring
      rw [hpow, ENNReal.ofReal_mul ht_nn, ← mul_assoc, mul_comm ((Measure.pi μ) _)]
      gcongr
      exact doob_weak_max_ineq_piCondExp μ hf hf_bdd ht_nn
    have hstep2 :
        ∫⁻ t in Ioi (0 : ℝ),
            (∫⁻ y in {y | t ≤ Mstar y}, ENNReal.ofReal |f y| ∂Measure.pi μ) *
              ENNReal.ofReal ((p : ℝ) * t ^ (p - 2)) =
          ∫⁻ y, ENNReal.ofReal ((p : ℝ) / ((p : ℝ) - 1) * (|f y| * (Mstar y) ^ (p - 1)))
            ∂Measure.pi μ := by
      let S_ty : Set (ℝ × (Fin n → E)) := {p_ty | p_ty.1 ≤ Mstar p_ty.2}
      let ker : ℝ × (Fin n → E) → ℝ≥0∞ := fun p_ty ↦
        ENNReal.ofReal |f p_ty.2| * ENNReal.ofReal ((p : ℝ) * p_ty.1 ^ (p - 2))
      have hof_abs_meas : Measurable (fun y ↦ ENNReal.ofReal |f y|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)
      have hrew : ∀ t : ℝ,
          (∫⁻ y in {y | t ≤ Mstar y}, ENNReal.ofReal |f y| ∂Measure.pi μ) *
              ENNReal.ofReal ((p : ℝ) * t ^ (p - 2)) =
            ∫⁻ y, S_ty.indicator ker (t, y) ∂Measure.pi μ := fun t ↦ by
        rw [← lintegral_mul_const _ hof_abs_meas, ← lintegral_indicator
          (measurableSet_le measurable_const hMstar_meas)]
        refine lintegral_congr fun y ↦ ?_
        by_cases hty : t ≤ Mstar y <;> simp [S_ty, ker, hty]
      simp_rw [hrew]
      have hset_meas : MeasurableSet S_ty :=
        measurableSet_le measurable_fst (hMstar_meas.comp measurable_snd)
      have hfun_meas : AEMeasurable (Function.uncurry fun t y ↦ S_ty.indicator ker (t, y))
          ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.pi μ)) :=
        ((ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp (hf.comp measurable_snd))).mul
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (measurable_fst.pow_const (p - 2))))).indicator
          hset_meas |>.aemeasurable
      rw [lintegral_lintegral_swap hfun_meas]
      congr 1; funext y
      have hof_pow_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((p : ℝ) * t ^ (p - 2))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (p - 2)))
      have hinner :
          ∫⁻ t in Ioi (0 : ℝ), S_ty.indicator ker (t, y) =
            ENNReal.ofReal |f y| *
              ∫⁻ t in Ioc (0 : ℝ) (Mstar y), ENNReal.ofReal ((p : ℝ) * t ^ (p - 2)) := by
        have heq : ∀ t ∈ Ioi (0 : ℝ),
            S_ty.indicator ker (t, y) =
              (Ioc (0 : ℝ) (Mstar y)).indicator
                (fun t ↦ ENNReal.ofReal |f y| * ENNReal.ofReal ((p : ℝ) * t ^ (p - 2))) t := by
          intro t ht
          by_cases hty : t ≤ Mstar y
          · have hmem : t ∈ Ioc (0 : ℝ) (Mstar y) := ⟨ht, hty⟩
            simp [S_ty, ker, hty, hmem]
          · have hmem : t ∉ Ioc (0 : ℝ) (Mstar y) := fun h ↦ hty h.2
            simp [S_ty, ker, hty, hmem]
        rw [setLIntegral_congr_fun measurableSet_Ioi heq,
          lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self,
          lintegral_const_mul _ hof_pow_meas]
      rw [hinner]
      have hint_val :
          ∫⁻ t in Ioc (0 : ℝ) (Mstar y), ENNReal.ofReal ((p : ℝ) * t ^ (p - 2)) =
            ENNReal.ofReal ((p : ℝ) / ((p : ℝ) - 1) * (Mstar y) ^ (p - 1)) := by
        have hio : IntegrableOn (fun t : ℝ ↦ (p : ℝ) * t ^ (p - 2))
            (Ioc 0 (Mstar y)) volume :=
          (continuous_const.mul (continuous_pow (p - 2))).integrableOn_Ioc
        rw [← ofReal_integral_eq_lintegral_ofReal hio
          ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦
            mul_nonneg hp_pos.le (pow_nonneg ht.1.le _)))]
        congr 1
        rw [← intervalIntegral.integral_of_le (hMstar_nn y),
          intervalIntegral.integral_const_mul, integral_pow]
        have hsub : p - 2 + 1 = p - 1 := by omega
        have hcast : ((p - 2 : ℕ) : ℝ) + 1 = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub, zero_pow (by omega), sub_zero, hcast]
        ring
      rw [hint_val, ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1; ring
    exact hstep1.trans_eq hstep2
  have hkey : ∫ y, (Mstar y) ^ p ∂Measure.pi μ ≤
      ∫ y, (p : ℝ) / ((p : ℝ) - 1) * (|f y| * (Mstar y) ^ (p - 1)) ∂Measure.pi μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hMstar_p_int
          (ae_of_all _ fun y ↦ pow_nonneg (hMstar_nn y) p),
      ← ofReal_integral_eq_lintegral_ofReal hcross_int (ae_of_all _ hcross_nn)] at hkey_lin
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hcross_nn)).1 hkey_lin
  have hyoung : ∀ y,
      (p : ℝ) / ((p : ℝ) - 1) * (|f y| * (Mstar y) ^ (p - 1)) ≤
        (1 / (p : ℝ)) * (((p : ℝ) / ((p : ℝ) - 1)) ^ p * |f y| ^ p) +
          (((p : ℝ) - 1) / (p : ℝ)) * (Mstar y) ^ p := fun y ↦ by
    have hw1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hw2 : (0 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by positivity
    have hwsum : 1 / (p : ℝ) + ((p : ℝ) - 1) / (p : ℝ) = 1 := by field_simp [hp_pos.ne']; ring
    have ha : (0 : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ p * |f y| ^ p := by positivity
    have hb : (0 : ℝ) ≤ (Mstar y) ^ p := pow_nonneg (hMstar_nn y) p
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hwsum
    have h1 : (((p : ℝ) / ((p : ℝ) - 1)) ^ p * |f y| ^ p) ^ (1 / (p : ℝ)) =
        (p : ℝ) / ((p : ℝ) - 1) * |f y| := by
      rw [← mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hmul : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [hp_pos.ne']
      rw [hmul, Real.rpow_one]
    have h2 : ((Mstar y) ^ p) ^ (((p : ℝ) - 1) / (p : ℝ)) = (Mstar y) ^ (p - 1) := by
      rw [← Real.rpow_natCast (Mstar y) p, ← Real.rpow_mul (hMstar_nn y)]
      have hmul : (p : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) = ((p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hp_pos.ne']
      rw [hmul, Real.rpow_natCast]
    rw [h1, h2] at hgm
    linarith
  have hcomb : ∫ y, (Mstar y) ^ p ∂Measure.pi μ ≤
      (1 / (p : ℝ)) * (((p : ℝ) / ((p : ℝ) - 1)) ^ p * ∫ y, |f y| ^ p ∂Measure.pi μ) +
        (((p : ℝ) - 1) / (p : ℝ)) * ∫ y, (Mstar y) ^ p ∂Measure.pi μ := by
    calc ∫ y, (Mstar y) ^ p ∂Measure.pi μ
        ≤ ∫ y, (p : ℝ) / ((p : ℝ) - 1) *
            (|f y| * (Mstar y) ^ (p - 1)) ∂Measure.pi μ := hkey
      _ ≤ ∫ y, ((1 / (p : ℝ)) * (((p : ℝ) / ((p : ℝ) - 1)) ^ p * |f y| ^ p) +
            (((p : ℝ) - 1) / (p : ℝ)) * (Mstar y) ^ p) ∂Measure.pi μ :=
          integral_mono hcross_int
            (((hfp_int.const_mul _).const_mul _).add (hMstar_p_int.const_mul _)) hyoung
      _ = _ := by
          rw [integral_add ((hfp_int.const_mul _).const_mul _) (hMstar_p_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have hsub : (1 / (p : ℝ)) * ∫ y, (Mstar y) ^ p ∂Measure.pi μ ≤
      (1 / (p : ℝ)) *
        (((p : ℝ) / ((p : ℝ) - 1)) ^ p * ∫ y, |f y| ^ p ∂Measure.pi μ) := by
    have hident : 1 - ((p : ℝ) - 1) / (p : ℝ) = 1 / (p : ℝ) := by
      field_simp [hp_pos.ne']; ring
    calc (1 / (p : ℝ)) * ∫ y, (Mstar y) ^ p ∂Measure.pi μ
        = (1 - ((p : ℝ) - 1) / (p : ℝ)) *
            ∫ y, (Mstar y) ^ p ∂Measure.pi μ := by rw [hident]
      _ = ∫ y, (Mstar y) ^ p ∂Measure.pi μ -
            (((p : ℝ) - 1) / (p : ℝ)) * ∫ y, (Mstar y) ^ p ∂Measure.pi μ := by ring
      _ ≤ (1 / (p : ℝ)) *
            (((p : ℝ) / ((p : ℝ) - 1)) ^ p * ∫ y, |f y| ^ p ∂Measure.pi μ) := by
          linarith [hcomb]
  exact le_of_mul_le_mul_left hsub (by positivity : (0 : ℝ) < 1 / (p : ℝ))

private lemma doob_const_le_four {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m : ℝ) / ((2 * m : ℝ) - 1)) ^ (2 * m) ≤ 4 := by
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have hden : (0 : ℝ) < (2 * m : ℝ) - 1 := by linarith
    have h1 : (2 * m : ℝ) / ((2 * m : ℝ) - 1) = 1 + 1 / ((2 * m : ℝ) - 1) := by
      field_simp [hden.ne']; ring
    rw [h1]
    have hexp : 1 + 1 / ((2 * m : ℝ) - 1) ≤ Real.exp (1 / ((2 * m : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((2 * m : ℝ) - 1))]
    calc (1 + 1 / ((2 * m : ℝ) - 1)) ^ (2 * m)
        ≤ (Real.exp (1 / ((2 * m : ℝ) - 1))) ^ (2 * m) :=
          pow_le_pow_left₀ (by positivity) hexp _
      _ = Real.exp ((2 * m : ℝ) / ((2 * m : ℝ) - 1)) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (4 / 3 : ℝ) := by
          refine Real.exp_le_exp.2 ?_
          rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]; linarith
      _ ≤ 4 := by
          have h2 : Real.exp (4 / 3 : ℝ) ^ 3 = Real.exp 4 := by
            rw [← Real.exp_natCast_mul]; norm_num
          have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have h4 : Real.exp 4 < 4 ^ 3 := by
            have h12 : Real.exp 1 ^ 4 < (2.72 : ℝ) ^ 4 :=
              pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le
                (by norm_num)
            have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
            rw [he4]; linarith [h12, show (2.72 : ℝ) ^ 4 < 4 ^ 3 by norm_num]
          nlinarith [Real.exp_pos (4 / 3 : ℝ), sq_nonneg (Real.exp (4 / 3 : ℝ) - 4),
            show Real.exp (4 / 3 : ℝ) ^ 3 < 4 ^ 3 from h2.symm ▸ h4]

private lemma abs_mul_pow_le_sq_add_pow {x y : ℝ} {m r : ℕ} (hm : 1 ≤ m)
    (hr2 : 2 ≤ r) (hr2m : r ≤ 2 * m) :
    |x| ^ (2 * m - r) * |y| ^ r ≤ x ^ (2 * m - 2) * y ^ 2 + y ^ (2 * m) := by
  have heven1 : x ^ (2 * m - 2) = |x| ^ (2 * m - 2) := by
    have : Even (2 * m - 2) := ⟨m - 1, by omega⟩
    exact (this.pow_abs x).symm
  have heven2 : y ^ (2 * m) = |y| ^ (2 * m) := (even_two_mul m).pow_abs y |>.symm
  have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  rw [heven1, heven2, hsq]
  rcases le_total |x| |y| with hxy | hyx
  · calc |x| ^ (2 * m - r) * |y| ^ r
        ≤ |y| ^ (2 * m - r) * |y| ^ r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxy _) (by positivity)
      _ = |y| ^ (2 * m) := by rw [← pow_add, Nat.sub_add_cancel hr2m]
      _ ≤ |x| ^ (2 * m - 2) * |y| ^ 2 + |y| ^ (2 * m) := le_add_of_nonneg_left (by positivity)
  · have hsplit : |y| ^ r = |y| ^ (r - 2) * |y| ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hr2]
    calc |x| ^ (2 * m - r) * |y| ^ r
        = |x| ^ (2 * m - r) * |y| ^ (r - 2) * |y| ^ 2 := by rw [hsplit, mul_assoc]
      _ ≤ |x| ^ (2 * m - r) * |x| ^ (r - 2) * |y| ^ 2 := by
          gcongr
      _ = |x| ^ (2 * m - 2) * |y| ^ 2 := by
          rw [← pow_add]; congr 2; omega
      _ ≤ |x| ^ (2 * m - 2) * |y| ^ 2 + |y| ^ (2 * m) := le_add_of_nonneg_right (by positivity)

/-- **Even-order Burkholder–Rosenthal inequality on product spaces**: for any bounded measurable
`f : (Fin n → E) → ℝ` and `m ≥ 1`, letting `D j = piCondExp μ (j + 1) f - piCondExp μ j f`
and `V j = piCondExp μ j (D j ^ 2)`,
`∫ (f - ∫ f)^(2m) ≤ burkholderEvenConst m * (∫ (∑ j, V j)^m + ∑ j, ∫ D j^(2m))`. -/
theorem integral_sub_mean_pow_two_mul_le_pi {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → E) → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf)
    {m : ℕ} (hm : 1 ≤ m) :
    let D : Fin n → (Fin n → E) → ℝ := fun j y ↦
      piCondExp μ (j.val + 1) f y - piCondExp μ j.val f y
    let V : Fin n → (Fin n → E) → ℝ := fun j y ↦
      piCondExp μ j.val (fun z ↦ (D j z) ^ 2) y
    ∫ y, (f y - ∫ z, f z ∂Measure.pi μ) ^ (2 * m) ∂Measure.pi μ ≤
      burkholderEvenConst m *
        (∫ y, (∑ j : Fin n, V j y) ^ m ∂Measure.pi μ +
          ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ) := by
  intro D V
  have hCf : 0 ≤ Cf := nonneg_of_abs_le_pi μ hf_bdd
  let g : (Fin n → E) → ℝ := fun y ↦ f y - ∫ z, f z ∂Measure.pi μ
  have hg_meas : Measurable g := hf.sub measurable_const
  have hg_bdd : ∀ y, |g y| ≤ 2 * Cf := fun y ↦ by
    have hmean : |∫ z, f z ∂Measure.pi μ| ≤ Cf := by
      simpa [piCondExp_zero] using abs_piCondExp_le μ 0 hCf hf_bdd y
    calc |f y - ∫ z, f z ∂Measure.pi μ|
        ≤ |f y| + |∫ z, f z ∂Measure.pi μ| := abs_sub _ _
      _ ≤ Cf + Cf := add_le_add (hf_bdd y) hmean
      _ = 2 * Cf := by ring
  let M : ℕ → (Fin n → E) → ℝ := fun k y ↦ piCondExp μ k g y
  have hM_meas (k : ℕ) : Measurable (M k) := measurable_piCondExp μ k hg_meas
  have hM_bdd (k : ℕ) (y : Fin n → E) : |M k y| ≤ 2 * Cf :=
    abs_piCondExp_le μ k (by positivity) hg_bdd y
  have hM0 (y : Fin n → E) : M 0 y = 0 := by
    simp only [M, piCondExp_zero, g]
    rw [integral_sub (Integrable.of_bound hf.aestronglyMeasurable Cf
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hf_bdd z))) (integrable_const _)]
    simp
  have hMn (y : Fin n → E) : M n y = g y := piCondExp_of_ge μ le_rfl g y
  have hD_eq (j : Fin n) (y : Fin n → E) : D j y = M (j.val + 1) y - M j.val y := by
    simp only [D, M, piCondExp_def, g]
    have hint (k : ℕ) : Integrable (fun y' ↦ f (splice k y y')) (Measure.pi μ) :=
      Integrable.of_bound (hf.comp ((measurable_splice k).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable Cf
        (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hf_bdd _))
    rw [integral_sub (hint (j.val + 1)) (integrable_const _),
      integral_sub (hint j.val) (integrable_const _)]
    simp
  have hD_meas (j : Fin n) : Measurable (D j) :=
    (measurable_piCondExp μ (j.val + 1) hf).sub (measurable_piCondExp μ j.val hf)
  have hD_bdd (j : Fin n) (y : Fin n → E) : |D j y| ≤ 2 * Cf := by
    calc |D j y| ≤ |piCondExp μ (j.val + 1) f y| + |piCondExp μ j.val f y| := abs_sub _ _
      _ ≤ Cf + Cf := add_le_add (abs_piCondExp_le μ _ hCf hf_bdd y)
          (abs_piCondExp_le μ _ hCf hf_bdd y)
      _ = 2 * Cf := by ring
  have hV_meas (j : Fin n) : Measurable (V j) :=
    measurable_piCondExp μ j.val ((hD_meas j).pow_const 2)
  have hV_nn (j : Fin n) (y : Fin n → E) : 0 ≤ V j y :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hV_bdd (j : Fin n) (y : Fin n → E) : |V j y| ≤ (2 * Cf) ^ 2 :=
    abs_piCondExp_le μ j.val (sq_nonneg _)
      (fun z ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd j z) 2) y
  let Q : (Fin n → E) → ℝ := fun y ↦ ∑ j : Fin n, V j y
  have hQ_meas : Measurable Q := Finset.measurable_sum _ fun j _ ↦ hV_meas j
  have hQ_nn (y : Fin n → E) : 0 ≤ Q y := Finset.sum_nonneg fun j _ ↦ hV_nn j y
  have hQ_bdd (y : Fin n → E) : |Q y| ≤ (n : ℝ) * (2 * Cf) ^ 2 := by
    rw [abs_of_nonneg (hQ_nn y)]
    calc ∑ j : Fin n, V j y ≤ ∑ _j : Fin n, (2 * Cf) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hV_bdd j y)
      _ = (n : ℝ) * (2 * Cf) ^ 2 := by simp
  let Mstar : (Fin n → E) → ℝ := fun y ↦
    Finset.univ.sup' ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
      (fun k : Fin (n + 1) ↦ |M k.val y|)
  have hMstar_meas : Measurable Mstar :=
    measurable_finset_sup'_apply Finset.univ ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
      (fun (k : Fin (n + 1)) (y : Fin n → E) ↦ |M k.val y|)
      (fun k _ ↦ continuous_abs.measurable.comp (hM_meas k.val))
  have hMstar_nn (y : Fin n → E) : 0 ≤ Mstar y :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun k : Fin (n + 1) ↦ |M k.val y|)
        (Finset.mem_univ ⟨0, Nat.succ_pos n⟩))
  have hMstar_bdd (y : Fin n → E) : Mstar y ≤ 2 * Cf :=
    Finset.sup'_le _ _ fun k _ ↦ hM_bdd k.val y
  have hM_le_Mstar (j : Fin n) (y : Fin n → E) : |M j.val y| ≤ Mstar y :=
    Finset.le_sup' (f := fun k : Fin (n + 1) ↦ |M k.val y|)
      (Finset.mem_univ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
  have htelesc (y : Fin n → E) :
      (g y) ^ (2 * m) = ∑ j : Fin n, ((M (j.val + 1) y) ^ (2 * m) - (M j.val y) ^ (2 * m)) := by
    have hsum :
        ∑ j : Fin n, ((M (j.val + 1) y) ^ (2 * m) - (M j.val y) ^ (2 * m)) =
          (M n y) ^ (2 * m) - (M 0 y) ^ (2 * m) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (M (k + 1) y) ^ (2 * m) - (M k y) ^ (2 * m)),
        Finset.sum_range_sub (fun k ↦ (M k y) ^ (2 * m)) n]
    rw [hMn y, hM0 y, zero_pow (by omega), sub_zero] at hsum
    exact hsum.symm
  have hstep_int (j : Fin n) :
      ∫ y, ((M (j.val + 1) y) ^ (2 * m) - (M j.val y) ^ (2 * m)) ∂Measure.pi μ ≤
        (2 : ℝ) ^ (2 * m) *
          (∫ y, (M j.val y) ^ (2 * m - 2) * V j y ∂Measure.pi μ +
            ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ) := by
    have hbinom (y : Fin n → E) :
        (M (j.val + 1) y) ^ (2 * m) - (M j.val y) ^ (2 * m) =
          (2 * m : ℝ) * (M j.val y) ^ (2 * m - 1) * D j y +
            ∑ r ∈ Finset.Icc 2 (2 * m),
              ((Nat.choose (2 * m) r : ℝ) * (M j.val y) ^ (2 * m - r) * (D j y) ^ r) := by
      have hadd : M (j.val + 1) y = D j y + M j.val y := by rw [hD_eq]; ring
      rw [hadd, add_pow]
      have h0 : 0 ∈ Finset.range (2 * m + 1) := Finset.mem_range.2 (by omega)
      have h1 : 1 ∈ (Finset.range (2 * m + 1)).erase 0 :=
        Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have hrem : ((Finset.range (2 * m + 1)).erase 0).erase 1 = Finset.Icc 2 (2 * m) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hrem]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one, Nat.sub_zero,
        Nat.choose_one_right, Nat.cast_mul, Nat.cast_ofNat, pow_one]
      have hsum_comm : ∑ r ∈ Finset.Icc 2 (2 * m),
          (D j y) ^ r * (M j.val y) ^ (2 * m - r) * (Nat.choose (2 * m) r : ℝ) =
          ∑ r ∈ Finset.Icc 2 (2 * m),
          (Nat.choose (2 * m) r : ℝ) * (M j.val y) ^ (2 * m - r) * (D j y) ^ r := by
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsum_comm]; ring
    have hortho :
        ∫ y, (2 * m : ℝ) * (M j.val y) ^ (2 * m - 1) * D j y ∂Measure.pi μ = 0 := by
      have h1 : ∫ y, ((2 * m : ℝ) * (M j.val y) ^ (2 * m - 1)) * piCondExp μ j.val (D j) y
          ∂Measure.pi μ =
          ∫ y, ((2 * m : ℝ) * (M j.val y) ^ (2 * m - 1)) * D j y ∂Measure.pi μ :=
        integral_mul_piCondExp μ j.val (hD_meas j)
          (measurable_const.mul ((hM_meas j.val).pow_const _)) (hD_bdd j)
          (fun y ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hM_bdd j.val y) _) (by positivity))
          (fun y y' ↦ by simp [M, piCondExp_splice_eq])
      have hzero : ∀ y, piCondExp μ j.val (D j) y = 0 := fun y ↦ by
        have hEq : D j = fun z ↦ M (j.val + 1) z - M j.val z := funext (hD_eq j)
        rw [hEq, piCondExp_def]
        have hint (k : ℕ) : Integrable (fun y' ↦ M k (splice j.val y y')) (Measure.pi μ) :=
          Integrable.of_bound ((hM_meas k).comp ((measurable_splice j.val).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable (2 * Cf)
            (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hM_bdd k _))
        rw [integral_sub (hint (j.val + 1)) (hint j.val)]
        have h1' : ∫ y', M (j.val + 1) (splice j.val y y') ∂Measure.pi μ = M j.val y :=
          piCondExp_piCondExp μ (Nat.le_succ j.val) hg_meas hg_bdd y
        have h2' : ∫ y', M j.val (splice j.val y y') ∂Measure.pi μ = M j.val y :=
          piCondExp_piCondExp μ le_rfl hg_meas hg_bdd y
        rw [h1', h2', sub_self]
      rw [← h1]
      simp [hzero]
    have hpt (y : Fin n → E) :
        ∑ r ∈ Finset.Icc 2 (2 * m),
          (Nat.choose (2 * m) r : ℝ) * (M j.val y) ^ (2 * m - r) * (D j y) ^ r ≤
        (2 : ℝ) ^ (2 * m) * ((M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 + (D j y) ^ (2 * m)) := by
      have hterm_le : ∀ r ∈ Finset.Icc 2 (2 * m),
          (Nat.choose (2 * m) r : ℝ) * (M j.val y) ^ (2 * m - r) * (D j y) ^ r ≤
            (Nat.choose (2 * m) r : ℝ) *
              ((M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 + (D j y) ^ (2 * m)) := fun r hr ↦ by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc (M j.val y) ^ (2 * m - r) * (D j y) ^ r
            ≤ |(M j.val y) ^ (2 * m - r) * (D j y) ^ r| := le_abs_self _
          _ = |M j.val y| ^ (2 * m - r) * |D j y| ^ r := by rw [abs_mul, abs_pow, abs_pow]
          _ ≤ (M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 + (D j y) ^ (2 * m) :=
              abs_mul_pow_le_sq_add_pow hm (Finset.mem_Icc.1 hr).1 (Finset.mem_Icc.1 hr).2
      have hsum_choose :
          ∑ r ∈ Finset.Icc 2 (2 * m), (Nat.choose (2 * m) r : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
        have hsub : Finset.Icc 2 (2 * m) ⊆ Finset.range (2 * m + 1) := by
          intro r hr; simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
        calc ∑ r ∈ Finset.Icc 2 (2 * m), (Nat.choose (2 * m) r : ℝ)
            ≤ ∑ r ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) r : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
          _ = (2 : ℝ) ^ (2 * m) := by exact_mod_cast Nat.sum_range_choose (2 * m)
      have hnn : 0 ≤ (M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 + (D j y) ^ (2 * m) := by
        have h1 : 0 ≤ (M j.val y) ^ (2 * m - 2) := Even.pow_nonneg ⟨m - 1, by omega⟩ _
        have h2 : 0 ≤ (D j y) ^ (2 * m) := (even_two_mul m).pow_nonneg _
        positivity
      calc ∑ r ∈ Finset.Icc 2 (2 * m),
              (Nat.choose (2 * m) r : ℝ) * (M j.val y) ^ (2 * m - r) * (D j y) ^ r
          ≤ ∑ r ∈ Finset.Icc 2 (2 * m),
              (Nat.choose (2 * m) r : ℝ) *
                ((M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 + (D j y) ^ (2 * m)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ r ∈ Finset.Icc 2 (2 * m), (Nat.choose (2 * m) r : ℝ)) *
              ((M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 + (D j y) ^ (2 * m)) := by
            rw [Finset.sum_mul]
        _ ≤ (2 : ℝ) ^ (2 * m) *
              ((M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 + (D j y) ^ (2 * m)) :=
            mul_le_mul_of_nonneg_right hsum_choose hnn
    have hint_lin : Integrable (fun y ↦ (2 * m : ℝ) * (M j.val y) ^ (2 * m - 1) * D j y)
        (Measure.pi μ) :=
      Integrable.of_bound
        ((measurable_const.mul ((hM_meas j.val).pow_const _)).mul (hD_meas j)).aestronglyMeasurable
        ((2 * m : ℝ) * (2 * Cf) ^ (2 * m - 1) * (2 * Cf)) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
          gcongr <;> [exact hM_bdd j.val y; exact hD_bdd j y])
    have hint_rem : Integrable (fun y ↦ ∑ r ∈ Finset.Icc 2 (2 * m),
        (Nat.choose (2 * m) r : ℝ) * (M j.val y) ^ (2 * m - r) * (D j y) ^ r) (Measure.pi μ) :=
      integrable_finsetSum _ fun r _ ↦ Integrable.of_bound
        ((measurable_const.mul ((hM_meas j.val).pow_const _)).mul
          ((hD_meas j).pow_const _)).aestronglyMeasurable
        ((Nat.choose (2 * m) r : ℝ) * (2 * Cf) ^ (2 * m - r) * (2 * Cf) ^ r)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_pow, abs_pow]
          gcongr <;> [exact hM_bdd j.val y; exact hD_bdd j y])
    have hint_M2D2 :
        Integrable (fun y ↦ (M j.val y) ^ (2 * m - 2) * (D j y) ^ 2) (Measure.pi μ) :=
      Integrable.of_bound
        (((hM_meas j.val).pow_const _).mul ((hD_meas j).pow_const 2)).aestronglyMeasurable
        ((2 * Cf) ^ (2 * m - 2) * (2 * Cf) ^ 2) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          gcongr <;> [exact hM_bdd j.val y; exact hD_bdd j y])
    have hint_D2m : Integrable (fun y ↦ (D j y) ^ (2 * m)) (Measure.pi μ) :=
      Integrable.of_bound ((hD_meas j).pow_const (2 * m)).aestronglyMeasurable ((2 * Cf) ^ (2 * m))
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd j y) _)
    have hV_swap : ∫ y, (M j.val y) ^ (2 * m - 2) * V j y ∂Measure.pi μ =
        ∫ y, (M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 ∂Measure.pi μ :=
      integral_mul_piCondExp μ j.val ((hD_meas j).pow_const 2) ((hM_meas j.val).pow_const _)
        (fun z ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd j z) 2)
        (fun z ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_bdd j.val z) _)
        (fun y y' ↦ by simp [M, piCondExp_splice_eq])
    calc ∫ y, ((M (j.val + 1) y) ^ (2 * m) - (M j.val y) ^ (2 * m)) ∂Measure.pi μ
        = ∫ y, ((2 * m : ℝ) * (M j.val y) ^ (2 * m - 1) * D j y +
            ∑ r ∈ Finset.Icc 2 (2 * m),
              (Nat.choose (2 * m) r : ℝ) * (M j.val y) ^ (2 * m - r) * (D j y) ^ r)
            ∂Measure.pi μ := by congr 1; funext y; exact hbinom y
      _ = ∫ y, ∑ r ∈ Finset.Icc 2 (2 * m),
            (Nat.choose (2 * m) r : ℝ) * (M j.val y) ^ (2 * m - r) * (D j y) ^ r
            ∂Measure.pi μ := by rw [integral_add hint_lin hint_rem, hortho, zero_add]
      _ ≤ ∫ y, (2 : ℝ) ^ (2 * m) *
            ((M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 + (D j y) ^ (2 * m)) ∂Measure.pi μ :=
          integral_mono hint_rem ((hint_M2D2.add hint_D2m).const_mul _) hpt
      _ = (2 : ℝ) ^ (2 * m) *
            (∫ y, (M j.val y) ^ (2 * m - 2) * (D j y) ^ 2 ∂Measure.pi μ +
              ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ) := by
          rw [integral_const_mul, integral_add hint_M2D2 hint_D2m]
      _ = (2 : ℝ) ^ (2 * m) *
            (∫ y, (M j.val y) ^ (2 * m - 2) * V j y ∂Measure.pi μ +
              ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ) := by rw [hV_swap]
  have hint_step (j : Fin n) :
      Integrable (fun y ↦ (M (j.val + 1) y) ^ (2 * m) - (M j.val y) ^ (2 * m)) (Measure.pi μ) :=
    (Integrable.of_bound ((hM_meas (j.val + 1)).pow_const _).aestronglyMeasurable
      ((2 * Cf) ^ (2 * m)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_bdd _ y) _)).sub
    (Integrable.of_bound ((hM_meas j.val).pow_const _).aestronglyMeasurable
      ((2 * Cf) ^ (2 * m)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_bdd _ y) _))
  have hint_MV (j : Fin n) :
      Integrable (fun y ↦ (M j.val y) ^ (2 * m - 2) * V j y) (Measure.pi μ) :=
    Integrable.of_bound (((hM_meas j.val).pow_const _).mul (hV_meas j)).aestronglyMeasurable
      ((2 * Cf) ^ (2 * m - 2) * (2 * Cf) ^ 2) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hM_bdd j.val y) _) (hV_bdd j y)
          (abs_nonneg _) (by positivity))
  have hint_MstarQ : Integrable (fun y ↦ (Mstar y) ^ (2 * m - 2) * Q y) (Measure.pi μ) :=
    Integrable.of_bound ((hMstar_meas.pow_const _).mul hQ_meas).aestronglyMeasurable
      ((2 * Cf) ^ (2 * m - 2) * ((n : ℝ) * (2 * Cf) ^ 2)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hMstar_nn y) _)]
        exact mul_le_mul (pow_le_pow_left₀ (hMstar_nn y) (hMstar_bdd y) _) (hQ_bdd y)
          (abs_nonneg _) (by positivity))
  have hmain_sum :
      ∫ y, (g y) ^ (2 * m) ∂Measure.pi μ ≤
        (2 : ℝ) ^ (2 * m) * ∫ y, (Mstar y) ^ (2 * m - 2) * Q y ∂Measure.pi μ +
          (2 : ℝ) ^ (2 * m) * ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ := by
    have h1 : ∫ y, (g y) ^ (2 * m) ∂Measure.pi μ =
        ∑ j : Fin n,
          ∫ y, ((M (j.val + 1) y) ^ (2 * m) - (M j.val y) ^ (2 * m)) ∂Measure.pi μ := by
      rw [← integral_finsetSum _ fun j _ ↦ hint_step j]
      congr 1; funext y; exact htelesc y
    rw [h1]
    calc ∑ j : Fin n,
            ∫ y, ((M (j.val + 1) y) ^ (2 * m) - (M j.val y) ^ (2 * m)) ∂Measure.pi μ
        ≤ ∑ j : Fin n, (2 : ℝ) ^ (2 * m) *
            (∫ y, (M j.val y) ^ (2 * m - 2) * V j y ∂Measure.pi μ +
              ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ) :=
          Finset.sum_le_sum fun j _ ↦ hstep_int j
      _ = (2 : ℝ) ^ (2 * m) *
            (∑ j : Fin n, ∫ y, (M j.val y) ^ (2 * m - 2) * V j y ∂Measure.pi μ) +
            (2 : ℝ) ^ (2 * m) * ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (2 * m) * ∫ y, (Mstar y) ^ (2 * m - 2) * Q y ∂Measure.pi μ +
            (2 : ℝ) ^ (2 * m) * ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ := by
          gcongr
          rw [← integral_finsetSum _ fun j _ ↦ hint_MV j]
          refine integral_mono (integrable_finsetSum _ fun j _ ↦ hint_MV j)
            hint_MstarQ fun y ↦ ?_
          calc ∑ j : Fin n, (M j.val y) ^ (2 * m - 2) * V j y
              ≤ ∑ j : Fin n, (Mstar y) ^ (2 * m - 2) * V j y := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hV_nn j y)
                have hev : (M j.val y) ^ (2 * m - 2) = |M j.val y| ^ (2 * m - 2) :=
                  (Even.pow_abs ⟨m - 1, by omega⟩ _).symm
                rw [hev]
                exact pow_le_pow_left₀ (abs_nonneg _) (hM_le_Mstar j y) _
            _ = (Mstar y) ^ (2 * m - 2) * Q y := by rw [← Finset.mul_sum]
  have hint_Qm : Integrable (fun y ↦ (Q y) ^ m) (Measure.pi μ) :=
    Integrable.of_bound (hQ_meas.pow_const m).aestronglyMeasurable
      (((n : ℝ) * (2 * Cf) ^ 2) ^ m) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ_bdd y) m)
  have hint_Mstar2m : Integrable (fun y ↦ (Mstar y) ^ (2 * m)) (Measure.pi μ) :=
    Integrable.of_bound (hMstar_meas.pow_const (2 * m)).aestronglyMeasurable
      ((2 * Cf) ^ (2 * m)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hMstar_nn y) _)]
        exact pow_le_pow_left₀ (hMstar_nn y) (hMstar_bdd y) _)
  by_cases hm1 : m = 1
  · subst hm1
    simp only [mul_one, Nat.sub_self, pow_zero, one_mul, pow_one] at hmain_sum ⊢
    have hC1 : (2 : ℝ) ^ 2 ≤ burkholderEvenConst 1 := by
      rw [burkholderEvenConst_def]; norm_num
    have hnn_rhs :
        0 ≤ ∫ y, Q y ∂Measure.pi μ + ∑ j : Fin n, ∫ y, (D j y) ^ 2 ∂Measure.pi μ :=
      add_nonneg (integral_nonneg hQ_nn)
        (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    calc ∫ y, (g y) ^ 2 ∂Measure.pi μ
        ≤ (2 : ℝ) ^ 2 * (∫ y, Q y ∂Measure.pi μ +
            ∑ j : Fin n, ∫ y, (D j y) ^ 2 ∂Measure.pi μ) := by linarith
      _ ≤ burkholderEvenConst 1 * (∫ y, Q y ∂Measure.pi μ +
            ∑ j : Fin n, ∫ y, (D j y) ^ 2 ∂Measure.pi μ) :=
          mul_le_mul_of_nonneg_right hC1 hnn_rhs
  · have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hyoung_pt : ∀ y,
        (2 : ℝ) ^ (2 * m) * ((Mstar y) ^ (2 * m - 2) * Q y) ≤
          (1 / 8 : ℝ) * (Mstar y) ^ (2 * m) +
            ((2 : ℝ) ^ (2 * m) * 8) ^ m * (Q y) ^ m := fun y ↦ by
      have hw1 : (0 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) := by positivity
      have hw2 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      have hwsum : ((m : ℝ) - 1) / (m : ℝ) + 1 / (m : ℝ) = 1 := by
        field_simp [hm_pos.ne']; ring
      have ha : (0 : ℝ) ≤ (1 / 8 : ℝ) * (Mstar y) ^ (2 * m) :=
        mul_nonneg (by norm_num) (pow_nonneg (hMstar_nn y) _)
      have hb : (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * m) * 8) ^ m * (Q y) ^ m :=
        mul_nonneg (by positivity) (pow_nonneg (hQ_nn y) m)
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hwsum
      have h1 : ((1 / 8 : ℝ) * (Mstar y) ^ (2 * m)) ^ (((m : ℝ) - 1) / (m : ℝ)) =
          (1 / 8 : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) * (Mstar y) ^ (2 * m - 2) := by
        rw [Real.mul_rpow (by positivity) (pow_nonneg (hMstar_nn y) _),
          ← Real.rpow_natCast (Mstar y) (2 * m), ← Real.rpow_mul (hMstar_nn y)]
        congr 1
        have hexp :
            ((2 * m : ℕ) : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) = ((2 * m - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hm_pos.ne']
        rw [hexp, Real.rpow_natCast]
      have h2 : (((2 : ℝ) ^ (2 * m) * 8) ^ m * (Q y) ^ m) ^ (1 / (m : ℝ)) =
          (2 : ℝ) ^ (2 * m) * 8 * Q y := by
        rw [← mul_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (mul_nonneg (by positivity) (hQ_nn y))]
        have hexp : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
        rw [hexp, Real.rpow_one]
      have h8 : (1 : ℝ) ≤ (1 / 8 : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) * 8 := by
        have hpow8 : (1 / 8 : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) * 8 =
            (8 : ℝ) ^ (1 / (m : ℝ)) := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 8),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
          nth_rw 2 [← Real.rpow_one (8 : ℝ)]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
          congr 1; field_simp [hm_pos.ne']; ring
        rw [hpow8]
        exact Real.one_le_rpow (by norm_num) (by positivity)
      rw [h1, h2] at hgm
      have hle_lhs : (2 : ℝ) ^ (2 * m) * ((Mstar y) ^ (2 * m - 2) * Q y) ≤
          (1 / 8 : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) * (Mstar y) ^ (2 * m - 2) *
            ((2 : ℝ) ^ (2 * m) * 8 * Q y) := by
        have hfact : (1 / 8 : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) * (Mstar y) ^ (2 * m - 2) *
              ((2 : ℝ) ^ (2 * m) * 8 * Q y) =
            ((1 / 8 : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) * 8) *
              ((2 : ℝ) ^ (2 * m) * ((Mstar y) ^ (2 * m - 2) * Q y)) := by ring
        rw [hfact]
        exact le_mul_of_one_le_left
          (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (hMstar_nn y) _) (hQ_nn y))) h8
      have hle_rhs :
          ((m : ℝ) - 1) / (m : ℝ) * ((1 / 8 : ℝ) * (Mstar y) ^ (2 * m)) +
            1 / (m : ℝ) * (((2 : ℝ) ^ (2 * m) * 8) ^ m * (Q y) ^ m) ≤
          (1 / 8 : ℝ) * (Mstar y) ^ (2 * m) +
            ((2 : ℝ) ^ (2 * m) * 8) ^ m * (Q y) ^ m := by
        have hw1_le : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm_pos]; linarith
        have hw2_le : 1 / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
        exact add_le_add (mul_le_of_le_one_left ha hw1_le) (mul_le_of_le_one_left hb hw2_le)
      exact hle_lhs.trans (hgm.trans hle_rhs)
    have hdoob : ∫ y, (Mstar y) ^ (2 * m) ∂Measure.pi μ ≤
        4 * ∫ y, (g y) ^ (2 * m) ∂Measure.pi μ := by
      have hd := integral_sup_abs_piCondExp_pow_le μ hg_meas hg_bdd (p := 2 * m) (by omega)
      have habs : ∀ y, |g y| ^ (2 * m) = (g y) ^ (2 * m) := fun y ↦
        (even_two_mul m).pow_abs (g y)
      simp_rw [habs] at hd
      have hconst := doob_const_le_four hm
      have hcast : ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) := by push_cast; ring
      rw [hcast] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right hconst
        (integral_nonneg fun y ↦ (even_two_mul m).pow_nonneg (g y)))
    have hstep_young :
        (2 : ℝ) ^ (2 * m) * ∫ y, (Mstar y) ^ (2 * m - 2) * Q y ∂Measure.pi μ ≤
          (1 / 2 : ℝ) * ∫ y, (g y) ^ (2 * m) ∂Measure.pi μ +
            ((2 : ℝ) ^ (2 * m) * 8) ^ m * ∫ y, (Q y) ^ m ∂Measure.pi μ := by
      calc (2 : ℝ) ^ (2 * m) * ∫ y, (Mstar y) ^ (2 * m - 2) * Q y ∂Measure.pi μ
          = ∫ y, (2 : ℝ) ^ (2 * m) * ((Mstar y) ^ (2 * m - 2) * Q y) ∂Measure.pi μ := by
            rw [integral_const_mul]
        _ ≤ ∫ y, ((1 / 8 : ℝ) * (Mstar y) ^ (2 * m) +
              ((2 : ℝ) ^ (2 * m) * 8) ^ m * (Q y) ^ m) ∂Measure.pi μ :=
            integral_mono (hint_MstarQ.const_mul _)
              ((hint_Mstar2m.const_mul _).add (hint_Qm.const_mul _)) hyoung_pt
        _ = (1 / 8 : ℝ) * ∫ y, (Mstar y) ^ (2 * m) ∂Measure.pi μ +
              ((2 : ℝ) ^ (2 * m) * 8) ^ m * ∫ y, (Q y) ^ m ∂Measure.pi μ := by
            rw [integral_add (hint_Mstar2m.const_mul _) (hint_Qm.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (1 / 8 : ℝ) * (4 * ∫ y, (g y) ^ (2 * m) ∂Measure.pi μ) +
              ((2 : ℝ) ^ (2 * m) * 8) ^ m * ∫ y, (Q y) ^ m ∂Measure.pi μ := by linarith
        _ = (1 / 2 : ℝ) * ∫ y, (g y) ^ (2 * m) ∂Measure.pi μ +
              ((2 : ℝ) ^ (2 * m) * 8) ^ m * ∫ y, (Q y) ^ m ∂Measure.pi μ := by ring
    have hQ_nn_int : 0 ≤ ∫ y, (Q y) ^ m ∂Measure.pi μ :=
      integral_nonneg fun y ↦ pow_nonneg (hQ_nn y) m
    have hD_nn_int : 0 ≤ ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun y ↦ (even_two_mul m).pow_nonneg (D j y)
    have hhalf : (1 / 2 : ℝ) * ∫ y, (g y) ^ (2 * m) ∂Measure.pi μ ≤
        ((2 : ℝ) ^ (2 * m) * 8) ^ m * ∫ y, (Q y) ^ m ∂Measure.pi μ +
          (2 : ℝ) ^ (2 * m) * ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ := by
      linarith
    have hfin : ∫ y, (g y) ^ (2 * m) ∂Measure.pi μ ≤
        (2 * ((2 : ℝ) ^ (2 * m) * 8) ^ m) * ∫ y, (Q y) ^ m ∂Measure.pi μ +
          (2 : ℝ) ^ (2 * m + 1) * ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ := by
      have hp1 : (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by rw [pow_succ]; ring
      rw [hp1]
      linarith
    have hC_ge1 : 2 * ((2 : ℝ) ^ (2 * m) * 8) ^ m ≤ burkholderEvenConst m := by
      rw [burkholderEvenConst_def]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1) by positivity]
    have hC_ge2 : (2 : ℝ) ^ (2 * m + 1) ≤ burkholderEvenConst m := by
      rw [burkholderEvenConst_def]
      linarith [show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ (2 * m) * 8) ^ m by positivity]
    calc ∫ y, (g y) ^ (2 * m) ∂Measure.pi μ
        ≤ (2 * ((2 : ℝ) ^ (2 * m) * 8) ^ m) * ∫ y, (Q y) ^ m ∂Measure.pi μ +
            (2 : ℝ) ^ (2 * m + 1) *
              ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ := hfin
      _ ≤ burkholderEvenConst m * ∫ y, (Q y) ^ m ∂Measure.pi μ +
            burkholderEvenConst m * ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ :=
          add_le_add (mul_le_mul_of_nonneg_right hC_ge1 hQ_nn_int)
            (mul_le_mul_of_nonneg_right hC_ge2 hD_nn_int)
      _ = burkholderEvenConst m *
            (∫ y, (Q y) ^ m ∂Measure.pi μ +
              ∑ j : Fin n, ∫ y, (D j y) ^ (2 * m) ∂Measure.pi μ) := by ring

end ProductMartingale

end ProbabilityTheory
