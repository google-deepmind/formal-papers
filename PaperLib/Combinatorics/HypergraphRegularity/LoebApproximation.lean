module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Loeb Internal Approximation and Finite-Partition Conditional Expectations

This module proves internal set and simple-function `L¹` approximation theorems for the
coordinate and lower-order sub-$\sigma$-algebras of `UltraSpace k N`, disjoint coordinate
independence of integrals, and `L¹` approximation of finitely many `lowerSigma`-measurable
functions by a finite lower-level internal partition family via explicit finite-partition
conditional expectations.

## Main declarations

* `HypergraphRegularity.Loeb.exists_internalAlgebra_symmDiff_lt`,
  `HypergraphRegularity.Loeb.exists_internalSimple_l1_lt`: symmetric-difference and `L¹`
  internal approximations in `coordSigma S`.
* `HypergraphRegularity.Loeb.integral_mul_of_disjoint_coordSigma`: factorization of integrals
  for bounded functions measurable with respect to disjoint coordinate sets.
* `HypergraphRegularity.Loeb.finCondExp`: explicit conditional expectation with respect to a
  finite measurable partition, with `L¹` contraction and refinement stability.
* `HypergraphRegularity.Loeb.exists_levelPartition_l1_approx`: simultaneous `L¹` approximation
  of finitely many `[0, 1]`-valued `lowerSigma`-measurable functions at level `j` by a finite
  level-`(j - 1)` internal partition family.
-/

open Set Finset Filter MeasureTheory
open scoped ENNReal Topology symmDiff

namespace HypergraphRegularity.Loeb

/-! ### Section 1: Internal Set and Simple-Function Approximation -/

public section

/-- Any `coordSigma S`-measurable set can be approximated in symmetric difference by an element
of `internalAlgebra S`. -/
theorem exists_internalAlgebra_symmDiff_lt {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {S : Finset (Fin k)} {E : Set (UltraSpace k N)}
    (hE : MeasurableSet[coordSigma S] E) {η : ℝ} (hη : 0 < η) :
    ∃ U ∈ internalAlgebra S, (loebMeasure hN (U ∆ E)).toReal < η := by
  let μS : @Measure (UltraSpace k N) (coordSigma S) :=
    (loebMeasure hN).trim (coordSigma_le_ambient S)
  have hfin : @IsFiniteMeasure (UltraSpace k N) (coordSigma S) μS := by
    constructor
    rw [trim_measurableSet_eq (coordSigma_le_ambient S) MeasurableSet.univ]
    exact measure_lt_top _ _
  have hcover : ∃ D : Set (Set (UltraSpace k N)),
      D.Countable ∧ D ⊆ internalAlgebra S ∧ μS (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (univ_mem_internalAlgebra S), by simp⟩
  have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
  obtain ⟨U, hU_mem, hU_lt⟩ :=
    @exists_measure_symmDiff_lt_of_generateFrom_isSetRing (UltraSpace k N) (coordSigma S) μS
      hfin (internalAlgebra S) (isSetRing_internalAlgebra S) hcover
      (coordSigma_eq_generateFrom S) E hE (ENNReal.ofReal η) hεpos
  have hsd_meas : MeasurableSet[coordSigma S] (U ∆ E) :=
    (measurableSet_coordSigma_of_mem_internalAlgebra hU_mem).symmDiff hE
  rw [trim_measurableSet_eq (coordSigma_le_ambient S) hsd_meas] at hU_lt
  refine ⟨U, hU_mem, ?_⟩
  rw [← ENNReal.toReal_ofReal hη.le]
  exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hU_lt

/-- Pointwise staircase approximation of a `[0, 1]`-valued number by `L` thresholds. -/
lemma abs_sub_staircase_le {L : ℕ} (hL : 0 < L) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |y - (1 / (L : ℝ)) * ∑ l : Fin L,
        if ((l.val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ y then (1 : ℝ) else 0| ≤ 1 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set m : ℕ := Nat.floor (y * (L : ℝ))
  have hm_le_L : m ≤ L := by
    apply Nat.floor_le_of_le
    calc y * (L : ℝ) ≤ 1 * (L : ℝ) := by nlinarith
      _ = (L : ℝ) := one_mul _
  have hm_le : (m : ℝ) ≤ y * (L : ℝ) := Nat.floor_le (mul_nonneg hy0 hLpos.le)
  have hlt_m1 : y * (L : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (y * (L : ℝ))
  have hsum : (∑ l : Fin L, if ((l.val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ y then (1 : ℝ) else 0) =
      (m : ℝ) := by
    have hiff : ∀ l : Fin L, (((l.val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ y) ↔ l.val < m := by
      intro l
      rw [div_le_iff₀ hLpos]
      constructor
      · intro hle
        have hnat : l.val + 1 ≤ m := Nat.le_floor hle
        omega
      · intro hlt
        have hnat : ((l.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt
        exact hnat.trans hm_le
    simp_rw [hiff]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun l : Fin L ↦ l.val < m).card = m := by
      let emb : Fin m → Fin L := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hm_le_L⟩
      have hemb_inj : Function.Injective emb := fun a b h ↦
        Fin.ext (by simpa [emb] using congrArg Fin.val h)
      have himg : Finset.univ.image emb = Finset.univ.filter (fun l : Fin L ↦ l.val < m) := by
        ext l
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩; exact i.isLt
        · intro hl; exact ⟨⟨l.val, hl⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
    exact_mod_cast hcard
  rw [hsum, abs_le]
  constructor
  · have h1 : (0 : ℝ) ≤ y - 1 / (L : ℝ) * (m : ℝ) := by
      rw [one_div, sub_nonneg, inv_mul_le_iff₀ hLpos]
      linarith
    linarith [div_nonneg zero_le_one hLpos.le]
  · rw [one_div, sub_le_iff_le_add]
    have h1 : y ≤ ((m : ℝ) + 1) / (L : ℝ) := by
      rw [le_div_iff₀ hLpos]
      push_cast at hlt_m1
      linarith
    have h2 : ((m : ℝ) + 1) / (L : ℝ) = (L : ℝ)⁻¹ + (L : ℝ)⁻¹ * (m : ℝ) := by
      field_simp [hLpos.ne']
      ring
    linarith

/-- Any `[0, 1]`-valued `coordSigma S`-measurable function can be approximated in `L¹` by an
average of indicators of sets in `internalAlgebra S` (which is everywhere in `[0, 1]`). -/
theorem exists_internalSimple_unit_l1_lt {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {S : Finset (Fin k)} {f : UltraSpace k N → ℝ}
    (hf_meas : Measurable[coordSigma S] f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℕ) (_ : 0 < L) (U : Fin L → Set (UltraSpace k N)),
      (∀ l, U l ∈ internalAlgebra S) ∧
      ∫ x, |f x - (1 / (L : ℝ)) * ∑ l : Fin L, (U l).indicator (fun _ ↦ (1 : ℝ)) x|
        ∂(loebMeasure hN) < η := by
  obtain ⟨L, hL⟩ := exists_nat_gt (4 / η)
  have hLpos : 0 < L := by
    by_contra h0
    have hLz : L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hLz, Nat.cast_zero] at hL
    have hpos4 : (0 : ℝ) < 4 / η := by positivity
    linarith
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hinvL : 1 / (L : ℝ) < η / 4 := by
    rw [div_lt_iff₀ hLreal]
    have h1 : 4 < (L : ℝ) * η := (div_lt_iff₀ hη).mp hL
    linarith
  let A : Fin L → Set (UltraSpace k N) := fun l ↦ {x | ((l.val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ f x}
  have hA_meas : ∀ l, MeasurableSet[coordSigma S] (A l) := fun l ↦
    hf_meas measurableSet_Ici
  have hexU : ∀ l : Fin L, ∃ U ∈ internalAlgebra S,
      (loebMeasure hN (U ∆ A l)).toReal < η / 4 := fun l ↦
    exists_internalAlgebra_symmDiff_lt hN (hA_meas l) (by positivity)
  choose U hU_mem hU_lt using hexU
  refine ⟨L, hLpos, U, hU_mem, ?_⟩
  let g : UltraSpace k N → ℝ :=
    fun x ↦ (1 / (L : ℝ)) * ∑ l : Fin L, (A l).indicator (fun _ ↦ (1 : ℝ)) x
  let gTilde : UltraSpace k N → ℝ :=
    fun x ↦ (1 / (L : ℝ)) * ∑ l : Fin L, (U l).indicator (fun _ ↦ (1 : ℝ)) x
  have hf_m : Measurable f := hf_meas.mono (coordSigma_le_ambient S) le_rfl
  have hA_m : ∀ l, MeasurableSet (A l) := fun l ↦ coordSigma_le_ambient S _ (hA_meas l)
  have hU_m : ∀ l, MeasurableSet (U l) := fun l ↦ measurableSet_of_mem_internalAlgebra (hU_mem l)
  have hgT_m : Measurable gTilde :=
    measurable_const.mul (Finset.measurable_sum _ fun l _ ↦ measurable_const.indicator (hU_m l))
  have hbound : ∀ x, |f x - gTilde x| ≤
      1 / (L : ℝ) + (1 / (L : ℝ)) * ∑ l : Fin L, (U l ∆ A l).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    have h1 : |f x - g x| ≤ 1 / (L : ℝ) := by
      have hg_eq : g x = (1 / (L : ℝ)) *
          ∑ l : Fin L, if ((l.val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ f x then (1 : ℝ) else 0 := by
        simp [g, Set.indicator, A]
      rw [hg_eq]
      exact abs_sub_staircase_le hLpos (hf_mem x).1 (hf_mem x).2
    have h2 : |g x - gTilde x| ≤
        (1 / (L : ℝ)) * ∑ l : Fin L, (U l ∆ A l).indicator (fun _ ↦ (1 : ℝ)) x := by
      have hdiff : g x - gTilde x = (1 / (L : ℝ)) *
          ∑ l : Fin L, ((A l).indicator (fun _ ↦ (1 : ℝ)) x -
            (U l).indicator (fun _ ↦ (1 : ℝ)) x) := by
        simp only [g, gTilde, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ))]
      gcongr
      calc |∑ l : Fin L, ((A l).indicator (fun _ ↦ (1 : ℝ)) x -
              (U l).indicator (fun _ ↦ (1 : ℝ)) x)|
          ≤ ∑ l : Fin L, |(A l).indicator (fun _ ↦ (1 : ℝ)) x -
              (U l).indicator (fun _ ↦ (1 : ℝ)) x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin L, (U l ∆ A l).indicator (fun _ ↦ (1 : ℝ)) x := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hxU : x ∈ U l <;> by_cases hxA : x ∈ A l <;>
            simp [hxU, hxA, Set.mem_symmDiff]
    calc |f x - gTilde x| ≤ |f x - g x| + |g x - gTilde x| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h1 h2
  have hint_lhs : Integrable (fun x ↦ |f x - gTilde x|) (loebMeasure hN) := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp (hf_m.sub hgT_m)).aestronglyMeasurable 2
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have hgT0 : 0 ≤ gTilde x :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ Set.indicator_nonneg (by simp) _)
    have hgT1 : gTilde x ≤ 1 := by
      calc gTilde x ≤ (1 / (L : ℝ)) * ∑ _l : Fin L, (1 : ℝ) := by
            unfold gTilde
            gcongr with l _
            by_cases hx : x ∈ U l <;> simp [hx]
        _ = 1 := by simp [hLreal.ne']
    rw [abs_le]
    have hfx := hf_mem x
    constructor <;> linarith [hfx.1, hfx.2]
  have hint_ind : ∀ l : Fin L,
      Integrable ((U l ∆ A l).indicator (fun _ ↦ (1 : ℝ))) (loebMeasure hN) := fun l ↦
    (integrable_const (1 : ℝ)).indicator ((hU_m l).symmDiff (hA_m l))
  have hint_rhs : Integrable (fun x ↦
      1 / (L : ℝ) + (1 / (L : ℝ)) * ∑ l : Fin L, (U l ∆ A l).indicator (fun _ ↦ (1 : ℝ)) x)
      (loebMeasure hN) :=
    (integrable_const _).add ((integrable_finsetSum _ fun l _ ↦ hint_ind l).const_mul _)
  have hsum_lt : (∑ l : Fin L, (loebMeasure hN (U l ∆ A l)).toReal) <
      ∑ _l : Fin L, (η / 4) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩ (fun l _ ↦ hU_lt l)
  calc ∫ x, |f x - gTilde x| ∂(loebMeasure hN)
      ≤ ∫ x, (1 / (L : ℝ) +
          (1 / (L : ℝ)) * ∑ l : Fin L, (U l ∆ A l).indicator (fun _ ↦ (1 : ℝ)) x)
          ∂(loebMeasure hN) := integral_mono hint_lhs hint_rhs hbound
    _ = 1 / (L : ℝ) + (1 / (L : ℝ)) *
          ∑ l : Fin L, (loebMeasure hN (U l ∆ A l)).toReal := by
        rw [integral_add (integrable_const _)
            ((integrable_finsetSum _ fun l _ ↦ hint_ind l).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum _ fun l _ ↦ hint_ind l]
        congr 2
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_indicator_const (1 : ℝ) ((hU_m l).symmDiff (hA_m l)), smul_eq_mul, mul_one,
          Measure.real_def]
    _ < η / 4 + (1 / (L : ℝ)) * ∑ _l : Fin L, (η / 4) := by gcongr
    _ = η / 4 + η / 4 := by simp [hLreal.ne']
    _ < η := by linarith

/-- Any bounded `coordSigma S`-measurable function taking values in `[-B, B]` can be approximated
in `L¹` by an `internalAlgebra S`-simple function bounded in `[-B, B]`. -/
theorem exists_internalSimple_l1_lt {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {S : Finset (Fin k)} {f : UltraSpace k N → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : Measurable[coordSigma S] f) (hf_bdd : ∀ x, |f x| ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℕ) (c : Fin L → ℝ) (U : Fin L → Set (UltraSpace k N)),
      (∀ l, U l ∈ internalAlgebra S) ∧
      (∀ x, |∑ l : Fin L, c l * (U l).indicator (fun _ ↦ (1 : ℝ)) x| ≤ B) ∧
      ∫ x, |f x - ∑ l : Fin L, c l * (U l).indicator (fun _ ↦ (1 : ℝ)) x|
        ∂(loebMeasure hN) < η := by
  let f₀ : UltraSpace k N → ℝ := fun x ↦ (f x + B) / (2 * B)
  have hf₀_meas : Measurable[coordSigma S] f₀ :=
    (hf_meas.add measurable_const).div_const _
  have hf₀_mem : ∀ x, f₀ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have hx := abs_le.mp (hf_bdd x)
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]; linarith
  obtain ⟨M, hMpos, V, hV_mem, hV_lt⟩ :=
    exists_internalSimple_unit_l1_lt hN hf₀_meas hf₀_mem (η := η / (2 * B)) (by positivity)
  let c : Fin (M + 1) → ℝ := Fin.cases (-B) (fun _ ↦ (2 * B) / (M : ℝ))
  let U : Fin (M + 1) → Set (UltraSpace k N) := Fin.cases Set.univ V
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hU_mem : ∀ l, U l ∈ internalAlgebra S :=
    Fin.cases (univ_mem_internalAlgebra S) hV_mem
  have hsum_eq : ∀ x, ∑ l : Fin (M + 1), c l * (U l).indicator (fun _ ↦ (1 : ℝ)) x =
      2 * B * ((1 / (M : ℝ)) * ∑ l : Fin M, (V l).indicator (fun _ ↦ (1 : ℝ)) x) - B := by
    intro x
    rw [Fin.sum_univ_succ]
    simp only [c, U, Fin.cases_zero, Fin.cases_succ, Set.indicator_univ, mul_one, ← Finset.mul_sum]
    ring
  refine ⟨M + 1, c, U, hU_mem, ?_, ?_⟩
  · intro x
    rw [hsum_eq x]
    set s := (1 / (M : ℝ)) * ∑ l : Fin M, (V l).indicator (fun _ ↦ (1 : ℝ)) x
    have hs0 : 0 ≤ s := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun l _ ↦ Set.indicator_nonneg (by simp) _)
    have hs1 : s ≤ 1 := by
      have hsum_le : (∑ l : Fin M, (V l).indicator (fun _ ↦ (1 : ℝ)) x) ≤ ∑ _l : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum fun l _ ↦ by by_cases hx : x ∈ V l <;> simp [hx]
      calc s = (1 / (M : ℝ)) * ∑ l : Fin M, (V l).indicator (fun _ ↦ (1 : ℝ)) x := rfl
        _ ≤ (1 / (M : ℝ)) * ∑ _l : Fin M, (1 : ℝ) := by gcongr
        _ = 1 := by simp [hMreal.ne']
    rw [abs_le]
    constructor <;> nlinarith
  · have hdiff : ∀ x, |f x - ∑ l : Fin (M + 1), c l * (U l).indicator (fun _ ↦ (1 : ℝ)) x| =
        (2 * B) * |f₀ x - (1 / (M : ℝ)) * ∑ l : Fin M, (V l).indicator (fun _ ↦ (1 : ℝ)) x| := by
      intro x
      rw [hsum_eq x]
      conv_rhs => rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * B), ← abs_mul]
      congr 1
      simp only [f₀]
      have h2B : (2 * B : ℝ) ≠ 0 := by positivity
      field_simp [h2B]
      ring
    simp_rw [hdiff]
    rw [integral_const_mul]
    calc (2 * B) * ∫ x, |f₀ x - (1 / (M : ℝ)) * ∑ l : Fin M, (V l).indicator (fun _ ↦ (1 : ℝ)) x|
          ∂(loebMeasure hN)
        < (2 * B) * (η / (2 * B)) := by gcongr
      _ = η := by field_simp [hB.ne']

/-- Disjoint coordinate independence: for disjoint `S, T`, the integral of a product of bounded
`coordSigma S`- and `coordSigma T`-measurable functions factorizes. -/
theorem integral_mul_of_disjoint_coordSigma {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {S T : Finset (Fin k)} (hST : Disjoint S T) {f g : UltraSpace k N → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : Measurable[coordSigma S] f) (hg_meas : Measurable[coordSigma T] g)
    (hf_bdd : ∀ x, |f x| ≤ B) (hg_bdd : ∀ x, |g x| ≤ B) :
    ∫ x, f x * g x ∂(loebMeasure hN) =
      (∫ x, f x ∂(loebMeasure hN)) * (∫ x, g x ∂(loebMeasure hN)) := by
  let μ : Measure (UltraSpace k N) := loebMeasure hN
  have hf_m : Measurable f := hf_meas.mono (coordSigma_le_ambient S) le_rfl
  have hg_m : Measurable g := hg_meas.mono (coordSigma_le_ambient T) le_rfl
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_m.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hf_bdd x)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_m.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hg_bdd x)
  have hfg_int : Integrable (fun x ↦ f x * g x) μ :=
    Integrable.of_bound (hf_m.mul hg_m).aestronglyMeasurable (B * B)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bdd x) (hg_bdd x) (abs_nonneg _) hB.le)
  have hle : ∀ ε > 0, |∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤ ε := by
    intro ε hε
    set δ : ℝ := ε / (4 * B)
    have hδ : 0 < δ := by positivity
    obtain ⟨L₁, c₁, U₁, hU₁_mem, hU₁_bdd, hU₁_lt⟩ :=
      exists_internalSimple_l1_lt hN hB hf_meas hf_bdd hδ
    obtain ⟨L₂, c₂, U₂, hU₂_mem, hU₂_bdd, hU₂_lt⟩ :=
      exists_internalSimple_l1_lt hN hB hg_meas hg_bdd hδ
    let fA : UltraSpace k N → ℝ :=
      fun x ↦ ∑ l : Fin L₁, c₁ l * (U₁ l).indicator (fun _ ↦ (1 : ℝ)) x
    let gA : UltraSpace k N → ℝ :=
      fun x ↦ ∑ l : Fin L₂, c₂ l * (U₂ l).indicator (fun _ ↦ (1 : ℝ)) x
    have hU₁_m : ∀ l, MeasurableSet (U₁ l) := fun l ↦
      measurableSet_of_mem_internalAlgebra (hU₁_mem l)
    have hU₂_m : ∀ l, MeasurableSet (U₂ l) := fun l ↦
      measurableSet_of_mem_internalAlgebra (hU₂_mem l)
    have hfA_m : Measurable fA := Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (measurable_const.indicator (hU₁_m l))
    have hgA_m : Measurable gA := Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (measurable_const.indicator (hU₂_m l))
    have hfA_int : Integrable fA μ :=
      Integrable.of_bound hfA_m.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hU₁_bdd x)
    have hgA_int : Integrable gA μ :=
      Integrable.of_bound hgA_m.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hU₂_bdd x)
    have hfgA_int : Integrable (fun x ↦ fA x * gA x) μ :=
      Integrable.of_bound (hfA_m.mul hgA_m).aestronglyMeasurable (B * B)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hU₁_bdd x) (hU₂_bdd x) (abs_nonneg _) hB.le)
    have hsimple_eq : ∫ x, fA x * gA x ∂μ = (∫ x, fA x ∂μ) * (∫ x, gA x ∂μ) := by
      have hprod_pt : ∀ x, fA x * gA x =
          ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂,
            (c₁ l₁ * c₂ l₂) * (U₁ l₁ ∩ U₂ l₂).indicator (fun _ ↦ (1 : ℝ)) x := by
        intro x
        dsimp only [fA, gA]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
        by_cases h1 : x ∈ U₁ l₁ <;> by_cases h2 : x ∈ U₂ l₂ <;> simp [h1, h2]
      simp_rw [hprod_pt]
      have hint_term : ∀ l₁ l₂, Integrable (fun x ↦
          (c₁ l₁ * c₂ l₂) * (U₁ l₁ ∩ U₂ l₂).indicator (fun _ ↦ (1 : ℝ)) x) μ := fun l₁ l₂ ↦
        ((integrable_const (1 : ℝ)).indicator ((hU₁_m l₁).inter (hU₂_m l₂))).const_mul _
      rw [integral_finsetSum Finset.univ fun l₁ _ ↦
        integrable_finsetSum Finset.univ fun l₂ _ ↦ hint_term l₁ l₂]
      have hlhs : (∑ l₁ : Fin L₁, ∫ x, ∑ l₂ : Fin L₂,
          (c₁ l₁ * c₂ l₂) * (U₁ l₁ ∩ U₂ l₂).indicator (fun _ ↦ (1 : ℝ)) x ∂μ) =
          ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂,
            c₁ l₁ * c₂ l₂ * ((μ (U₁ l₁)).toReal * (μ (U₂ l₂)).toReal) := by
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun l₂ _ ↦ hint_term l₁ l₂]
        refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
        rw [integral_const_mul,
          integral_indicator_const (1 : ℝ) ((hU₁_m l₁).inter (hU₂_m l₂)), smul_eq_mul, mul_one,
          Measure.real_def, loebMeasure_inter_of_disjoint_internalAlgebra hN hST
            (hU₁_mem l₁) (hU₂_mem l₂)]
      rw [hlhs]
      have hint_f : ∫ x, fA x ∂μ = ∑ l₁ : Fin L₁, c₁ l₁ * (μ (U₁ l₁)).toReal := by
        simp only [fA]
        rw [integral_finsetSum Finset.univ fun l₁ _ ↦
          ((integrable_const (1 : ℝ)).indicator (hU₁_m l₁)).const_mul _]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hU₁_m l₁), smul_eq_mul, mul_one,
          Measure.real_def]
      have hint_g : ∫ x, gA x ∂μ = ∑ l₂ : Fin L₂, c₂ l₂ * (μ (U₂ l₂)).toReal := by
        simp only [gA]
        rw [integral_finsetSum Finset.univ fun l₂ _ ↦
          ((integrable_const (1 : ℝ)).indicator (hU₂_m l₂)).const_mul _]
        refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
        rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hU₂_m l₂), smul_eq_mul, mul_one,
          Measure.real_def]
      rw [hint_f, hint_g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₂ _ ↦ by ring
    have h1 : |∫ x, f x * g x ∂μ - ∫ x, fA x * gA x ∂μ| ≤ 2 * B * δ := by
      have hint_fdiff : Integrable (fun x ↦ B * |f x - fA x|) μ :=
        (hf_int.sub hfA_int).abs.const_mul B
      have hint_gdiff : Integrable (fun x ↦ B * |g x - gA x|) μ :=
        (hg_int.sub hgA_int).abs.const_mul B
      rw [← integral_sub hfg_int hfgA_int]
      calc |∫ x, (f x * g x - fA x * gA x) ∂μ|
          ≤ ∫ x, |f x * g x - fA x * gA x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, (B * |f x - fA x| + B * |g x - gA x|) ∂μ := by
          refine integral_mono (hfg_int.sub hfgA_int).abs (hint_fdiff.add hint_gdiff) fun x ↦ ?_
          have hsplit : f x * g x - fA x * gA x = (f x - fA x) * g x + fA x * (g x - gA x) := by
            ring
          rw [hsplit]
          calc |(f x - fA x) * g x + fA x * (g x - gA x)|
              ≤ |(f x - fA x) * g x| + |fA x * (g x - gA x)| := abs_add_le _ _
            _ = |f x - fA x| * |g x| + |fA x| * |g x - gA x| := by rw [abs_mul, abs_mul]
            _ ≤ |f x - fA x| * B + B * |g x - gA x| :=
              add_le_add (mul_le_mul_of_nonneg_left (hg_bdd x) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (hU₁_bdd x) (abs_nonneg _))
            _ = B * |f x - fA x| + B * |g x - gA x| := by ring
        _ = B * (∫ x, |f x - fA x| ∂μ) + B * (∫ x, |g x - gA x| ∂μ) := by
          rw [integral_add hint_fdiff hint_gdiff, integral_const_mul, integral_const_mul]
        _ ≤ B * δ + B * δ := add_le_add (mul_le_mul_of_nonneg_left hU₁_lt.le hB.le)
            (mul_le_mul_of_nonneg_left hU₂_lt.le hB.le)
        _ = 2 * B * δ := by ring
    have hf_diff : |∫ x, f x ∂μ - ∫ x, fA x ∂μ| ≤ δ := by
      rw [← integral_sub hf_int hfA_int]
      exact abs_integral_le_integral_abs.trans hU₁_lt.le
    have hg_diff : |∫ x, g x ∂μ - ∫ x, gA x ∂μ| ≤ δ := by
      rw [← integral_sub hg_int hgA_int]
      exact abs_integral_le_integral_abs.trans hU₂_lt.le
    have hfg_bound_g : |∫ x, g x ∂μ| ≤ B := by
      calc |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _x, B ∂μ := integral_mono hg_int.abs (integrable_const B) hg_bdd
        _ = B := by rw [integral_const, probReal_univ, one_smul]
    have hfg_bound_fA : |∫ x, fA x ∂μ| ≤ B := by
      calc |∫ x, fA x ∂μ| ≤ ∫ x, |fA x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _x, B ∂μ := integral_mono hfA_int.abs (integrable_const B) hU₁_bdd
        _ = B := by rw [integral_const, probReal_univ, one_smul]
    have h2 : |(∫ x, fA x ∂μ) * (∫ x, gA x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤ 2 * B * δ := by
      have hsplit : (∫ x, fA x ∂μ) * (∫ x, gA x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) =
          (∫ x, fA x ∂μ) * (∫ x, gA x ∂μ - ∫ x, g x ∂μ) +
            (∫ x, fA x ∂μ - ∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by ring
      rw [hsplit]
      calc |(∫ x, fA x ∂μ) * (∫ x, gA x ∂μ - ∫ x, g x ∂μ) +
              (∫ x, fA x ∂μ - ∫ x, f x ∂μ) * (∫ x, g x ∂μ)|
          ≤ |(∫ x, fA x ∂μ) * (∫ x, gA x ∂μ - ∫ x, g x ∂μ)| +
              |(∫ x, fA x ∂μ - ∫ x, f x ∂μ) * (∫ x, g x ∂μ)| := abs_add_le _ _
        _ = |∫ x, fA x ∂μ| * |∫ x, g x ∂μ - ∫ x, gA x ∂μ| +
              |∫ x, f x ∂μ - ∫ x, fA x ∂μ| * |∫ x, g x ∂μ| := by
            rw [abs_mul, abs_mul, abs_sub_comm (∫ x, gA x ∂μ), abs_sub_comm (∫ x, fA x ∂μ)]
        _ ≤ B * δ + δ * B := add_le_add
            (mul_le_mul hfg_bound_fA hg_diff (abs_nonneg _) hB.le)
            (mul_le_mul hf_diff hfg_bound_g (abs_nonneg _) hδ.le)
        _ = 2 * B * δ := by ring
    calc |∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)|
        ≤ |∫ x, f x * g x ∂μ - ∫ x, fA x * gA x ∂μ| +
            |∫ x, fA x * gA x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| := abs_sub_le _ _ _
      _ = |∫ x, f x * g x ∂μ - ∫ x, fA x * gA x ∂μ| +
            |(∫ x, fA x ∂μ) * (∫ x, gA x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| := by
          rw [hsimple_eq]
      _ ≤ 2 * B * δ + 2 * B * δ := add_le_add h1 h2
      _ = ε := by simp only [δ]; field_simp [hB.ne']; ring
  have hzero : |∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| = 0 := by
    by_contra hne
    have hpos : 0 < |∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have h := hle (|∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| / 2) (by positivity)
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

end

/-! ### Section 2: Finite-Partition Conditional Expectation and Level Approximation -/

public section

/-- Explicit conditional expectation of `f` with respect to a finite measurable partition `β`. -/
noncomputable def finCondExp {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (β : α → ι) (f : α → ℝ) (x : α) : ℝ :=
  if μ (β ⁻¹' {β x}) = 0 then 0
  else (∫ y in β ⁻¹' {β x}, f y ∂μ) / (μ (β ⁻¹' {β x})).toReal

/-- Value of `finCondExp μ β f` on a given partition fiber `c`. -/
noncomputable def finCondExpVal {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (β : α → ι) (f : α → ℝ) (c : ι) : ℝ :=
  if μ (β ⁻¹' {c}) = 0 then 0
  else (∫ y in β ⁻¹' {c}, f y ∂μ) / (μ (β ⁻¹' {c})).toReal

@[simp]
theorem finCondExp_eq_val {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (β : α → ι) (f : α → ℝ) (x : α) :
    finCondExp μ β f x = finCondExpVal μ β f (β x) := by
  rfl

theorem finCondExp_def {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (β : α → ι) (f : α → ℝ) (x : α) :
    finCondExp μ β f x =
      if μ (β ⁻¹' {β x}) = 0 then 0
      else (∫ y in β ⁻¹' {β x}, f y ∂μ) / (μ (β ⁻¹' {β x})).toReal := by
  rfl

theorem finCondExpVal_def {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (β : α → ι) (f : α → ℝ) (c : ι) :
    finCondExpVal μ β f c =
      if μ (β ⁻¹' {c}) = 0 then 0
      else (∫ y in β ⁻¹' {c}, f y ∂μ) / (μ (β ⁻¹' {c})).toReal := by
  rfl

theorem finCondExp_comp_equiv {α ι₁ ι₂ : Type*} [MeasurableSpace α]
    {μ : Measure α} (e : ι₁ ≃ ι₂) (β : α → ι₁) (f : α → ℝ) (x : α) :
    finCondExp μ (e ∘ β) f x = finCondExp μ β f x := by
  have hpre : (e ∘ β) ⁻¹' {e (β x)} = β ⁻¹' {β x} := by
    ext y
    simp [e.injective.eq_iff]
  unfold finCondExp
  simp only [Function.comp_apply, hpre]

theorem measurable_of_comp_finPartition {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {β : α → ι} (hβ : ∀ c, MeasurableSet (β ⁻¹' {c})) (φ : ι → ℝ) :
    Measurable (fun x ↦ φ (β x)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have heq : (fun x ↦ φ (β x)) =
      fun x ↦ ∑ c : ι, (β ⁻¹' {c}).indicator (fun _ ↦ φ c) x := by
    funext x
    rw [Finset.sum_eq_single (β x)]
    · simp
    · intro c _ hc; simp [Set.indicator, hc.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact Finset.measurable_sum _ fun c _ ↦ measurable_const.indicator (hβ c)

theorem measurable_finCondExp {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {μ : Measure α} {β : α → ι} (hβ : ∀ c, MeasurableSet (β ⁻¹' {c})) (f : α → ℝ) :
    Measurable (finCondExp μ β f) :=
  measurable_of_comp_finPartition hβ (finCondExpVal μ β f)

theorem integral_eq_sum_fibers {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {β : α → ι} (hβ : ∀ c, MeasurableSet (β ⁻¹' {c}))
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∑ c : ι, ∫ x in β ⁻¹' {c}, f x ∂μ := by
  classical
  have hunion : (⋃ c ∈ (Finset.univ : Finset ι), β ⁻¹' {c}) = Set.univ := by
    ext x; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι) (fun c ↦ β ⁻¹' {c}) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    exact hne (hx1.symm.trans hx2)
  rw [← setIntegral_univ, ← hunion,
    integral_biUnion_finset Finset.univ (fun c _ ↦ hβ c) hdisj (fun c _ ↦ hf.integrableOn)]

theorem integrable_of_comp_finPartition {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {μ : Measure α} [IsFiniteMeasure μ] {β : α → ι}
    (hβ : ∀ c, MeasurableSet (β ⁻¹' {c})) (φ : ι → ℝ) :
    Integrable (fun x ↦ φ (β x)) μ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hB : ∃ B : ℝ, ∀ c : ι, |φ c| ≤ B := by
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · refine ⟨((Finset.univ : Finset ι).image (fun c : ι ↦ |φ c|)).max' (hne.image _), fun c ↦ ?_⟩
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun c : ι ↦ |φ c|) (Finset.mem_univ c))
    · exact ⟨0, fun c ↦ absurd ⟨c, Finset.mem_univ c⟩ hne⟩
  obtain ⟨B, hB⟩ := hB
  exact Integrable.of_bound (measurable_of_comp_finPartition hβ φ).aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hB (β x))

theorem finCondExp_sub {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {β : α → ι}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (x : α) :
    finCondExp μ β (fun y ↦ f y - g y) x = finCondExp μ β f x - finCondExp μ β g x := by
  unfold finCondExp
  split_ifs with h0
  · simp
  · rw [integral_sub hf.integrableOn hg.integrableOn, sub_div]

theorem integral_abs_finCondExp_le {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {μ : Measure α} [IsFiniteMeasure μ] {β : α → ι}
    (hβ : ∀ c, MeasurableSet (β ⁻¹' {c})) {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x, |finCondExp μ β f x| ∂μ ≤ ∫ x, |f x| ∂μ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hint_ce : Integrable (fun x ↦ |finCondExp μ β f x|) μ :=
    (integrable_of_comp_finPartition hβ (finCondExpVal μ β f)).abs
  rw [integral_eq_sum_fibers hβ hint_ce, integral_eq_sum_fibers hβ hf.abs]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hconst : ∫ x in β ⁻¹' {c}, |finCondExp μ β f x| ∂μ =
      (μ (β ⁻¹' {c})).toReal * |finCondExpVal μ β f c| := by
    have hcongr : ∫ x in β ⁻¹' {c}, |finCondExp μ β f x| ∂μ =
        ∫ _x in β ⁻¹' {c}, |finCondExpVal μ β f c| ∂μ :=
      setIntegral_congr_fun (hβ c) fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
        simp [finCondExp_eq_val, hx]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def]
  rw [hconst]
  unfold finCondExpVal
  split_ifs with h0
  · simp only [abs_zero, mul_zero]
    exact setIntegral_nonneg (hβ c) fun _ _ ↦ abs_nonneg _
  · have hpos : 0 < (μ (β ⁻¹' {c})).toReal :=
      ENNReal.toReal_pos h0 (measure_ne_top μ _)
    rw [abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
    exact abs_integral_le_integral_abs

theorem integral_abs_sub_finCondExp_le_two_mul {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {μ : Measure α} [IsFiniteMeasure μ] {β : α → ι}
    (hβ : ∀ c, MeasurableSet (β ⁻¹' {c})) {f : α → ℝ} (hf : Integrable f μ) (φ : ι → ℝ) :
    ∫ x, |f x - finCondExp μ β f x| ∂μ ≤ 2 * ∫ x, |f x - φ (β x)| ∂μ := by
  have hφ_int : Integrable (fun x ↦ φ (β x)) μ := integrable_of_comp_finPartition hβ φ
  have hce_int : Integrable (finCondExp μ β f) μ :=
    integrable_of_comp_finPartition hβ (finCondExpVal μ β f)
  have hce_φ_ae : finCondExp μ β (fun y ↦ φ (β y)) =ᵐ[μ] (fun x ↦ φ (β x)) := by
    let Z : Set ι := {c : ι | μ (β ⁻¹' {c}) = 0}
    have hnull : μ (⋃ c ∈ Z, β ⁻¹' {c}) = 0 := by
      rw [measure_biUnion_null_iff Z.to_countable]
      intro c hc
      exact hc
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hne : μ (β ⁻¹' {β x}) ≠ 0 := by
      intro h0
      apply hx
      exact Set.mem_biUnion (show β x ∈ Z from h0) rfl
    unfold finCondExp
    simp only [hne, ↓reduceIte]
    have hcongr : ∫ y in β ⁻¹' {β x}, φ (β y) ∂μ = ∫ _y in β ⁻¹' {β x}, φ (β x) ∂μ :=
      setIntegral_congr_fun (hβ (β x)) fun y hy ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
        rw [hy]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def,
      mul_div_cancel_left₀ _ (ENNReal.toReal_pos hne (measure_ne_top μ _)).ne']
  have hce_diff_ae : (fun x ↦ |φ (β x) - finCondExp μ β f x|) =ᵐ[μ]
      (fun x ↦ |finCondExp μ β (fun y ↦ φ (β y) - f y) x|) := by
    filter_upwards [hce_φ_ae] with x hx
    rw [finCondExp_sub hφ_int hf, hx]
  have hstep : ∫ x, |finCondExp μ β (fun y ↦ φ (β y) - f y) x| ∂μ ≤
      ∫ x, |φ (β x) - f x| ∂μ :=
    integral_abs_finCondExp_le hβ (hφ_int.sub hf)
  calc ∫ x, |f x - finCondExp μ β f x| ∂μ
      ≤ ∫ x, (|f x - φ (β x)| + |φ (β x) - finCondExp μ β f x|) ∂μ := by
        refine integral_mono (hf.sub hce_int).abs
          ((hf.sub hφ_int).abs.add (hφ_int.sub hce_int).abs) fun x ↦ abs_sub_le _ _ _
    _ = (∫ x, |f x - φ (β x)| ∂μ) + (∫ x, |φ (β x) - finCondExp μ β f x| ∂μ) :=
        integral_add (hf.sub hφ_int).abs (hφ_int.sub hce_int).abs
    _ = (∫ x, |f x - φ (β x)| ∂μ) +
          (∫ x, |finCondExp μ β (fun y ↦ φ (β y) - f y) x| ∂μ) := by
        rw [integral_congr_ae hce_diff_ae]
    _ ≤ (∫ x, |f x - φ (β x)| ∂μ) + (∫ x, |φ (β x) - f x| ∂μ) := by linarith
    _ = 2 * ∫ x, |f x - φ (β x)| ∂μ := by
        have hsym : (fun x ↦ |φ (β x) - f x|) = (fun x ↦ |f x - φ (β x)|) :=
          funext fun x ↦ abs_sub_comm _ _
        rw [hsym, two_mul]

/-- Refinement stability of `finCondExp`: if `β'` refines `β`, the `L¹` approximation error of
`finCondExp μ β' f` is at most twice that of `finCondExp μ β f`. -/
theorem integral_abs_sub_finCondExp_refine {α ι ι' : Type*} [MeasurableSpace α]
    [Finite ι'] {μ : Measure α} [IsFiniteMeasure μ]
    {β : α → ι} {β' : α → ι'} (hβ' : ∀ c, MeasurableSet (β' ⁻¹' {c}))
    (proj : ι' → ι) (hproj : ∀ x, β x = proj (β' x))
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x, |f x - finCondExp μ β' f x| ∂μ ≤ 2 * ∫ x, |f x - finCondExp μ β f x| ∂μ := by
  have hcomp : ∀ x, finCondExp μ β f x = finCondExpVal μ β f (proj (β' x)) := fun x ↦ by
    rw [finCondExp_eq_val, hproj x]
  simpa only [hcomp] using
    integral_abs_sub_finCondExp_le_two_mul hβ' hf (fun c' ↦ finCondExpVal μ β f (proj c'))

/-- The Boolean algebra of sets determined by finitely many internal partitions on subsets of `e`
of cardinality `e.card - 1`. -/
def lowerLevelAlg {k : ℕ} {N : ℕ → ℕ} (e : Finset (Fin k)) :
    Set (Set (UltraSpace k N)) :=
  {U | ∃ (M : ℕ) (_ : 0 < M)
      (π : {t : Finset (Fin k) // t ∈ e.powersetCard (e.card - 1)} →
        UltraSpace k N → Fin M)
      (P : ({t : Finset (Fin k) // t ∈ e.powersetCard (e.card - 1)} → Fin M) → Prop),
      (∀ t c, π t ⁻¹' {c} ∈ internalAlgebra t.val) ∧
      U = {x | P (fun t ↦ π t x)}}

theorem isSetRing_lowerLevelAlg {k : ℕ} {N : ℕ → ℕ} (e : Finset (Fin k)) :
    IsSetRing (lowerLevelAlg (N := N) e) where
  empty_mem :=
    ⟨1, Nat.one_pos, fun _ _ ↦ 0, fun _ ↦ False,
      fun t c ↦ by
        have hc : c = 0 := Subsingleton.elim c 0
        subst hc
        convert univ_mem_internalAlgebra t.val
        ext x; simp,
      by ext x; simp⟩
  union_mem := by
    rintro _ _ ⟨M₁, hM₁, π₁, P₁, hπ₁, rfl⟩ ⟨M₂, hM₂, π₂, P₂, hπ₂, rfl⟩
    refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
      fun t x ↦ finProdFinEquiv (π₁ t x, π₂ t x),
      fun v ↦ P₁ (fun t ↦ (finProdFinEquiv.symm (v t)).1) ∨
        P₂ (fun t ↦ (finProdFinEquiv.symm (v t)).2),
      ?_, ?_⟩
    · intro t c
      rcases finProdFinEquiv.surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
      have hpre : (fun x ↦ finProdFinEquiv (π₁ t x, π₂ t x)) ⁻¹' {finProdFinEquiv (c₁, c₂)} =
          (π₁ t ⁻¹' {c₁}) ∩ (π₂ t ⁻¹' {c₂}) := by
        ext x
        simp [finProdFinEquiv.injective.eq_iff, Prod.ext_iff]
      rw [hpre]
      exact inter_mem_internalAlgebra (hπ₁ t c₁) (hπ₂ t c₂)
    · ext x
      simp
  sdiff_mem := by
    rintro _ _ ⟨M₁, hM₁, π₁, P₁, hπ₁, rfl⟩ ⟨M₂, hM₂, π₂, P₂, hπ₂, rfl⟩
    refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
      fun t x ↦ finProdFinEquiv (π₁ t x, π₂ t x),
      fun v ↦ P₁ (fun t ↦ (finProdFinEquiv.symm (v t)).1) ∧
        ¬ P₂ (fun t ↦ (finProdFinEquiv.symm (v t)).2),
      ?_, ?_⟩
    · intro t c
      rcases finProdFinEquiv.surjective c with ⟨⟨c₁, c₂⟩, rfl⟩
      have hpre : (fun x ↦ finProdFinEquiv (π₁ t x, π₂ t x)) ⁻¹' {finProdFinEquiv (c₁, c₂)} =
          (π₁ t ⁻¹' {c₁}) ∩ (π₂ t ⁻¹' {c₂}) := by
        ext x
        simp [finProdFinEquiv.injective.eq_iff, Prod.ext_iff]
      rw [hpre]
      exact inter_mem_internalAlgebra (hπ₁ t c₁) (hπ₂ t c₂)
    · ext x
      simp

theorem univ_mem_lowerLevelAlg {k : ℕ} {N : ℕ → ℕ} (e : Finset (Fin k)) :
    Set.univ ∈ lowerLevelAlg (N := N) e :=
  ⟨1, Nat.one_pos, fun _ _ ↦ 0, fun _ ↦ True,
    fun t c ↦ by
      have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      convert univ_mem_internalAlgebra t.val
      ext x; simp,
    by ext x; simp⟩

theorem lowerSigma_eq_generateFrom_lowerLevelAlg {k : ℕ} {N : ℕ → ℕ} {e : Finset (Fin k)}
    (he : 1 ≤ e.card) :
    lowerSigma (N := N) e = MeasurableSpace.generateFrom (lowerLevelAlg e) := by
  classical
  apply le_antisymm
  · rw [lowerSigma_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro E hE
    rw [Set.mem_iUnion₂] at hE
    rcases hE with ⟨s, hs, hEs⟩
    have hse : s ⊂ e := Finset.mem_ssubsets.mp hs
    obtain ⟨i, hie, his⟩ := Finset.exists_of_ssubset hse
    let t₀ : Finset (Fin k) := e.erase i
    have ht₀_mem : t₀ ∈ e.powersetCard (e.card - 1) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset i e, Finset.card_erase_of_mem hie⟩
    have hst₀ : s ⊆ t₀ := Finset.subset_erase.mpr ⟨hse.1, his⟩
    have hEt₀ : E ∈ internalAlgebra t₀ := internalAlgebra_mono hst₀ hEs
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨2, by omega,
      fun t x ↦ if t.val = t₀ then (if x ∈ E then (1 : Fin 2) else 0) else 0,
      fun v ↦ v ⟨t₀, ht₀_mem⟩ = 1, ?_, ?_⟩
    · intro t c
      by_cases ht : t.val = t₀
      · rw [ht]
        fin_cases c
        · convert compl_mem_internalAlgebra hEt₀
          ext x; simp [ht]
        · convert hEt₀
          ext x; simp [ht]
      · fin_cases c
        · convert univ_mem_internalAlgebra t.val
          ext x; simp [ht]
        · convert empty_mem_internalAlgebra t.val
          ext x; simp [ht]
    · ext x
      simp
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨M, hM, π, P, hπ, rfl⟩
    let ι := {t : Finset (Fin k) // t ∈ e.powersetCard (e.card - 1)}
    have heq : {x | P (fun t ↦ π t x)} =
        ⋃ v ∈ Finset.univ.filter (fun v : ι → Fin M ↦ P v),
          ⋂ t ∈ (Finset.univ : Finset ι), π t ⁻¹' {v t} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff, true_implies]
      constructor
      · intro hx; exact ⟨fun t ↦ π t x, hx, fun _ ↦ rfl⟩
      · rintro ⟨v, hv, hxv⟩
        have hfun : (fun t ↦ π t x) = v := funext hxv
        rwa [hfun]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun v _ ↦ Finset.measurableSet_biInter _ fun t _ ↦ ?_
    have ht_ssub : t.val ⊂ e := by
      have ht_mem := Finset.mem_powersetCard.mp t.property
      exact Finset.ssubset_iff_subset_ne.mpr ⟨ht_mem.1, fun h ↦ by
        have hc := ht_mem.2; rw [h] at hc; omega⟩
    exact coordSigma_le_lowerSigma ht_ssub _
      (measurableSet_coordSigma_of_mem_internalAlgebra (hπ t (v t)))

/-- Any `lowerSigma e`-measurable set (`1 ≤ e.card`) can be approximated in symmetric difference
by an element of `lowerLevelAlg e`. -/
theorem exists_lowerLevelAlg_symmDiff_lt {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {e : Finset (Fin k)} (he : 1 ≤ e.card) {E : Set (UltraSpace k N)}
    (hE : MeasurableSet[lowerSigma e] E) {η : ℝ} (hη : 0 < η) :
    ∃ U ∈ lowerLevelAlg e, (loebMeasure hN (U ∆ E)).toReal < η := by
  let μe : @Measure (UltraSpace k N) (lowerSigma e) :=
    (loebMeasure hN).trim (lowerSigma_le_ambient e)
  have hfin : @IsFiniteMeasure (UltraSpace k N) (lowerSigma e) μe := by
    constructor
    rw [trim_measurableSet_eq (lowerSigma_le_ambient e) MeasurableSet.univ]
    exact measure_lt_top _ _
  have hcover : ∃ D : Set (Set (UltraSpace k N)),
      D.Countable ∧ D ⊆ lowerLevelAlg e ∧ μe (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr (univ_mem_lowerLevelAlg e),
      by simp⟩
  have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
  obtain ⟨U, hU_mem, hU_lt⟩ :=
    @exists_measure_symmDiff_lt_of_generateFrom_isSetRing (UltraSpace k N) (lowerSigma e) μe
      hfin (lowerLevelAlg e) (isSetRing_lowerLevelAlg e) hcover
      (lowerSigma_eq_generateFrom_lowerLevelAlg he) E hE (ENNReal.ofReal η) hεpos
  have hU_meas : MeasurableSet[lowerSigma e] U := by
    rw [lowerSigma_eq_generateFrom_lowerLevelAlg he]
    exact MeasurableSpace.measurableSet_generateFrom hU_mem
  rw [trim_measurableSet_eq (lowerSigma_le_ambient e) (hU_meas.symmDiff hE)] at hU_lt
  refine ⟨U, hU_mem, ?_⟩
  rw [← ENNReal.toReal_ofReal hη.le]
  exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hU_lt

/-- Common refinement of finitely many internal `t`-partitions into a single finite internal
`t`-partition. -/
lemma exists_common_refinement_internal {k : ℕ} {N : ℕ → ℕ} {t : Finset (Fin k)}
    {ι : Type*} [Finite ι] (M : ι → ℕ) (hM : ∀ i, 0 < M i)
    (π : ∀ i, UltraSpace k N → Fin (M i))
    (hπ : ∀ i c, π i ⁻¹' {c} ∈ internalAlgebra t) :
    ∃ (K : ℕ) (_ : 0 < K) (ρ : UltraSpace k N → Fin K)
      (proj : ∀ i, Fin K → Fin (M i)),
      (∀ c, ρ ⁻¹' {c} ∈ internalAlgebra t) ∧
      ∀ i x, π i x = proj i (ρ x) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let eFin : (∀ i, Fin (M i)) ≃ Fin (Fintype.card (∀ i, Fin (M i))) := Fintype.equivFin _
  have hKpos : 0 < Fintype.card (∀ i, Fin (M i)) := by
    have _ : Nonempty (∀ i, Fin (M i)) := ⟨fun i ↦ ⟨0, hM i⟩⟩
    exact Fintype.card_pos
  refine ⟨Fintype.card (∀ i, Fin (M i)), hKpos,
    fun x ↦ eFin (fun i ↦ π i x),
    fun i c ↦ (eFin.symm c) i, ?_, ?_⟩
  · intro c
    have hpre : (fun x ↦ eFin (fun i ↦ π i x)) ⁻¹' {c} =
        ⋂ i ∈ (Finset.univ : Finset ι), π i ⁻¹' {(eFin.symm c) i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_univ,
        true_implies]
      constructor
      · intro hx i
        have := congrArg (fun z ↦ (eFin.symm z) i) hx
        simpa using this
      · intro hx
        have hfun : (fun i ↦ π i x) = eFin.symm c := funext hx
        rw [hfun, Equiv.apply_symm_apply]
    rw [hpre]
    have hR := isSetRing_internalAlgebra (N := N) t
    clear hpre hKpos
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      exact univ_mem_internalAlgebra t
    | insert a s ha ih =>
      simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
      exact hR.inter_mem (hπ a _) ih
  · intro i x
    simp

/-- Simultaneous `L¹` approximation of finitely many `[0, 1]`-valued `lowerSigma`-measurable
functions at level `j ≥ 1` by a single finite level-`(j - 1)` internal partition family. -/
theorem exists_levelPartition_l1_approx {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {j : ℕ} (hj : 1 ≤ j) {Q : Type*} [Finite Q]
    (target : Q → Finset (Fin k)) (htarget : ∀ q, (target q).card = j)
    (f : Q → UltraSpace k N → ℝ)
    (hf_meas : ∀ q, Measurable[lowerSigma (target q)] (f q))
    (hf_mem : ∀ q x, f q x ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (_ : 0 < M) (π : Finset (Fin k) → UltraSpace k N → Fin M),
      (∀ t c, t.card = j - 1 → π t ⁻¹' {c} ∈ internalAlgebra t) ∧
      ∀ q : Q,
        let β : UltraSpace k N →
            {t : Finset (Fin k) // t ∈ (target q).powersetCard (j - 1)} → Fin M :=
          fun x t ↦ π t.val x
        ∫ x, |f q x - finCondExp (loebMeasure hN) β (f q) x| ∂(loebMeasure hN) < η := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨L, hL⟩ := exists_nat_gt (8 / η)
  have hLpos : 0 < L := by
    by_contra h0
    have hLz : L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hLz, Nat.cast_zero] at hL
    have hpos8 : (0 : ℝ) < 8 / η := by positivity
    linarith
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hinvL : 1 / (L : ℝ) < η / 8 := by
    rw [div_lt_iff₀ hLreal]
    have h1 : 8 < (L : ℝ) * η := (div_lt_iff₀ hη).mp hL
    linarith
  let A : Q → Fin L → Set (UltraSpace k N) :=
    fun q l ↦ {x | ((l.val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ f q x}
  have hA_meas : ∀ q l, MeasurableSet[lowerSigma (target q)] (A q l) := fun q l ↦
    hf_meas q measurableSet_Ici
  have hexU : ∀ q l, ∃ U ∈ lowerLevelAlg (target q),
      (loebMeasure hN (U ∆ A q l)).toReal < η / 8 := fun q l ↦
    exists_lowerLevelAlg_symmDiff_lt hN (htarget q ▸ hj) (hA_meas q l) (by positivity)
  choose U hU_alg hU_lt using hexU
  have hU_alg' := hU_alg
  choose Mql hMql πql Pql hπql hU_eq using hU_alg'
  let idx (t : Finset (Fin k)) :=
    {p : Q × Fin L // t ∈ (target p.1).powersetCard ((target p.1).card - 1)}
  have href : ∀ t : Finset (Fin k),
      ∃ (Kt : ℕ) (_ : 0 < Kt) (ρt : UltraSpace k N → Fin Kt)
        (projt : ∀ p : idx t, Fin Kt → Fin (Mql p.val.1 p.val.2)),
        (t.card = j - 1 → ∀ c, ρt ⁻¹' {c} ∈ internalAlgebra t) ∧
        ∀ p : idx t, ∀ x, πql p.val.1 p.val.2 ⟨t, p.property⟩ x = projt p (ρt x) := by
    intro t
    by_cases ht : t.card = j - 1
    · obtain ⟨Kt, hKt, ρt, projt, hρt, hcomp⟩ :=
        exists_common_refinement_internal (t := t) (ι := idx t)
          (fun p ↦ Mql p.val.1 p.val.2)
          (fun p ↦ hMql p.val.1 p.val.2)
          (fun p ↦ πql p.val.1 p.val.2 ⟨t, p.property⟩)
          (fun p c ↦ hπql p.val.1 p.val.2 ⟨t, p.property⟩ c)
      exact ⟨Kt, hKt, ρt, projt, fun _ ↦ hρt, hcomp⟩
    · have hempty : IsEmpty (idx t) := ⟨fun p ↦ by
        have hp := (Finset.mem_powersetCard.mp p.property).2
        rw [htarget p.val.1] at hp
        exact ht hp⟩
      exact ⟨1, Nat.one_pos, fun _ ↦ 0, fun p ↦ (hempty.false p).elim,
        fun h ↦ (ht h).elim, fun p ↦ (hempty.false p).elim⟩
  choose Kt hKt ρt projt hρt hcomp using href
  let M : ℕ := max 1 (Finset.univ.sup Kt)
  have hMpos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hKt_le : ∀ t, Kt t ≤ M := fun t ↦
    le_trans (Finset.le_sup (Finset.mem_univ t)) (le_max_right _ _)
  let π : Finset (Fin k) → UltraSpace k N → Fin M :=
    fun t x ↦ Fin.castLE (hKt_le t) (ρt t x)
  have hπ_mem : ∀ t c, t.card = j - 1 → π t ⁻¹' {c} ∈ internalAlgebra t := by
    intro t c ht
    by_cases hc : c.val < Kt t
    · have hpre : π t ⁻¹' {c} = ρt t ⁻¹' {⟨c.val, hc⟩} := by
        ext x
        simp only [π, Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_castLE]
      rw [hpre]
      exact hρt t ht ⟨c.val, hc⟩
    · have hpre : π t ⁻¹' {c} = ∅ := by
        ext x
        simp only [π, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        have hlt := (ρt t x).isLt
        have hval : (ρt t x).val = c.val := by simpa [Fin.ext_iff] using h
        omega
      rw [hpre]
      exact empty_mem_internalAlgebra t
  refine ⟨M, hMpos, π, hπ_mem, ?_⟩
  intro q
  let ιq := {t : Finset (Fin k) // t ∈ (target q).powersetCard (j - 1)}
  let β : UltraSpace k N → ιq → Fin M := fun x t ↦ π t.val x
  have hβ_meas : ∀ v : ιq → Fin M, MeasurableSet (β ⁻¹' {v}) := by
    intro v
    have hpre : β ⁻¹' {v} = ⋂ t ∈ (Finset.univ : Finset ιq), π t.val ⁻¹' {v t} := by
      ext x
      simp [β, funext_iff]
    rw [hpre]
    refine Finset.measurableSet_biInter _ fun t _ ↦ ?_
    have htcard : t.val.card = j - 1 := (Finset.mem_powersetCard.mp t.property).2
    exact measurableSet_of_mem_internalAlgebra (hπ_mem t.val (v t) htcard)
  let castSub : {t : Finset (Fin k) // t ∈ (target q).powersetCard ((target q).card - 1)} ≃ ιq :=
    Equiv.subtypeEquivRight fun t ↦ by rw [htarget q]
  let φ : (ιq → Fin M) → ℝ := fun v ↦
    (1 / (L : ℝ)) * ∑ l : Fin L,
      if Pql q l (fun t ↦
        if hlt : (v (castSub t)).val < Kt t.val then
          projt t.val ⟨(q, l), t.property⟩ ⟨(v (castSub t)).val, hlt⟩
        else ⟨0, hMql q l⟩) then (1 : ℝ) else 0
  have hφ_eq : ∀ x, φ (β x) =
      (1 / (L : ℝ)) * ∑ l : Fin L, (U q l).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    simp only [φ]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have harg : (fun t :
          {t : Finset (Fin k) // t ∈ (target q).powersetCard ((target q).card - 1)} ↦
        if hlt : (β x (castSub t)).val < Kt t.val then
          projt t.val ⟨(q, l), t.property⟩ ⟨(β x (castSub t)).val, hlt⟩
        else ⟨0, hMql q l⟩) = fun t ↦ πql q l t x := by
      funext t
      have hlt : (β x (castSub t)).val < Kt t.val := by
        change (ρt t.val x).val < Kt t.val
        exact (ρt t.val x).isLt
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨(β x (castSub t)).val, hlt⟩ : Fin (Kt t.val)) = ρt t.val x := by
        apply Fin.ext; rfl
      rw [hfin]
      exact (hcomp t.val ⟨(q, l), t.property⟩ x).symm
    rw [harg, hU_eq q l]
    simp [Set.indicator]
  have hfq_m : Measurable (f q) := (hf_meas q).mono (lowerSigma_le_ambient (target q)) le_rfl
  have hfq_int : Integrable (f q) (loebMeasure hN) :=
    Integrable.of_bound hfq_m.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem q x).1]; exact (hf_mem q x).2)
  have hA_m : ∀ l, MeasurableSet (A q l) := fun l ↦
    lowerSigma_le_ambient (target q) _ (hA_meas q l)
  have hU_m : ∀ l, MeasurableSet (U q l) := fun l ↦ by
    have h1 : MeasurableSet[lowerSigma (target q)] (U q l) := by
      rw [lowerSigma_eq_generateFrom_lowerLevelAlg (htarget q ▸ hj)]
      exact MeasurableSpace.measurableSet_generateFrom (hU_alg q l)
    exact lowerSigma_le_ambient (target q) _ h1
  have hφ_int : Integrable (fun x ↦ φ (β x)) (loebMeasure hN) :=
    integrable_of_comp_finPartition hβ_meas φ
  have hbound : ∀ x, |f q x - φ (β x)| ≤
      1 / (L : ℝ) + (1 / (L : ℝ)) * ∑ l : Fin L, (U q l ∆ A q l).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    rw [hφ_eq x]
    let g : ℝ := (1 / (L : ℝ)) * ∑ l : Fin L, (A q l).indicator (fun _ ↦ (1 : ℝ)) x
    have h1 : |f q x - g| ≤ 1 / (L : ℝ) := by
      have hg_eq : g = (1 / (L : ℝ)) *
          ∑ l : Fin L, if ((l.val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ f q x then (1 : ℝ) else 0 := by
        simp [g, Set.indicator, A]
      rw [hg_eq]
      exact abs_sub_staircase_le hLpos (hf_mem q x).1 (hf_mem q x).2
    have h2 : |g - (1 / (L : ℝ)) * ∑ l : Fin L, (U q l).indicator (fun _ ↦ (1 : ℝ)) x| ≤
        (1 / (L : ℝ)) * ∑ l : Fin L, (U q l ∆ A q l).indicator (fun _ ↦ (1 : ℝ)) x := by
      have hdiff : g - (1 / (L : ℝ)) * ∑ l : Fin L, (U q l).indicator (fun _ ↦ (1 : ℝ)) x =
          (1 / (L : ℝ)) * ∑ l : Fin L, ((A q l).indicator (fun _ ↦ (1 : ℝ)) x -
            (U q l).indicator (fun _ ↦ (1 : ℝ)) x) := by
        simp only [g, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ))]
      gcongr
      calc |∑ l : Fin L, ((A q l).indicator (fun _ ↦ (1 : ℝ)) x -
              (U q l).indicator (fun _ ↦ (1 : ℝ)) x)|
          ≤ ∑ l : Fin L, |(A q l).indicator (fun _ ↦ (1 : ℝ)) x -
              (U q l).indicator (fun _ ↦ (1 : ℝ)) x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin L, (U q l ∆ A q l).indicator (fun _ ↦ (1 : ℝ)) x := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hxU : x ∈ U q l <;> by_cases hxA : x ∈ A q l <;>
            simp [hxU, hxA, Set.mem_symmDiff]
    exact (abs_sub_le (f q x) g _).trans (add_le_add h1 h2)
  have hint_ind : ∀ l : Fin L,
      Integrable ((U q l ∆ A q l).indicator (fun _ ↦ (1 : ℝ))) (loebMeasure hN) := fun l ↦
    (integrable_const (1 : ℝ)).indicator ((hU_m l).symmDiff (hA_m l))
  have hsum_lt : (∑ l : Fin L, (loebMeasure hN (U q l ∆ A q l)).toReal) <
      ∑ _l : Fin L, (η / 8) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩ (fun l _ ↦ hU_lt q l)
  have hstep1 : ∫ x, |f q x - φ (β x)| ∂(loebMeasure hN) < η / 2 := by
    calc ∫ x, |f q x - φ (β x)| ∂(loebMeasure hN)
        ≤ ∫ x, (1 / (L : ℝ) +
            (1 / (L : ℝ)) * ∑ l : Fin L, (U q l ∆ A q l).indicator (fun _ ↦ (1 : ℝ)) x)
            ∂(loebMeasure hN) :=
          integral_mono (hfq_int.sub hφ_int).abs
            ((integrable_const _).add ((integrable_finsetSum _ fun l _ ↦ hint_ind l).const_mul _))
            hbound
      _ = 1 / (L : ℝ) + (1 / (L : ℝ)) *
            ∑ l : Fin L, (loebMeasure hN (U q l ∆ A q l)).toReal := by
          rw [integral_add (integrable_const _)
              ((integrable_finsetSum _ fun l _ ↦ hint_ind l).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_finsetSum _ fun l _ ↦ hint_ind l]
          congr 2
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [integral_indicator_const (1 : ℝ) ((hU_m l).symmDiff (hA_m l)), smul_eq_mul, mul_one,
            Measure.real_def]
      _ < η / 8 + (1 / (L : ℝ)) * ∑ _l : Fin L, (η / 8) := by gcongr
      _ = η / 8 + η / 8 := by simp [hLreal.ne']
      _ < η / 2 := by linarith
  calc ∫ x, |f q x - finCondExp (loebMeasure hN) β (f q) x| ∂(loebMeasure hN)
      ≤ 2 * ∫ x, |f q x - φ (β x)| ∂(loebMeasure hN) :=
        integral_abs_sub_finCondExp_le_two_mul hβ_meas hfq_int φ
    _ < 2 * (η / 2) := by linarith
    _ = η := by ring

end

end HypergraphRegularity.Loeb
