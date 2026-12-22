module

public import PaperLib.Dynamics.SymbolicDynamics.BHSBlocks

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair Bernoulli Measure Bounds for the BHS Block Hierarchy

Establishes shift invariance, disjoint finite-window independence, exact renewal-mark
probabilities, disjoint-block gap-failure bounds, the inductive valid-tail failure bound,
`HasBHSBlockDecomposition`, and summable nesting-failure probabilities under the fair i.i.d.
Bernoulli product measure on `ℤ → Bool` for the Berger–Hoffman–Sidoravicius (BHS) nested
renewal-mark hierarchy. All definitions and theorems use standard Lean axioms only.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib.SymbolicDynamics.FullShift
open scoped BigOperators ENNReal Topology

namespace SymbolicDynamics.FullShift

/-! ### Fair Bernoulli Shift Invariance and Finite-Window Independence -/

private lemma eq_preimage_domRestrict_of_finset_dep (I : Finset ℤ) {A : Set (ℤ → Bool)}
    (hA : ∀ y₁ y₂ : ℤ → Bool, (∀ t ∈ I, y₁ t = y₂ t) → (y₁ ∈ A ↔ y₂ ∈ A)) :
    A = (I : Set ℤ).domRestrict ⁻¹' ((I : Set ℤ).domRestrict '' A) := by
  ext y
  exact ⟨fun hy ↦ ⟨y, hy, rfl⟩,
    fun ⟨y', hy', heq⟩ ↦ (hA y' y fun t ht ↦ congrFun heq ⟨t, ht⟩).mp hy'⟩

private lemma measurable_domRestrict_finset (I : Finset ℤ) :
    Measurable (fun y : ℤ → Bool ↦ (I : Set ℤ).domRestrict y) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.val

private lemma measurableSet_of_finset_dep (I : Finset ℤ) {A : Set (ℤ → Bool)}
    (hA : ∀ y₁ y₂ : ℤ → Bool, (∀ t ∈ I, y₁ t = y₂ t) → (y₁ ∈ A ↔ y₂ ∈ A)) :
    MeasurableSet A := by
  rw [eq_preimage_domRestrict_of_finset_dep I hA]
  exact measurable_domRestrict_finset I (Set.toFinite ((I : Set ℤ).domRestrict '' A)).measurableSet

/-- Shift invariance of the fair i.i.d. Bernoulli product measure on `ℤ → Bool`. -/
theorem map_shift_fairBernoulli (m : ℤ) :
    (bernoulliHomMeasure ℤ fairCoinParam).map (fun (y : ℤ → Bool) (t : ℤ) ↦ y (t + m)) =
      bernoulliHomMeasure ℤ fairCoinParam := by
  rw [bernoulliHomMeasure_def]
  have h := map_piCongrLeft_bernoulliProdMeasure (fun _ : ℤ ↦ fairCoinParam) (Equiv.subRight m)
  convert h using 2
  ext y t
  have he : (Equiv.subRight m) (t + m) = t := by simp [Equiv.subRight]
  have hpi := Equiv.piCongrLeft_apply_apply (fun _ : ℤ ↦ Bool) (Equiv.subRight m) y (t + m)
  rw [he] at hpi
  exact hpi.symm

/-- Preimage under a coordinate shift preserves fair Bernoulli measure. -/
theorem fairBernoulli_preimage_shift (m : ℤ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    bernoulliHomMeasure ℤ fairCoinParam {y : ℤ → Bool | (fun t ↦ y (t + m)) ∈ S} =
      bernoulliHomMeasure ℤ fairCoinParam S := by
  have hmeas : Measurable (fun (y : ℤ → Bool) (t : ℤ) ↦ y (t + m)) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + m)
  have h := Measure.map_apply (μ := bernoulliHomMeasure ℤ fairCoinParam) hmeas hS
  rw [map_shift_fairBernoulli m] at h
  exact h.symm

/-- Events depending on disjoint finite coordinate windows are independent under the fair
Bernoulli product measure on `ℤ → Bool`. -/
theorem fairBernoulli_inter_eq_mul_of_disjoint {I J : Finset ℤ} (hIJ : Disjoint I J)
    {A B : Set (ℤ → Bool)}
    (hA : ∀ y₁ y₂ : ℤ → Bool, (∀ t ∈ I, y₁ t = y₂ t) → (y₁ ∈ A ↔ y₂ ∈ A))
    (hB : ∀ y₁ y₂ : ℤ → Bool, (∀ t ∈ J, y₁ t = y₂ t) → (y₁ ∈ B ↔ y₂ ∈ B)) :
    bernoulliHomMeasure ℤ fairCoinParam (A ∩ B) =
      bernoulliHomMeasure ℤ fairCoinParam A * bernoulliHomMeasure ℤ fairCoinParam B := by
  rw [bernoulliHomMeasure_def]
  have hind := indepFun_domRestrict_bernoulliProdMeasure (fun _ : ℤ ↦ fairCoinParam)
    (Finset.disjoint_coe.mpr hIJ)
  have hAm : MeasurableSet ((I : Set ℤ).domRestrict '' A) := (Set.toFinite _).measurableSet
  have hBm : MeasurableSet ((J : Set ℤ).domRestrict '' B) := (Set.toFinite _).measurableSet
  rw [eq_preimage_domRestrict_of_finset_dep I hA, eq_preimage_domRestrict_of_finset_dep J hB]
  exact hind.measure_inter_preimage_eq_mul _ _ hAm hBm

/-! ### Exact Renewal-Mark Probabilities and Disjoint-Block Gap-Failure Bounds -/

private lemma card_Icc_sub (t : ℤ) (a : ℕ) : (Finset.Icc (t - (a : ℤ)) t).card = a + 1 := by
  rw [Int.card_Icc]; omega

private lemma fairCoinParam_toNNReal :
    (unitInterval.toNNReal fairCoinParam : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_coe_nnreal]; congr 1

private lemma fairCoinParam_symm_toNNReal :
    (unitInterval.toNNReal (unitInterval.symm fairCoinParam) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_coe_nnreal]; congr 1; simp [unitInterval.symm, fairCoinParam_coe]; norm_num

/-- Exact fair Bernoulli probability of a level-`(k + 1)` renewal mark at site `t`. -/
theorem fairBernoulli_bhsMark (P k : ℕ) (t : ℤ) :
    bernoulliHomMeasure ℤ fairCoinParam {y : ℤ → Bool | bhsMark P (k + 1) y t} =
      ENNReal.ofReal (bhsMarkProb P (k + 1)) := by
  set a := bhsRunLen P (k + 1)
  set F : Finset ℤ := Finset.Icc (t - (a : ℤ)) t
  let ω₀ : ↥(F : Set ℤ) → Bool := fun x ↦ decide (x.val ≠ t)
  have hpre : {y : ℤ → Bool | bhsMark P (k + 1) y t} =
      (fun y : ℤ → Bool ↦ (F : Set ℤ).domRestrict y) ⁻¹' {ω₀} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, bhsMark_succ]
    constructor
    · rintro ⟨ht, hrun⟩
      funext ⟨x, hx⟩
      simp only [Set.domRestrict_apply, ω₀]
      have hx' : t - (a : ℤ) ≤ x ∧ x ≤ t := Finset.mem_Icc.mp hx
      by_cases hxt : x = t
      · subst hxt; simp [ht]
      · simp only [decide_eq_true hxt]
        have hi : (t - 1 - x).toNat < a := by omega
        have h := hrun (t - 1 - x).toNat hi
        rwa [show t - 1 - ((t - 1 - x).toNat : ℤ) = x by omega] at h
    · intro h
      refine ⟨?_, fun i hi ↦ ?_⟩
      · have h0 := congrFun h ⟨t, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
        simpa [ω₀] using h0
      · have hmem : t - 1 - (i : ℤ) ∈ F := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 := congrFun h ⟨t - 1 - (i : ℤ), hmem⟩
        have hne : t - 1 - (i : ℤ) ≠ t := by omega
        simpa [ω₀, hne] using h1
  rw [hpre, bernoulliHomMeasure_def,
    ← Measure.map_apply (measurable_domRestrict_finset F) (measurableSet_singleton ω₀),
    map_domRestrict_bernoulliProdMeasure (fun _ ↦ fairCoinParam) (F : Set ℤ),
    bernoulliProdMeasure_singleton]
  have hprod : (∏ i : ↥(F : Set ℤ),
      if ω₀ i then (unitInterval.toNNReal fairCoinParam : ℝ≥0∞)
      else (unitInterval.toNNReal (unitInterval.symm fairCoinParam) : ℝ≥0∞)) =
      (ENNReal.ofReal (1 / 2)) ^ (a + 1) := by
    have hconst : ∀ i : ↥(F : Set ℤ),
        (if ω₀ i then (unitInterval.toNNReal fairCoinParam : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm fairCoinParam) : ℝ≥0∞)) =
        ENNReal.ofReal (1 / 2) := fun i ↦ by
      cases ω₀ i <;> simp [fairCoinParam_toNNReal, fairCoinParam_symm_toNNReal]
    rw [Finset.prod_congr rfl fun i _ ↦ hconst i, Finset.prod_const, Finset.card_univ,
      show Fintype.card ↥(F : Set ℤ) = F.card by simp, card_Icc_sub t a]
  rw [hprod, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), bhsMarkProb_eq_inv]
  congr 1; rw [one_div, inv_pow]

private lemma bhsMarkProb_le_one (P k : ℕ) : bhsMarkProb P k ≤ 1 := by
  rw [bhsMarkProb_eq_inv]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)

private lemma bhsMarkProb_nonneg (P k : ℕ) : 0 ≤ bhsMarkProb P k := by
  rw [bhsMarkProb_eq_inv]; positivity

/-- Disjoint-block upper bound on the probability that no level-`(k + 1)` renewal mark occurs in a
right window `Finset.Ioc s (s + W)`. -/
theorem fairBernoulli_no_bhsMarkAfter_Ioc_le (P k : ℕ) (s : ℤ) (W : ℕ) :
    bernoulliHomMeasure ℤ fairCoinParam
      {y : ℤ → Bool | ∀ u ∈ Finset.Ioc s (s + (W : ℤ)), ¬ bhsMarkAfter P (k + 1) s y u} ≤
      ENNReal.ofReal ((1 - bhsMarkProb P (k + 1)) ^ (W / (bhsRunLen P (k + 1) + 2))) := by
  set a := bhsRunLen P (k + 1)
  set d := a + 2
  set m := W / d
  let u : ℕ → ℤ := fun r ↦ s + (((r + 1) * d : ℕ) : ℤ)
  have hsub : {y : ℤ → Bool | ∀ v ∈ Finset.Ioc s (s + (W : ℤ)), ¬ bhsMarkAfter P (k + 1) s y v} ⊆
      ⋂ r ∈ Finset.range m, {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u r)} := by
    intro y hy
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hy ⊢
    intro r hr hmark
    have hrd : (r + 1) * d ≤ W :=
      (Nat.mul_le_mul_right d hr).trans (Nat.div_mul_le_self W d)
    have hgt : a + 2 ≤ (r + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos r)
    have hmem : u r ∈ Finset.Ioc s (s + (W : ℤ)) := by
      rw [Finset.mem_Ioc]; dsimp only [u]; omega
    exact hy (u r) hmem ((bhsMarkAfter_succ P k s y (u r)).mpr ⟨by dsimp only [u]; omega, hmark⟩)
  have hind : ∀ n : ℕ,
      bernoulliHomMeasure ℤ fairCoinParam
        (⋂ r ∈ Finset.range n, {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u r)}) =
        (ENNReal.ofReal (1 - bhsMarkProb P (k + 1))) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : (⋂ r ∈ Finset.range (n + 1), {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u r)}) =
          (⋂ r ∈ Finset.range n, {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u r)}) ∩
            {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u n)} := by
        ext y
        simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨fun r hr ↦ h r (Nat.lt_succ_of_lt hr), h n (Nat.lt_succ_self n)⟩,
          fun ⟨h1, h2⟩ r hr ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
            · exact h1 r hlt
            · exact h2⟩
      rw [hsplit, pow_succ]
      have hdisj : Disjoint (Finset.Icc (s + 1) (s + ((n * d : ℕ) : ℤ)))
          (Finset.Icc (u n - (a : ℤ)) (u n)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2
        have hmul : (n + 1) * d = n * d + a + 2 := by dsimp only [d]; ring
        have : u n - (a : ℤ) = s + ((n * d : ℕ) : ℤ) + 2 := by
          dsimp only [u]; rw [hmul]; push_cast; ring
        omega
      have hdep1 : ∀ y₁ y₂ : ℤ → Bool,
          (∀ x ∈ Finset.Icc (s + 1) (s + ((n * d : ℕ) : ℤ)), y₁ x = y₂ x) →
          (y₁ ∈ ⋂ r ∈ Finset.range n, {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u r)} ↔
           y₂ ∈ ⋂ r ∈ Finset.range n, {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u r)}) := by
        intro y₁ y₂ hy
        simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
        refine forall₂_congr fun r hr ↦ not_congr (bhsMark_congr_Icc P (k + 1) fun x hx ↦ ?_)
        rw [Finset.mem_Icc] at hx
        have h1 : (r + 1) * d ≤ n * d := Nat.mul_le_mul_right d hr
        have h2 : a + 2 ≤ (r + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos r)
        have hx' : s + (((r + 1) * d : ℕ) : ℤ) - (a : ℤ) ≤ x ∧
            x ≤ s + (((r + 1) * d : ℕ) : ℤ) := hx
        exact hy x (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hdep2 : ∀ y₁ y₂ : ℤ → Bool,
          (∀ x ∈ Finset.Icc (u n - (a : ℤ)) (u n), y₁ x = y₂ x) →
          (y₁ ∈ {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u n)} ↔
           y₂ ∈ {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u n)}) :=
        fun _ _ hy ↦ not_congr (bhsMark_congr_Icc P (k + 1) hy)
      rw [fairBernoulli_inter_eq_mul_of_disjoint hdisj hdep1 hdep2, ih]
      congr 1
      have hmeas : MeasurableSet {y : ℤ → Bool | bhsMark P (k + 1) y (u n)} :=
        measurableSet_of_finset_dep (Finset.Icc (u n - (a : ℤ)) (u n))
          fun _ _ hy ↦ bhsMark_congr_Icc P (k + 1) hy
      have hcompl : {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u n)} =
          {y : ℤ → Bool | bhsMark P (k + 1) y (u n)}ᶜ := rfl
      rw [hcompl, prob_compl_eq_one_sub hmeas, fairBernoulli_bhsMark,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (bhsMarkProb_nonneg P (k + 1))]
  calc bernoulliHomMeasure ℤ fairCoinParam
        {y : ℤ → Bool | ∀ v ∈ Finset.Ioc s (s + (W : ℤ)), ¬ bhsMarkAfter P (k + 1) s y v}
      ≤ bernoulliHomMeasure ℤ fairCoinParam
          (⋂ r ∈ Finset.range m, {y : ℤ → Bool | ¬ bhsMark P (k + 1) y (u r)}) :=
        measure_mono hsub
    _ = (ENNReal.ofReal (1 - bhsMarkProb P (k + 1))) ^ m := hind m
    _ = ENNReal.ofReal ((1 - bhsMarkProb P (k + 1)) ^ m) :=
        (ENNReal.ofReal_pow (sub_nonneg.mpr (bhsMarkProb_le_one P (k + 1))) m).symm

/-- Gap-failure bound for `bhsNextMarkAfter P (k + 1) y s = none`. -/
theorem fairBernoulli_bhsNextMarkAfter_eq_none_le (P k : ℕ) (s : ℤ) :
    bernoulliHomMeasure ℤ fairCoinParam {y : ℤ → Bool | bhsNextMarkAfter P (k + 1) y s = none} ≤
      ENNReal.ofReal ((1 - bhsMarkProb P (k + 1)) ^
        (bhsLen P (k + 1) / (bhsRunLen P (k + 1) + 2))) := by
  have heq : {y : ℤ → Bool | bhsNextMarkAfter P (k + 1) y s = none} =
      {y : ℤ → Bool | ∀ u ∈ Finset.Ioc s (s + (bhsLen P (k + 1) : ℤ)),
        ¬ bhsMarkAfter P (k + 1) s y u} := by
    ext y; exact bhsNextMarkAfter_eq_none_iff P (k + 1) y s
  rw [heq]
  exact fairBernoulli_no_bhsMarkAfter_Ioc_le P k s (bhsLen P (k + 1))

/-- Half-length gap-failure bound for `bhsNextMarkAfter P (k + 1) y s = none`, matching
`bhsGapFail_le`. -/
theorem fairBernoulli_bhsNextMarkAfter_eq_none_le_half (P k : ℕ) (s : ℤ) :
    bernoulliHomMeasure ℤ fairCoinParam {y : ℤ → Bool | bhsNextMarkAfter P (k + 1) y s = none} ≤
      ENNReal.ofReal ((1 - bhsMarkProb P (k + 1)) ^
        ((bhsLen P (k + 1) / 2) / (bhsRunLen P (k + 1) + 2))) := by
  refine (fairBernoulli_bhsNextMarkAfter_eq_none_le P k s).trans ?_
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one
    (sub_nonneg.mpr (bhsMarkProb_le_one P (k + 1)))
    (sub_le_self 1 (bhsMarkProb_nonneg P (k + 1))) ?_)
  exact Nat.div_le_div_right (Nat.div_le_self _ 2)

/-! ### Inductive Valid-Tail Failure Bound -/

private lemma bhsBegCap_le_bhsLen_aux (P k : ℕ) : bhsBegCap P k ≤ bhsLen P k := by
  cases k with | zero => simp | succ m => exact (bhsBegCap_lt_bhsLen P m).le

private lemma bhsStepSeq_eq_some_congr_Ioc (P k i : ℕ) {y₁ y₂ : ℤ → Bool} {s u : ℤ}
    (hy : ∀ x ∈ Finset.Ioc s u, y₁ x = y₂ x) :
    bhsStepSeq P k y₁ s i = some u ↔ bhsStepSeq P k y₂ s i = some u := by
  have hfwd : ∀ (z₁ z₂ : ℤ → Bool) (n : ℕ) (v : ℤ),
      (∀ x ∈ Finset.Ioc s v, z₁ x = z₂ x) →
      bhsStepSeq P k z₁ s n = some v → bhsStepSeq P k z₂ s n = some v := by
    intro z₁ z₂ n
    induction n with
    | zero => intro v _ h; simpa using h
    | succ n ih =>
      intro v hz h
      rw [bhsStepSeq_succ, Option.bind_eq_some_iff] at h
      obtain ⟨w, hw, hnext⟩ := h
      have hwb := bhsStepSeq_bounds hw
      have hnb := (bhsNextMarkAfter_eq_some_iff P k z₁ w v).mp hnext
      have hw2 := ih w (fun x hx ↦ hz x (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hx).1,
        (Finset.mem_Ioc.mp hx).2.trans hnb.1.le⟩)) hw
      have hnext2 := bhsNextMarkAfter_congr_of_some P k hnext fun x hx ↦
        hz x (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hx).1; omega,
          (Finset.mem_Ioc.mp hx).2⟩)
      rw [bhsStepSeq_succ, hw2, Option.bind_some, hnext2]
  exact ⟨hfwd y₁ y₂ i u hy, hfwd y₂ y₁ i u fun x hx ↦ (hy x hx).symm⟩

private lemma bhsStepSeq_none_bound (P k : ℕ) (s : ℤ) (n : ℕ) :
    bernoulliHomMeasure ℤ fairCoinParam {y : ℤ → Bool | bhsStepSeq P k y s n = none} ≤
      (n : ℝ≥0∞) * bernoulliHomMeasure ℤ fairCoinParam
        {y : ℤ → Bool | bhsNextMarkAfter P k y 0 = none} := by
  set μ := bernoulliHomMeasure ℤ fairCoinParam
  have hsub : {y : ℤ → Bool | bhsStepSeq P k y s n = none} ⊆
      ⋃ i ∈ Finset.range n,
        ⋃ u ∈ Finset.Icc s (s + (i : ℤ) * (bhsLen P k : ℤ)),
          ({y : ℤ → Bool | bhsStepSeq P k y s i = some u} ∩
            {y : ℤ → Bool | bhsNextMarkAfter P k y u = none}) := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    have hex : ∃ i < n, bhsStepSeq P k y s i ≠ none ∧ bhsStepSeq P k y s (i + 1) = none := by
      induction n with
      | zero => simp at hy
      | succ m ih =>
        cases hm : bhsStepSeq P k y s m with
        | none => obtain ⟨i, hi, h1, h2⟩ := ih hm; exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
        | some u => exact ⟨m, Nat.lt_succ_self m, by simp [hm], hy⟩
    obtain ⟨i, hi, hne, hnone⟩ := hex
    cases hsi : bhsStepSeq P k y s i with
    | none => exact (hne hsi).elim
    | some u =>
      have hbd := bhsStepSeq_bounds hsi
      rw [bhsStepSeq_succ, hsi, Option.bind_some] at hnone
      simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_Icc, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      exact ⟨i, hi, u, ⟨by omega, hbd.2⟩, hsi, hnone⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hstep : ∀ i ∈ Finset.range n,
      μ (⋃ u ∈ Finset.Icc s (s + (i : ℤ) * (bhsLen P k : ℤ)),
          ({y : ℤ → Bool | bhsStepSeq P k y s i = some u} ∩
            {y : ℤ → Bool | bhsNextMarkAfter P k y u = none})) ≤
        μ {y : ℤ → Bool | bhsNextMarkAfter P k y 0 = none} := by
    intro i _
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hind : ∀ u ∈ Finset.Icc s (s + (i : ℤ) * (bhsLen P k : ℤ)),
        μ ({y : ℤ → Bool | bhsStepSeq P k y s i = some u} ∩
            {y : ℤ → Bool | bhsNextMarkAfter P k y u = none}) =
          μ {y : ℤ → Bool | bhsStepSeq P k y s i = some u} *
            μ {y : ℤ → Bool | bhsNextMarkAfter P k y 0 = none} := by
      intro u _
      have hdisj : Disjoint (Finset.Ioc s u) (Finset.Ioc u (u + (bhsLen P k : ℤ))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Ioc] at hx1 hx2; omega
      have heq := fairBernoulli_inter_eq_mul_of_disjoint hdisj
        (A := {y : ℤ → Bool | bhsStepSeq P k y s i = some u})
        (B := {y : ℤ → Bool | bhsNextMarkAfter P k y u = none})
        (fun _ _ hy ↦ bhsStepSeq_eq_some_congr_Ioc P k i hy)
        (fun _ _ hy ↦ by simp only [Set.mem_ofPred_eq, bhsNextMarkAfter_congr_Ioc P k hy])
      rw [heq]; congr 1
      have hmeas0 : MeasurableSet {y : ℤ → Bool | bhsNextMarkAfter P k y 0 = none} :=
        measurableSet_of_finset_dep (Finset.Ioc 0 (0 + (bhsLen P k : ℤ)))
          fun _ _ hy ↦ by simp only [Set.mem_ofPred_eq, bhsNextMarkAfter_congr_Ioc P k hy]
      have hsh : {y : ℤ → Bool | bhsNextMarkAfter P k y u = none} =
          {y : ℤ → Bool | (fun t ↦ y (t + u)) ∈
            {z : ℤ → Bool | bhsNextMarkAfter P k z 0 = none}} := by
        ext y; simp [bhsNextMarkAfter_shift]
      rw [hsh, fairBernoulli_preimage_shift u hmeas0]
    rw [Finset.sum_congr rfl hind, ← Finset.sum_mul]
    have hdisj_u : (Finset.Icc s (s + (i : ℤ) * (bhsLen P k : ℤ)) : Set ℤ).PairwiseDisjoint
        fun u ↦ {y : ℤ → Bool | bhsStepSeq P k y s i = some u} := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Set.disjoint_left]; intro y h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hne (Option.some.inj (h1.symm.trans h2))
    have hmeas_u : ∀ u ∈ Finset.Icc s (s + (i : ℤ) * (bhsLen P k : ℤ)),
        MeasurableSet {y : ℤ → Bool | bhsStepSeq P k y s i = some u} := fun u _ ↦
      measurableSet_of_finset_dep (Finset.Ioc s u) fun _ _ hy ↦
        bhsStepSeq_eq_some_congr_Ioc P k i hy
    rw [← measure_biUnion_finset hdisj_u hmeas_u]
    calc μ (⋃ u ∈ Finset.Icc s (s + (i : ℤ) * (bhsLen P k : ℤ)),
            {y : ℤ → Bool | bhsStepSeq P k y s i = some u}) *
            μ {y : ℤ → Bool | bhsNextMarkAfter P k y 0 = none}
        ≤ μ Set.univ * μ {y : ℤ → Bool | bhsNextMarkAfter P k y 0 = none} :=
          mul_le_mul_of_nonneg_right (measure_mono (Set.subset_univ _)) zero_le
      _ = μ {y : ℤ → Bool | bhsNextMarkAfter P k y 0 = none} := by simp [μ]
  calc ∑ i ∈ Finset.range n,
        μ (⋃ u ∈ Finset.Icc s (s + (i : ℤ) * (bhsLen P k : ℤ)),
            ({y : ℤ → Bool | bhsStepSeq P k y s i = some u} ∩
              {y : ℤ → Bool | bhsNextMarkAfter P k y u = none}))
      ≤ ∑ _i ∈ Finset.range n, μ {y : ℤ → Bool | bhsNextMarkAfter P k y 0 = none} :=
        Finset.sum_le_sum hstep
    _ = (n : ℝ≥0∞) * μ {y : ℤ → Bool | bhsNextMarkAfter P k y 0 = none} := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private def bhsBadPred (P k : ℕ) (y : ℤ → Bool) (s : ℤ) (i : ℕ) : Bool :=
  match bhsStepSeq P k y s i with
  | some si => !bhsValidTailDec P k y si
  | none => false

private def bhsBadCount (P k : ℕ) (y : ℤ → Bool) (s : ℤ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i ↦ bhsBadPred P k y s i = true).card

private lemma bhsBadPred_eq_true_iff (P k : ℕ) (y : ℤ → Bool) (s : ℤ) (i : ℕ) :
    bhsBadPred P k y s i = true ↔
      match bhsStepSeq P k y s i with
      | some si => ¬ bhsValidTail P k y si
      | none => False := by
  unfold bhsBadPred
  cases bhsStepSeq P k y s i with
  | none => simp
  | some si =>
    simp only [Bool.not_eq_true', bhsValidTail_eq_decide]
    cases bhsValidTailDec P k y si <;> simp

private lemma bhsBadCount_le (P k : ℕ) (y : ℤ → Bool) (s : ℤ) (n : ℕ) :
    bhsBadCount P k y s n ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

private lemma bhsBadCount_succ_of_some (P k : ℕ) (y : ℤ → Bool) (s u : ℤ) (n : ℕ)
    (hu : bhsStepSeq P k y s n = some u) :
    bhsBadCount P k y s (n + 1) =
      bhsBadCount P k y s n + if ¬ bhsValidTail P k y u then 1 else 0 := by
  unfold bhsBadCount
  rw [Finset.range_add_one, Finset.filter_insert]
  have hnotmem : n ∉ (Finset.range n).filter (fun i ↦ bhsBadPred P k y s i = true) :=
    fun h ↦ (Nat.lt_irrefl n) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have hpred : bhsBadPred P k y s n = true ↔ ¬ bhsValidTail P k y u := by
    rw [bhsBadPred_eq_true_iff, hu]
  by_cases hv : bhsValidTail P k y u
  · have hf : ¬ (bhsBadPred P k y s n = true) := fun h ↦ hpred.mp h hv
    simp [hv, hf]
  · have ht : bhsBadPred P k y s n = true := hpred.mpr hv
    simp [hv, ht, Finset.card_insert_of_notMem hnotmem]

private lemma bhsStepSeq_and_badCount_congr_Ioc (P k n : ℕ) {y₁ y₂ : ℤ → Bool} {s u : ℤ} {c : ℕ}
    (hy : ∀ x ∈ Finset.Ioc s u, y₁ x = y₂ x) :
    (bhsStepSeq P k y₁ s n = some u ∧ bhsBadCount P k y₁ s n = c) ↔
      (bhsStepSeq P k y₂ s n = some u ∧ bhsBadCount P k y₂ s n = c) := by
  have hfwd : ∀ (z₁ z₂ : ℤ → Bool), (∀ x ∈ Finset.Ioc s u, z₁ x = z₂ x) →
      bhsStepSeq P k z₁ s n = some u →
      bhsStepSeq P k z₂ s n = some u ∧ bhsBadCount P k z₁ s n = bhsBadCount P k z₂ s n := by
    intro z₁ z₂ hz h1
    have h2 : bhsStepSeq P k z₂ s n = some u := (bhsStepSeq_eq_some_congr_Ioc P k n hz).mp h1
    refine ⟨h2, ?_⟩
    unfold bhsBadCount
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hi ↦ ?_
    rw [bhsBadPred_eq_true_iff, bhsBadPred_eq_true_iff]
    obtain ⟨si, hsi, hsi_le⟩ := bhsStepSeq_mono_of_some (i := i) hi.le h1
    obtain ⟨si1, hsi1, hsi1_le⟩ := bhsStepSeq_mono_of_some (i := i + 1) hi h1
    have hsi_bd := bhsStepSeq_bounds hsi
    have hsi2 : bhsStepSeq P k z₂ s i = some si :=
      (bhsStepSeq_eq_some_congr_Ioc P k i fun x hx ↦
        hz x (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hx).1, by
          have := (Finset.mem_Ioc.mp hx).2; omega⟩)).mp hsi
    have hsi1_2 : bhsStepSeq P k z₂ s (i + 1) = some si1 :=
      (bhsStepSeq_eq_some_congr_Ioc P k (i + 1) fun x hx ↦
        hz x (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hx).1, by
          have := (Finset.mem_Ioc.mp hx).2; omega⟩)).mp hsi1
    rw [bhsStepSeq_succ, hsi, Option.bind_some] at hsi1
    rw [bhsStepSeq_succ, hsi2, Option.bind_some] at hsi1_2
    rw [hsi, hsi2]; dsimp only
    refine not_congr ⟨fun hv1 ↦ ?_, fun hv2 ↦ ?_⟩
    · have hbe := bhsBegEnd_le_of_nextMarkAfter hv1 hsi1
      exact (bhsValidTail_congr_of_begEnd P k hv1 fun x hx ↦
        hz x (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hx).1; omega,
          by have := (Finset.mem_Ioc.mp hx).2; omega⟩)).1
    · have hbe := bhsBegEnd_le_of_nextMarkAfter hv2 hsi1_2
      exact (bhsValidTail_congr_of_begEnd P k hv2 fun x hx ↦
        (hz x (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hx).1; omega,
          by have := (Finset.mem_Ioc.mp hx).2; omega⟩)).symm).1
  exact ⟨fun ⟨h1, hc⟩ ↦ let ⟨h2, heq⟩ := hfwd y₁ y₂ hy h1; ⟨h2, heq.symm.trans hc⟩,
    fun ⟨h2, hc⟩ ↦ let ⟨h1, heq⟩ := hfwd y₂ y₁ (fun x hx ↦ (hy x hx).symm) h2;
      ⟨h1, heq.symm.trans hc⟩⟩

private lemma bhsExpMoment_bound {P k : ℕ} (s : ℤ)
    (hih : ∀ t : ℤ, bernoulliHomMeasure ℤ fairCoinParam {y | ¬ bhsValidTail P k y t} ≤
      ENNReal.ofReal (1 / 8)) (n : ℕ) :
    ∑ c ∈ Finset.range (n + 1), (2 : ℝ≥0∞) ^ c *
      bernoulliHomMeasure ℤ fairCoinParam
        {y : ℤ → Bool | bhsStepSeq P k y s n ≠ none ∧ bhsBadCount P k y s n = c} ≤
      (ENNReal.ofReal (9 / 8)) ^ n := by
  set μ := bernoulliHomMeasure ℤ fairCoinParam
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_zero]
    exact (measure_mono (Set.subset_univ _)).trans (by simp [μ])
  | succ n ih =>
    let W := Finset.Icc s (s + (n : ℤ) * (bhsLen P k : ℤ))
    let A : ℤ → ℕ → Set (ℤ → Bool) := fun u c ↦
      {y : ℤ → Bool | bhsStepSeq P k y s n = some u ∧ bhsBadCount P k y s n = c}
    let G : ℤ → Set (ℤ → Bool) := fun u ↦
      {y : ℤ → Bool | bhsNextMarkAfter P k y u ≠ none ∧ bhsValidTail P k y u}
    let B : ℤ → Set (ℤ → Bool) := fun u ↦
      {y : ℤ → Bool | bhsNextMarkAfter P k y u ≠ none ∧ ¬ bhsValidTail P k y u}
    have hdecomp : ∀ d ∈ Finset.range (n + 2),
        μ {y : ℤ → Bool | bhsStepSeq P k y s (n + 1) ≠ none ∧ bhsBadCount P k y s (n + 1) = d} ≤
          (if d < n + 1 then ∑ u ∈ W, μ (A u d ∩ G u) else 0) +
          (if 0 < d then ∑ u ∈ W, μ (A u (d - 1) ∩ B u) else 0) := by
      intro d _
      have hsub : {y : ℤ → Bool |
          bhsStepSeq P k y s (n + 1) ≠ none ∧ bhsBadCount P k y s (n + 1) = d} ⊆
          (if d < n + 1 then ⋃ u ∈ W, (A u d ∩ G u) else ∅) ∪
          (if 0 < d then ⋃ u ∈ W, (A u (d - 1) ∩ B u) else ∅) := by
        intro y ⟨hne, hcnt⟩
        cases hsn : bhsStepSeq P k y s n with
        | none => simp [bhsStepSeq_succ, hsn] at hne
        | some u =>
          have hbd := bhsStepSeq_bounds hsn
          have huW : u ∈ W := Finset.mem_Icc.mpr ⟨by omega, hbd.2⟩
          rw [bhsStepSeq_succ, hsn, Option.bind_some] at hne
          rw [bhsBadCount_succ_of_some P k y s u n hsn] at hcnt
          have hle := bhsBadCount_le P k y s n
          by_cases hv : bhsValidTail P k y u
          · simp only [hv, not_true_eq_false, ite_false, add_zero] at hcnt
            left
            have hdlt : d < n + 1 := by omega
            simp only [hdlt, ite_true, Set.mem_iUnion]
            exact ⟨u, huW, ⟨hsn, hcnt⟩, hne, hv⟩
          · simp only [hv, not_false_eq_true, ite_true] at hcnt
            right
            have hdpos : 0 < d := by omega
            simp only [hdpos, ite_true, Set.mem_iUnion]
            exact ⟨u, huW, ⟨hsn, by omega⟩, hne, hv⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · split_ifs
        · exact measure_biUnion_finset_le W _
        · simp
      · split_ifs
        · exact measure_biUnion_finset_le W _
        · simp
    have hindG : ∀ u ∈ W, ∀ c : ℕ, μ (A u c ∩ G u) = μ (A u c) * μ (G u) := by
      intro u _ c
      have hdisj : Disjoint (Finset.Ioc s u) (Finset.Ioc u (u + (bhsLen P k : ℤ))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Ioc] at hx1 hx2; omega
      refine fairBernoulli_inter_eq_mul_of_disjoint hdisj
        (fun _ _ hy ↦ bhsStepSeq_and_badCount_congr_Ioc P k n hy)
        (fun _ _ hy ↦ ?_)
      have hcap := bhsBegCap_le_bhsLen_aux P k
      have hy_cap : ∀ x ∈ Finset.Ioc u (u + (bhsBegCap P k : ℤ)), _ := fun x hx ↦
        hy x (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hx).1, by
          have := (Finset.mem_Ioc.mp hx).2; omega⟩)
      simp only [G, Set.mem_ofPred_eq, bhsNextMarkAfter_congr_Ioc P k hy,
        bhsValidTail_congr_Ioc P k hy_cap]
    have hindB : ∀ u ∈ W, ∀ c : ℕ, μ (A u c ∩ B u) = μ (A u c) * μ (B u) := by
      intro u _ c
      have hdisj : Disjoint (Finset.Ioc s u) (Finset.Ioc u (u + (bhsLen P k : ℤ))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Ioc] at hx1 hx2; omega
      refine fairBernoulli_inter_eq_mul_of_disjoint hdisj
        (fun _ _ hy ↦ bhsStepSeq_and_badCount_congr_Ioc P k n hy)
        (fun _ _ hy ↦ ?_)
      have hcap := bhsBegCap_le_bhsLen_aux P k
      have hy_cap : ∀ x ∈ Finset.Ioc u (u + (bhsBegCap P k : ℤ)), _ := fun x hx ↦
        hy x (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hx).1, by
          have := (Finset.mem_Ioc.mp hx).2; omega⟩)
      simp only [B, Set.mem_ofPred_eq, bhsNextMarkAfter_congr_Ioc P k hy,
        bhsValidTail_congr_Ioc P k hy_cap]
    have hGB_le : ∀ u : ℤ, μ (G u) + 2 * μ (B u) ≤ ENNReal.ofReal (9 / 8) := by
      intro u
      have hdisj : Disjoint (G u) (B u) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      have hmeasB : MeasurableSet (B u) :=
        measurableSet_of_finset_dep (Finset.Ioc u (u + (bhsLen P k : ℤ))) fun _ _ hy ↦ by
          have hcap := bhsBegCap_le_bhsLen_aux P k
          simp only [B, Set.mem_ofPred_eq, bhsNextMarkAfter_congr_Ioc P k hy,
            bhsValidTail_congr_Ioc P k fun x hx ↦ hy x (Finset.mem_Ioc.mpr
              ⟨(Finset.mem_Ioc.mp hx).1, by have := (Finset.mem_Ioc.mp hx).2; omega⟩)]
      have hsum1 : μ (G u) + μ (B u) ≤ 1 := by
        rw [← measure_union hdisj hmeasB]
        exact (measure_mono (Set.subset_univ _)).trans (by simp [μ])
      have hB_le : μ (B u) ≤ ENNReal.ofReal (1 / 8) :=
        (measure_mono (show B u ⊆ {y | ¬ bhsValidTail P k y u} from fun _ hy ↦ hy.2)).trans (hih u)
      calc μ (G u) + 2 * μ (B u) = (μ (G u) + μ (B u)) + μ (B u) := by rw [two_mul, ← add_assoc]
        _ ≤ 1 + ENNReal.ofReal (1 / 8) := add_le_add hsum1 hB_le
        _ = ENNReal.ofReal (9 / 8) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hpart_A : ∀ c ∈ Finset.range (n + 1),
        ∑ u ∈ W, μ (A u c) =
          μ {y : ℤ → Bool | bhsStepSeq P k y s n ≠ none ∧ bhsBadCount P k y s n = c} := by
      intro c _
      have hdisj_u : (W : Set ℤ).PairwiseDisjoint fun u ↦ A u c := by
        intro u₁ _ u₂ _ hne
        rw [Function.onFun, Set.disjoint_left]; intro y h1 h2
        exact hne (Option.some.inj (h1.1.symm.trans h2.1))
      have hmeas_u : ∀ u ∈ W, MeasurableSet (A u c) := fun u _ ↦
        measurableSet_of_finset_dep (Finset.Ioc s u) fun _ _ hy ↦
          bhsStepSeq_and_badCount_congr_Ioc P k n hy
      rw [← measure_biUnion_finset hdisj_u hmeas_u]
      congr 1; ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
      constructor
      · rintro ⟨u, _, h1, h2⟩; exact ⟨by simp [h1], h2⟩
      · rintro ⟨hne, hcnt⟩
        cases hsn : bhsStepSeq P k y s n with
        | none => exact (hne hsn).elim
        | some u =>
          have hbd := bhsStepSeq_bounds hsn
          exact ⟨u, Finset.mem_Icc.mpr ⟨by omega, hbd.2⟩, rfl, hcnt⟩
    have hsplit_sum :
        ∑ d ∈ Finset.range (n + 2), (2 : ℝ≥0∞) ^ d *
          ((if d < n + 1 then ∑ u ∈ W, μ (A u d ∩ G u) else 0) +
           (if 0 < d then ∑ u ∈ W, μ (A u (d - 1) ∩ B u) else 0)) =
        ∑ c ∈ Finset.range (n + 1), (2 : ℝ≥0∞) ^ c *
          ∑ u ∈ W, μ (A u c) * (μ (G u) + 2 * μ (B u)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ d ∈ Finset.range (n + 2),
          (2 : ℝ≥0∞) ^ d * (if d < n + 1 then ∑ u ∈ W, μ (A u d ∩ G u) else 0) =
          ∑ c ∈ Finset.range (n + 1), (2 : ℝ≥0∞) ^ c * ∑ u ∈ W, μ (A u c) * μ (G u) := by
        rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ite_false, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        simp only [Finset.mem_range.mp hc, ite_true]
        congr 1; exact Finset.sum_congr rfl fun u hu ↦ hindG u hu c
      have h2 : ∑ d ∈ Finset.range (n + 2),
          (2 : ℝ≥0∞) ^ d * (if 0 < d then ∑ u ∈ W, μ (A u (d - 1) ∩ B u) else 0) =
          ∑ c ∈ Finset.range (n + 1), (2 : ℝ≥0∞) ^ c * ∑ u ∈ W, μ (A u c) * (2 * μ (B u)) := by
        rw [Finset.sum_range_succ']
        simp only [lt_self_iff_false, ite_false, mul_zero, add_zero, Nat.succ_pos, ite_true,
          Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [pow_succ, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [hindB u hu c]; ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
    calc ∑ d ∈ Finset.range (n + 2), (2 : ℝ≥0∞) ^ d *
          μ {y : ℤ → Bool | bhsStepSeq P k y s (n + 1) ≠ none ∧ bhsBadCount P k y s (n + 1) = d}
        ≤ ∑ d ∈ Finset.range (n + 2), (2 : ℝ≥0∞) ^ d *
            ((if d < n + 1 then ∑ u ∈ W, μ (A u d ∩ G u) else 0) +
             (if 0 < d then ∑ u ∈ W, μ (A u (d - 1) ∩ B u) else 0)) :=
          Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left (hdecomp d hd) zero_le
      _ = ∑ c ∈ Finset.range (n + 1), (2 : ℝ≥0∞) ^ c *
            ∑ u ∈ W, μ (A u c) * (μ (G u) + 2 * μ (B u)) := hsplit_sum
      _ ≤ ∑ c ∈ Finset.range (n + 1), (2 : ℝ≥0∞) ^ c *
            ∑ u ∈ W, μ (A u c) * ENNReal.ofReal (9 / 8) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hGB_le u) zero_le) zero_le
      _ = ENNReal.ofReal (9 / 8) * ∑ c ∈ Finset.range (n + 1), (2 : ℝ≥0∞) ^ c *
            μ {y : ℤ → Bool | bhsStepSeq P k y s n ≠ none ∧ bhsBadCount P k y s n = c} := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [← Finset.sum_mul, hpart_A c hc]; ring
      _ ≤ ENNReal.ofReal (9 / 8) * (ENNReal.ofReal (9 / 8)) ^ n :=
          mul_le_mul_of_nonneg_left ih zero_le
      _ = (ENNReal.ofReal (9 / 8)) ^ (n + 1) := by rw [pow_succ']

/-- Inductive upper bound `μY {y | ¬ bhsValidTail P k y s} ≤ 2^{-(k + 3)}` for every `32 ≤ P`,
level `k : ℕ`, and starting site `s : ℤ`. -/
theorem bhsValidTail_fail_le {P : ℕ} (hP : 32 ≤ P) (k : ℕ) (s : ℤ) :
    bernoulliHomMeasure ℤ fairCoinParam {y : ℤ → Bool | ¬ bhsValidTail P k y s} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(k + 3 : ℤ))) := by
  induction k generalizing s with
  | zero =>
    have hempty : {y : ℤ → Bool | ¬ bhsValidTail P 0 y s} = ∅ := by ext y; simp
    rw [hempty, measure_empty]; exact zero_le
  | succ k ih =>
    set μ := bernoulliHomMeasure ℤ fairCoinParam
    set q := bhsQCount P (k + 1)
    let E₁ : Set (ℤ → Bool) := {y | bhsStepSeq P k y s (2 * q) = none}
    let E₂ : Set (ℤ → Bool) :=
      ⋃ u ∈ Finset.Ioc s (s + (bhsBegCap P (k + 1) : ℤ)), {y | bhsMark P (k + 1) y u}
    let E₃ : Set (ℤ → Bool) :=
      {y | bhsStepSeq P k y s (2 * q) ≠ none ∧ q ≤ bhsBadCount P k y s (2 * q)}
    have hcover : {y : ℤ → Bool | ¬ bhsValidTail P (k + 1) y s} ⊆ E₁ ∪ E₂ ∪ E₃ := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      cases he : bhsStepSeq P k y s (2 * q) with
      | none => exact Or.inl (Or.inl he)
      | some e =>
        by_cases hmark : ∃ u ∈ Finset.Ioc s e, bhsMarkAfter P (k + 1) s y u
        · obtain ⟨u, hu, hma⟩ := hmark
          have hbd := bhsStepSeq_bounds he
          refine Or.inl (Or.inr ?_)
          simp only [E₂, Set.mem_iUnion, Set.mem_ofPred_eq]
          refine ⟨u, Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hu).1, ?_⟩,
            bhsMark_of_bhsMarkAfter hma⟩
          rw [bhsBegCap_succ]; push_cast at hbd ⊢
          have := (Finset.mem_Ioc.mp hu).2; linarith
        · push Not at hmark
          right
          refine ⟨by simp [he], ?_⟩
          by_contra hlt; push Not at hlt
          refine hy ((bhsValidTail_succ P k y s).mpr ⟨e, he, hmark, ?_⟩)
          classical
          set good := (Finset.range (2 * bhsQCount P (k + 1))).filter (fun i ↦
            match bhsStepSeq P k y s i with
            | some si => bhsValidTail P k y si
            | none => False) with hgood_def
          have hgood_bad : good.card + bhsBadCount P k y s (2 * q) = 2 * q := by
            unfold bhsBadCount
            have hdisj : Disjoint good
                ((Finset.range (2 * q)).filter fun i ↦ bhsBadPred P k y s i = true) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              rw [hgood_def, Finset.mem_filter] at h1
              rw [Finset.mem_filter] at h2
              have h2' := (bhsBadPred_eq_true_iff P k y s i).mp h2.2
              cases hsi : bhsStepSeq P k y s i with
              | none => simp [hsi] at h1
              | some si => simp only [hsi] at h1 h2'; exact h2' h1.2
            rw [← Finset.card_union_of_disjoint hdisj]
            have hunion : good ∪
                ((Finset.range (2 * q)).filter fun i ↦ bhsBadPred P k y s i = true) =
                  Finset.range (2 * q) := by
              ext i; rw [hgood_def]
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
              refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
              obtain ⟨si, hsi, _⟩ := bhsStepSeq_mono_of_some (i := i) hi.le he
              rw [bhsBadPred_eq_true_iff, hsi]; dsimp only
              by_cases hv : bhsValidTail P k y si
              · exact Or.inl ⟨hi, hv⟩
              · exact Or.inr ⟨hi, hv⟩
            rw [hunion, Finset.card_range]
          dsimp only [q] at hgood_bad hlt
          have hle : bhsQCount P (k + 1) ≤ good.card := by omega
          refine hle.trans_eq (congrArg Finset.card ?_)
          ext i; simp only [hgood_def, Finset.mem_filter]; rfl
    have hE₁ : μ E₁ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k + 5 : ℤ))) := by
      refine (bhsStepSeq_none_bound P k s (2 * q)).trans ?_
      cases k with
      | zero =>
        have hempty : {y : ℤ → Bool | bhsNextMarkAfter P 0 y 0 = none} = ∅ := by ext y; simp
        rw [hempty, measure_empty, mul_zero]; exact zero_le
      | succ m =>
        have hgap := fairBernoulli_bhsNextMarkAfter_eq_none_le_half P m 0
        have hqR : ((2 * bhsQCount P (m + 2) : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal (2 * bhsQCount P (m + 2) : ℝ) := by
          rw [show (2 * bhsQCount P (m + 2) : ℝ) = ((2 * bhsQCount P (m + 2) : ℕ) : ℝ) by
            push_cast; rfl, ENNReal.ofReal_natCast]
        calc ((2 * bhsQCount P (m + 2) : ℕ) : ℝ≥0∞) *
              μ {y : ℤ → Bool | bhsNextMarkAfter P (m + 1) y 0 = none}
            ≤ ENNReal.ofReal (2 * bhsQCount P (m + 2) : ℝ) *
                ENNReal.ofReal ((1 - bhsMarkProb P (m + 1)) ^
                  ((bhsLen P (m + 1) / 2) / (bhsRunLen P (m + 1) + 2))) := by
              rw [hqR]; exact mul_le_mul_of_nonneg_left hgap zero_le
          _ = ENNReal.ofReal ((2 * bhsQCount P (m + 2) : ℝ) *
                (1 - bhsMarkProb P (m + 1)) ^
                  ((bhsLen P (m + 1) / 2) / (bhsRunLen P (m + 1) + 2))) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(m + 6 : ℤ))) :=
              ENNReal.ofReal_le_ofReal (bhsGapFail_le (by omega) m)
          _ = ENNReal.ofReal ((2 : ℝ) ^ (-(↑(m + 1) + 5 : ℤ))) := by
              rw [show -(m + 6 : ℤ) = -(↑(m + 1) + 5 : ℤ) by push_cast; omega]
    have hE₂ : μ E₂ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k + 6 : ℤ))) := by
      calc μ E₂ ≤ ∑ u ∈ Finset.Ioc s (s + (bhsBegCap P (k + 1) : ℤ)),
            μ {y | bhsMark P (k + 1) y u} := measure_biUnion_finset_le _ _
        _ = ∑ _u ∈ Finset.Ioc s (s + (bhsBegCap P (k + 1) : ℤ)),
            ENNReal.ofReal (bhsMarkProb P (k + 1)) :=
            Finset.sum_congr rfl fun u _ ↦ fairBernoulli_bhsMark P k u
        _ = (bhsBegCap P (k + 1) : ℝ≥0∞) * ENNReal.ofReal (bhsMarkProb P (k + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ioc]
            congr 1; exact_mod_cast (by omega : (s + (bhsBegCap P (k + 1) : ℤ) - s).toNat =
              bhsBegCap P (k + 1))
        _ = ENNReal.ofReal ((bhsBegCap P (k + 1) : ℝ) * bhsMarkProb P (k + 1)) := by
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k + 6 : ℤ))) :=
            ENNReal.ofReal_le_ofReal (bhsBegCap_mul_bhsMarkProb_le P k)
    have hE₃ : μ E₃ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k + 6 : ℤ))) := by
      have hih8 : ∀ t : ℤ, μ {y | ¬ bhsValidTail P k y t} ≤ ENNReal.ofReal (1 / 8) := fun t ↦
        (ih t).trans (ENNReal.ofReal_le_ofReal (by
          rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℤ)) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)))
      have hmom := bhsExpMoment_bound s hih8 (2 * q)
      have hsub₃ : E₃ ⊆ ⋃ c ∈ (Finset.range (2 * q + 1)).filter (q ≤ ·),
          {y : ℤ → Bool | bhsStepSeq P k y s (2 * q) ≠ none ∧ bhsBadCount P k y s (2 * q) = c} := by
        intro y ⟨hne, hq_le⟩
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨bhsBadCount P k y s (2 * q),
          ⟨Nat.lt_succ_of_le (bhsBadCount_le P k y s (2 * q)), hq_le⟩, hne, rfl⟩
      have hmarkov : (2 : ℝ≥0∞) ^ q * μ E₃ ≤ (ENNReal.ofReal (9 / 8)) ^ (2 * q) := by
        calc (2 : ℝ≥0∞) ^ q * μ E₃
            ≤ (2 : ℝ≥0∞) ^ q * ∑ c ∈ (Finset.range (2 * q + 1)).filter (q ≤ ·),
                μ {y : ℤ → Bool |
                  bhsStepSeq P k y s (2 * q) ≠ none ∧ bhsBadCount P k y s (2 * q) = c} :=
              mul_le_mul_of_nonneg_left
                ((measure_mono hsub₃).trans (measure_biUnion_finset_le _ _)) zero_le
          _ = ∑ c ∈ (Finset.range (2 * q + 1)).filter (q ≤ ·), (2 : ℝ≥0∞) ^ q *
                μ {y : ℤ → Bool |
                  bhsStepSeq P k y s (2 * q) ≠ none ∧ bhsBadCount P k y s (2 * q) = c} := by
              rw [Finset.mul_sum]
          _ ≤ ∑ c ∈ (Finset.range (2 * q + 1)).filter (q ≤ ·), (2 : ℝ≥0∞) ^ c *
                μ {y : ℤ → Bool |
                  bhsStepSeq P k y s (2 * q) ≠ none ∧ bhsBadCount P k y s (2 * q) = c} :=
              Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hc).2) zero_le
          _ ≤ ∑ c ∈ Finset.range (2 * q + 1), (2 : ℝ≥0∞) ^ c *
                μ {y : ℤ → Bool |
                  bhsStepSeq P k y s (2 * q) ≠ none ∧ bhsBadCount P k y s (2 * q) = c} :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ (ENNReal.ofReal (9 / 8)) ^ (2 * q) := hmom
      have hmul_inv : μ E₃ ≤ ENNReal.ofReal ((81 / 128 : ℝ) ^ q) := by
        have h2ne0 : (2 : ℝ≥0∞) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
        have h2netop : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
        calc μ E₃ = ((2 : ℝ≥0∞) ^ q)⁻¹ * ((2 : ℝ≥0∞) ^ q * μ E₃) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2netop, one_mul]
          _ ≤ ((2 : ℝ≥0∞) ^ q)⁻¹ * (ENNReal.ofReal (9 / 8)) ^ (2 * q) :=
              mul_le_mul_of_nonneg_left hmarkov zero_le
          _ = ENNReal.ofReal ((81 / 128 : ℝ) ^ q) := by
              rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 9 / 8),
                show (2 : ℝ≥0∞) ^ q = ENNReal.ofReal ((2 : ℝ) ^ q) by
                  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat],
                ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ q),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [pow_mul, ← inv_pow, ← mul_pow]; congr 1; norm_num
      refine hmul_inv.trans (ENNReal.ofReal_le_ofReal ?_)
      calc (81 / 128 : ℝ) ^ q ≤ (Real.exp (-1 / 4 : ℝ)) ^ q :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]) q
        _ = Real.exp (-(q : ℝ) / 4) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(k + 6 : ℤ)) := bhsBinomFail_le (by omega) k
    calc μ {y : ℤ → Bool | ¬ bhsValidTail P (k + 1) y s}
        ≤ μ (E₁ ∪ E₂ ∪ E₃) := measure_mono hcover
      _ ≤ μ E₁ + μ E₂ + μ E₃ :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k + 5 : ℤ))) +
            ENNReal.ofReal ((2 : ℝ) ^ (-(k + 6 : ℤ))) +
            ENNReal.ofReal ((2 : ℝ) ^ (-(k + 6 : ℤ))) :=
          add_le_add (add_le_add hE₁ hE₂) hE₃
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(↑(k + 1) + 3 : ℤ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have h5 : -(k + 5 : ℤ) = -(k + 6 : ℤ) + 1 := by omega
          have h4 : -(↑(k + 1) + 3 : ℤ) = -(k + 6 : ℤ) + 2 := by push_cast; omega
          rw [h5, h4, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
          norm_num; ring

/-! ### Block Decomposition and Nesting Summability Theorems -/

private lemma tsum_ne_top_of_eventually_le_ofReal {f : ℕ → ℝ≥0∞} {g : ℕ → ℝ} (K : ℕ)
    (hfin : ∀ k < K, f k ≠ ⊤) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g)
    (hle : ∀ k, K ≤ k → f k ≤ ENNReal.ofReal (g k)) : (∑' k : ℕ, f k) ≠ ⊤ := by
  let g' : ℕ → ℝ := fun k ↦ if k < K then (f k).toReal else g k
  have hg'0 : ∀ k, 0 ≤ g' k := fun k ↦ by
    dsimp only [g']; split_ifs
    · exact ENNReal.toReal_nonneg
    · exact hg0 k
  have hg'_sum : Summable g' := by
    rw [← summable_nat_add_iff K]
    have heq : (fun n : ℕ ↦ g' (n + K)) = fun n : ℕ ↦ g (n + K) := by
      ext n; dsimp only [g']; simp [show ¬ (n + K < K) by omega]
    rw [heq]
    exact (summable_nat_add_iff K).mpr hg
  have hbound : ∀ k, f k ≤ ENNReal.ofReal (g' k) := fun k ↦ by
    dsimp only [g']; split_ifs with hk
    · rw [ENNReal.ofReal_toReal (hfin k hk)]
    · exact hle k (by omega)
  have htsum : ∑' k : ℕ, f k ≤ ENNReal.ofReal (∑' k : ℕ, g' k) :=
    (tsum_le_tsum hbound).trans_eq (ENNReal.ofReal_tsum_of_nonneg hg'0 hg'_sum).symm
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum

private lemma fairBernoulli_bad_mark_in_Icc_le {P : ℕ} (hP : 32 ≤ P) (k : ℕ) :
    bernoulliHomMeasure ℤ fairCoinParam
      {y : ℤ → Bool | ∃ s ∈ Finset.Icc (-(bhsLen P (k + 1) : ℤ)) (-1),
        bhsMark P (k + 1) y s ∧ ¬ bhsValidTail P (k + 1) y s} ≤
      ENNReal.ofReal ((bhsLen P (k + 1) : ℝ) * bhsMarkProb P (k + 1) *
        (2 : ℝ) ^ (-(k + 3 : ℤ))) := by
  set μ := bernoulliHomMeasure ℤ fairCoinParam
  set L := bhsLen P (k + 1)
  have heq : {y : ℤ → Bool | ∃ s ∈ Finset.Icc (-(L : ℤ)) (-1),
      bhsMark P (k + 1) y s ∧ ¬ bhsValidTail P (k + 1) y s} =
      ⋃ s ∈ Finset.Icc (-(L : ℤ)) (-1),
        ({y : ℤ → Bool | bhsMark P (k + 1) y s} ∩
          {y : ℤ → Bool | ¬ bhsValidTail P (k + 1) y s}) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨s, hs, h1, h2⟩ ↦ ⟨s, hs, h1, h2⟩, fun ⟨s, hs, h1, h2⟩ ↦ ⟨s, hs, h1, h2⟩⟩
  rw [heq]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ s ∈ Finset.Icc (-(L : ℤ)) (-1),
      μ ({y : ℤ → Bool | bhsMark P (k + 1) y s} ∩
          {y : ℤ → Bool | ¬ bhsValidTail P (k + 1) y s}) ≤
        ENNReal.ofReal (bhsMarkProb P (k + 1) * (2 : ℝ) ^ (-(k + 3 : ℤ))) := by
    intro s _
    have hdisj : Disjoint (Finset.Icc (s - (bhsRunLen P (k + 1) : ℤ)) s)
        (Finset.Ioc s (s + (bhsBegCap P (k + 1) : ℤ))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1; rw [Finset.mem_Ioc] at hx2; omega
    rw [fairBernoulli_inter_eq_mul_of_disjoint hdisj
      (fun _ _ hy ↦ bhsMark_congr_Icc P (k + 1) hy)
      (fun _ _ hy ↦ not_congr (bhsValidTail_congr_Ioc P (k + 1) hy)),
      fairBernoulli_bhsMark P k s]
    have hfail : μ {y : ℤ → Bool | ¬ bhsValidTail P (k + 1) y s} ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(k + 3 : ℤ))) :=
      (bhsValidTail_fail_le hP (k + 1) s).trans (ENNReal.ofReal_le_ofReal
        (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)))
    calc ENNReal.ofReal (bhsMarkProb P (k + 1)) * μ {y | ¬ bhsValidTail P (k + 1) y s}
        ≤ ENNReal.ofReal (bhsMarkProb P (k + 1)) * ENNReal.ofReal ((2 : ℝ) ^ (-(k + 3 : ℤ))) :=
          mul_le_mul_of_nonneg_left hfail zero_le
      _ = ENNReal.ofReal (bhsMarkProb P (k + 1) * (2 : ℝ) ^ (-(k + 3 : ℤ))) :=
          (ENNReal.ofReal_mul (bhsMarkProb_nonneg P (k + 1))).symm
  calc ∑ s ∈ Finset.Icc (-(L : ℤ)) (-1),
        μ ({y | bhsMark P (k + 1) y s} ∩ {y | ¬ bhsValidTail P (k + 1) y s})
      ≤ ∑ _s ∈ Finset.Icc (-(L : ℤ)) (-1),
          ENNReal.ofReal (bhsMarkProb P (k + 1) * (2 : ℝ) ^ (-(k + 3 : ℤ))) :=
        Finset.sum_le_sum hterm
    _ = (L : ℝ≥0∞) * ENNReal.ofReal (bhsMarkProb P (k + 1) * (2 : ℝ) ^ (-(k + 3 : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
        congr 1; exact_mod_cast (by omega : (-1 + 1 - -(L : ℤ)).toNat = L)
    _ = ENNReal.ofReal ((L : ℝ) * bhsMarkProb P (k + 1) * (2 : ℝ) ^ (-(k + 3 : ℤ))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L), mul_assoc]

private lemma summable_two_zpow_shift (c : ℤ) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ) - c)) := by
  have hgeom : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ (-c)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  refine hgeom.congr fun k ↦ ?_
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg (2 : ℝ) (k : ℤ), zpow_natCast,
    one_div, inv_pow]

/-- For every `32 ≤ P` and horizon `N : ℕ`, the failure probabilities of the level-`k` block
covering `[-N, N]` are summable under the fair Bernoulli product measure. -/
theorem tsum_not_bhsO_lt_ne_top {P : ℕ} (hP : 32 ≤ P) (N : ℕ) :
    ∑' k : ℕ, bernoulliHomMeasure ℤ fairCoinParam
      {y : ℤ → Bool | ¬ ((bhsO P k y).Nonempty ∧
        (∀ t ∈ bhsO P k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ bhsR P k y)} ≠ ⊤ := by
  set μ := bernoulliHomMeasure ℤ fairCoinParam
  let K : ℕ := 2 * N + 4
  let g : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (-(k + 6 : ℤ)) +
    (2 * N + 2 : ℝ) * (2 : ℝ) ^ (-(k + 6 : ℤ)) +
    (bhsLen P (k + 1) : ℝ) * bhsMarkProb P (k + 1) * (2 : ℝ) ^ (-(k + 3 : ℤ))
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ by
    dsimp only [g]; have := bhsMarkProb_nonneg P (k + 1); positivity
  have hg_sum : Summable g := by
    have h1 : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 6 : ℤ))) :=
      (summable_two_zpow_shift 6).congr fun k ↦ by congr 1; omega
    exact (h1.add (h1.mul_left _)).add (summable_bhsLen_mul_markProb_mul_two_pow hP)
  refine tsum_ne_top_of_eventually_le_ofReal K
    (fun k _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans (by simp [μ])))
    hg0 hg_sum fun k hk ↦ ?_
  set L := bhsLen P (k + 1)
  set Q := bhsBegCap P (k + 1)
  have hQ4 : 4 * Q ≤ L := four_mul_bhsBegCap_le_bhsLen P k
  have hN4 : 4 * (2 * N + 1) ≤ L := by
    have hpow : 4 * (2 * N + 1) ≤ 2 ^ (k + 1) := by
      have hlin : 2 * N + 1 ≤ 2 ^ (2 * N + 2) := by
        have := Nat.lt_two_pow_self (n := 2 * N + 1)
        have h2 : 2 ^ (2 * N + 1) ≤ 2 ^ (2 * N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc 4 * (2 * N + 1) ≤ 4 * 2 ^ (2 * N + 2) := Nat.mul_le_mul_left 4 hlin
        _ = 2 ^ (2 * N + 4) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hpow.trans (two_pow_le_bhsLen P (k + 1))
  have hfit : 2 * N + Q + 1 ≤ L - L / 2 := by omega
  let E₁ : Set (ℤ → Bool) :=
    {y | ∀ u ∈ Finset.Ioc (-(L : ℤ) + (N : ℤ)) (-(L : ℤ) + (N : ℤ) + ((L / 2 : ℕ) : ℤ)),
      ¬ bhsMarkAfter P (k + 1) (-(L : ℤ) + (N : ℤ)) y u}
  let E₂ : Set (ℤ → Bool) :=
    ⋃ u ∈ Finset.Icc (-(Q : ℤ) - (N : ℤ)) (N : ℤ), {y | bhsMark P (k + 1) y u}
  let E₃ : Set (ℤ → Bool) :=
    {y | ∃ s ∈ Finset.Icc (-(L : ℤ)) (-1),
      bhsMark P (k + 1) y s ∧ ¬ bhsValidTail P (k + 1) y s}
  have hcover : {y : ℤ → Bool | ¬ ((bhsO P k y).Nonempty ∧
      (∀ t ∈ bhsO P k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ bhsR P k y)} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro y hy
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    simp only [E₁, Set.mem_ofPred_eq, not_forall, not_not] at h1
    obtain ⟨s₀, hs₀_mem, hs₀_ma⟩ := h1
    rw [Finset.mem_Ioc] at hs₀_mem
    have hs₀_mark : bhsMark P (k + 1) y s₀ := bhsMark_of_bhsMarkAfter hs₀_ma
    simp only [E₂, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at h2
    simp only [E₃, Set.mem_ofPred_eq, not_exists, not_and, not_not] at h3
    have hs₀_le : s₀ ≤ -(Q : ℤ) - (N : ℤ) - 1 := by omega
    have hnonempty_marks : ((Finset.Icc (-(L : ℤ)) (-1)).filter
        fun u ↦ bhsMark P (k + 1) y u).Nonempty :=
      ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hs₀_mark⟩⟩
    set s := ((Finset.Icc (-(L : ℤ)) (-1)).filter fun u ↦ bhsMark P (k + 1) y u).max'
      hnonempty_marks
    have hs_mem := Finset.mem_filter.mp (Finset.max'_mem _ hnonempty_marks)
    have hs_Icc := Finset.mem_Icc.mp hs_mem.1
    have hs_mark : bhsMark P (k + 1) y s := hs_mem.2
    have hs₀_le_s : s₀ ≤ s := Finset.le_max' _ s₀
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hs₀_mark⟩)
    have hlast : bhsLastMark P (k + 1) y 0 = some s := by
      rw [bhsLastMark_eq_some_iff]
      refine ⟨by omega, by omega, hs_mark, fun u hu humark ↦ ?_⟩
      rw [Finset.mem_Ioo] at hu
      have hle_s : u ≤ s := Finset.le_max' _ u
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, humark⟩)
      omega
    have hs_le_mid : s ≤ -(Q : ℤ) - (N : ℤ) - 1 := by
      by_contra hgt; push Not at hgt
      exact h2 s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hs_mark
    have hvt : bhsValidTail P (k + 1) y s := h3 s hs_mem.1 hs_mark
    have hbeg : bhsHasValidBeginning P (k + 1) y s := bhsHasValidBeginning_iff.mpr ⟨hs_mark, hvt⟩
    have hbe_bd := bhsBegEnd_bounds hvt
    have hbe_lt_negN : bhsBegEnd P (k + 1) y s < -(N : ℤ) := by omega
    have hbe_lt0 : bhsBegEnd P (k + 1) y s < 0 := by omega
    have hO : bhsO P k y = Finset.Ioc s (bhsBegEnd P (k + 1) y s) := by
      rw [bhsO_def, hlast]; simp only [hbeg, hbe_lt0, and_self, ite_true]
    have hR : bhsR P k y = bhsBlockEnd P (k + 1) y s := by
      rw [bhsR_def, hlast]; simp only [hbeg, hbe_lt0, and_self, ite_true]
    have hN_le_R : (N : ℤ) ≤ bhsBlockEnd P (k + 1) y s := by
      rw [bhsBlockEnd_def]
      cases hnext : bhsNextMarkAfter P (k + 1) y s with
      | none => simp only [Option.getD_none]; omega
      | some v =>
        simp only [Option.getD_some]
        have hv := (bhsNextMarkAfter_eq_some_iff P (k + 1) y s v).mp hnext
        have hv_mark : bhsMark P (k + 1) y v := bhsMark_of_bhsMarkAfter hv.2.2.1
        by_contra hlt; push Not at hlt
        by_cases hv0 : v < 0
        · exact ((bhsLastMark_eq_some_iff P (k + 1) y 0 s).mp hlast).2.2.2 v
            (Finset.mem_Ioo.mpr ⟨hv.1, hv0⟩) hv_mark
        · exact h2 v (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hv_mark
    exact hy ⟨by rw [hO]; exact ⟨bhsBegEnd P (k + 1) y s, Finset.mem_Ioc.mpr ⟨hbe_bd.1, le_rfl⟩⟩,
      fun t ht ↦ by rw [hO, Finset.mem_Ioc] at ht; omega,
      hR ▸ hN_le_R⟩
  have hE₁ : μ E₁ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k + 6 : ℤ))) := by
    refine (fairBernoulli_no_bhsMarkAfter_Ioc_le P k (-(L : ℤ) + (N : ℤ)) (L / 2)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have h1le : (1 : ℝ) ≤ (2 * bhsQCount P (k + 2) : ℝ) := by
      have := one_le_bhsQCount P (k + 2); exact_mod_cast (by omega : 1 ≤ 2 * bhsQCount P (k + 2))
    have hpow0 : 0 ≤ (1 - bhsMarkProb P (k + 1)) ^ ((L / 2) / (bhsRunLen P (k + 1) + 2)) :=
      pow_nonneg (sub_nonneg.mpr (bhsMarkProb_le_one P (k + 1))) _
    calc (1 - bhsMarkProb P (k + 1)) ^ ((L / 2) / (bhsRunLen P (k + 1) + 2))
        ≤ (2 * bhsQCount P (k + 2) : ℝ) *
            (1 - bhsMarkProb P (k + 1)) ^ ((L / 2) / (bhsRunLen P (k + 1) + 2)) :=
          le_mul_of_one_le_left hpow0 h1le
      _ ≤ (2 : ℝ) ^ (-(k + 6 : ℤ)) := bhsGapFail_le (by omega) k
  have hE₂ : μ E₂ ≤ ENNReal.ofReal ((2 * N + 2 : ℝ) * (2 : ℝ) ^ (-(k + 6 : ℤ))) := by
    calc μ E₂ ≤ ∑ u ∈ Finset.Icc (-(Q : ℤ) - (N : ℤ)) (N : ℤ), μ {y | bhsMark P (k + 1) y u} :=
          measure_biUnion_finset_le _ _
      _ = ∑ _u ∈ Finset.Icc (-(Q : ℤ) - (N : ℤ)) (N : ℤ),
            ENNReal.ofReal (bhsMarkProb P (k + 1)) :=
          Finset.sum_congr rfl fun u _ ↦ fairBernoulli_bhsMark P k u
      _ = ((Q + 2 * N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (bhsMarkProb P (k + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
          congr 1; exact_mod_cast (by omega : ((N : ℤ) + 1 - (-(Q : ℤ) - (N : ℤ))).toNat =
            Q + 2 * N + 1)
      _ = ENNReal.ofReal ((Q + 2 * N + 1 : ℝ) * bhsMarkProb P (k + 1)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; push_cast; rfl
      _ ≤ ENNReal.ofReal ((2 * N + 2 : ℝ) * (2 : ℝ) ^ (-(k + 6 : ℤ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast bhsBegCap_pos P (k + 1)
          calc (Q + 2 * N + 1 : ℝ) * bhsMarkProb P (k + 1)
              ≤ ((2 * N + 2 : ℝ) * (Q : ℝ)) * bhsMarkProb P (k + 1) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (bhsMarkProb_nonneg P (k + 1))
            _ = (2 * N + 2 : ℝ) * ((Q : ℝ) * bhsMarkProb P (k + 1)) := by ring
            _ ≤ (2 * N + 2 : ℝ) * (2 : ℝ) ^ (-(k + 6 : ℤ)) :=
                mul_le_mul_of_nonneg_left (bhsBegCap_mul_bhsMarkProb_le P k) (by positivity)
  have hE₃ : μ E₃ ≤ ENNReal.ofReal ((L : ℝ) * bhsMarkProb P (k + 1) * (2 : ℝ) ^ (-(k + 3 : ℤ))) :=
    fairBernoulli_bad_mark_in_Icc_le hP k
  calc μ {y : ℤ → Bool | ¬ ((bhsO P k y).Nonempty ∧
        (∀ t ∈ bhsO P k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ bhsR P k y)}
      ≤ μ (E₁ ∪ E₂ ∪ E₃) := measure_mono hcover
    _ ≤ μ E₁ + μ E₂ + μ E₃ :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k + 6 : ℤ))) +
          ENNReal.ofReal ((2 * N + 2 : ℝ) * (2 : ℝ) ^ (-(k + 6 : ℤ))) +
          ENNReal.ofReal ((L : ℝ) * bhsMarkProb P (k + 1) * (2 : ℝ) ^ (-(k + 3 : ℤ))) :=
        add_le_add (add_le_add hE₁ hE₂) hE₃
    _ = ENNReal.ofReal (g k) := by
        dsimp only [g]; have hp := bhsMarkProb_nonneg P (k + 1)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The BHS block hierarchy `(bhsO P, bhsC P, bhsR P)` satisfies all six clauses of
`HasBHSBlockDecomposition (bhsRuleS P)` for every `32 ≤ P`. -/
theorem hasBHSBlockDecomposition_bhsRule {P : ℕ} (hP : 32 ≤ P) :
    HasBHSBlockDecomposition (bhsRuleS P) (bhsO P) (bhsC P) (bhsR P) := by
  refine ⟨measurableSet_bhsO_eq P, measurableSet_bhsC_eq P, measurable_bhsR P,
    bhsO_max_spec (by omega), bhsO_causal_isolation P, fun N ↦ ?_⟩
  set μ := bernoulliHomMeasure ℤ fairCoinParam
  let E : ℕ → Set (ℤ → Bool) := fun k ↦
    {y : ℤ → Bool | (bhsO P k y).Nonempty ∧ (∀ t ∈ bhsO P k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ bhsR P k y}
  have hmeas : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_of_finset_dep
      (Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (bhsLen P (k + 1) : ℤ))
      fun y₁ y₂ hy ↦ by
        have hy_neg : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1), y₁ t = y₂ t :=
          fun t ht ↦ hy t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by
            have := (Finset.mem_Icc.mp ht).2; omega⟩)
        simp only [E, Set.mem_ofPred_eq, bhsO_congr_Icc P k hy_neg, bhsR_congr_Icc P k hy]
  have htsum : (∑' k : ℕ, μ (E k)ᶜ) ≠ ⊤ := tsum_not_bhsO_lt_ne_top hP N
  have hzero : Tendsto (fun k : ℕ ↦ μ (E k)ᶜ) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top htsum
  have heq : ∀ k, μ (E k) = 1 - μ (E k)ᶜ := fun k ↦ by
    have hcomp := prob_compl_eq_one_sub (μ := μ) (hmeas k)
    rw [hcomp, ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one (μ := μ))]
  change Tendsto (fun k : ℕ ↦ μ (E k)) atTop (𝓝 1)
  rw [funext heq]
  have hlim := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hzero
    (Or.inl ENNReal.one_ne_top)
  rwa [tsub_zero] at hlim

/-- Summability of the two-level nesting failure probabilities `μY {y | ¬ bhsNested P k y}` for
every `32 ≤ P`. -/
theorem tsum_not_bhsNested_ne_top {P : ℕ} (hP : 32 ≤ P) :
    ∑' k : ℕ, bernoulliHomMeasure ℤ fairCoinParam {y : ℤ → Bool | ¬ bhsNested P k y} ≠ ⊤ := by
  set μ := bernoulliHomMeasure ℤ fairCoinParam
  let F₀ : ℕ → Set (ℤ → Bool) := fun k ↦
    {y | ¬ ((bhsO P k y).Nonempty ∧ (∀ t ∈ bhsO P k y, t < -(0 : ℤ)) ∧ (0 : ℤ) ≤ bhsR P k y)}
  let F₁ : ℕ → Set (ℤ → Bool) := fun k ↦
    {y | ∀ u ∈ Finset.Ioc (-(bhsLen P (k + 2) : ℤ))
        (-(bhsLen P (k + 2) : ℤ) + ((bhsLen P (k + 2) / 2 : ℕ) : ℤ)),
      ¬ bhsMarkAfter P (k + 2) (-(bhsLen P (k + 2) : ℤ)) y u}
  let F₂ : ℕ → Set (ℤ → Bool) := fun k ↦
    ⋃ u ∈ Finset.Icc (-(bhsBegCap P (k + 2) : ℤ) - (bhsLen P (k + 1) : ℤ) + 1) (-1),
      {y | bhsMark P (k + 2) y u}
  let F₃ : ℕ → Set (ℤ → Bool) := fun k ↦
    {y | ∃ s ∈ Finset.Icc (-(bhsLen P (k + 2) : ℤ)) (-1),
      bhsMark P (k + 2) y s ∧ ¬ bhsValidTail P (k + 2) y s}
  have hcover : ∀ k, {y : ℤ → Bool | ¬ bhsNested P k y} ⊆ F₀ k ∪ F₁ k ∪ F₂ k ∪ F₃ k := by
    intro k y hy
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hnot
    simp only [F₀, Set.mem_ofPred_eq, not_not] at h0
    obtain ⟨hOne, _, _⟩ := h0
    set L₁ := bhsLen P (k + 1)
    set L₂ := bhsLen P (k + 2)
    set Q₂ := bhsBegCap P (k + 2)
    have hL₁Q₂ : L₁ ≤ Q₂ := bhsLen_le_bhsBegCap_succ P (k + 1)
    have hQ₂L₂ : 4 * Q₂ ≤ L₂ := four_mul_bhsBegCap_le_bhsLen P (k + 1)
    have hs₁_ex : ∃ s₁ : ℤ, bhsLastMark P (k + 1) y 0 = some s₁ ∧
        bhsHasValidBeginning P (k + 1) y s₁ ∧ bhsBegEnd P (k + 1) y s₁ < 0 := by
      rw [bhsO_def] at hOne
      cases hl : bhsLastMark P (k + 1) y 0 with
      | none => simp [hl] at hOne
      | some s₁ =>
        simp only [hl] at hOne
        split_ifs at hOne with hc
        · exact ⟨s₁, rfl, hc.1, hc.2⟩
        · simp at hOne
    obtain ⟨s₁, hs₁_last, hs₁_beg, hs₁_be_neg⟩ := hs₁_ex
    have hs₁_ge : -(L₁ : ℤ) ≤ s₁ := by
      have := ((bhsLastMark_eq_some_iff P (k + 1) y 0 s₁).mp hs₁_last).1; omega
    simp only [F₁, Set.mem_ofPred_eq, not_forall, not_not] at h1
    obtain ⟨s₀, hs₀_mem, hs₀_ma⟩ := h1
    rw [Finset.mem_Ioc] at hs₀_mem
    have hs₀_mark : bhsMark P (k + 2) y s₀ := bhsMark_of_bhsMarkAfter hs₀_ma
    simp only [F₂, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at h2
    simp only [F₃, Set.mem_ofPred_eq, not_exists, not_and, not_not] at h3
    have hQ₂pos : 0 < Q₂ := bhsBegCap_pos P (k + 2)
    have hL₁pos : 0 < L₁ := bhsLen_pos P (k + 1)
    have hs₀_le : s₀ ≤ -(Q₂ : ℤ) - (L₁ : ℤ) := by omega
    have hnonempty₂ : ((Finset.Icc (-(L₂ : ℤ)) (-1)).filter
        fun u ↦ bhsMark P (k + 2) y u).Nonempty :=
      ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hs₀_mark⟩⟩
    set s₂ := ((Finset.Icc (-(L₂ : ℤ)) (-1)).filter fun u ↦ bhsMark P (k + 2) y u).max' hnonempty₂
    have hs₂_mem := Finset.mem_filter.mp (Finset.max'_mem _ hnonempty₂)
    have hs₂_Icc := Finset.mem_Icc.mp hs₂_mem.1
    have hs₂_mark : bhsMark P (k + 2) y s₂ := hs₂_mem.2
    have hs₂_last : bhsLastMark P (k + 2) y 0 = some s₂ := by
      rw [bhsLastMark_eq_some_iff]
      refine ⟨by omega, by omega, hs₂_mark, fun u hu humark ↦ ?_⟩
      rw [Finset.mem_Ioo] at hu
      have hle_s₂ : u ≤ s₂ := Finset.le_max' _ u
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, humark⟩)
      omega
    have hs₂_le : s₂ ≤ -(Q₂ : ℤ) - (L₁ : ℤ) := by
      by_contra hgt; push Not at hgt
      exact h2 s₂ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hs₂_mark
    have hs₂_vt : bhsValidTail P (k + 2) y s₂ := h3 s₂ hs₂_mem.1 hs₂_mark
    have hs₂_be := (bhsBegEnd_bounds hs₂_vt).2
    exact hy (bhsNested_iff.mpr ⟨s₁, s₂, hs₁_last, hs₁_beg, hs₁_be_neg, hs₂_last,
      bhsHasValidBeginning_iff.mpr ⟨hs₂_mark, hs₂_vt⟩, by omega⟩)
  have hsum0 : (∑' k : ℕ, μ (F₀ k)) ≠ ⊤ := tsum_not_bhsO_lt_ne_top hP 0
  have hsum1 : (∑' k : ℕ, μ (F₁ k)) ≠ ⊤ := by
    have hpow_sum : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 7 : ℤ))) :=
      (summable_two_zpow_shift 7).congr fun k ↦ by congr 1; omega
    refine tsum_ne_top_of_eventually_le_ofReal 0 (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      (fun _ ↦ zpow_nonneg (by norm_num) _) hpow_sum fun k _ ↦ ?_
    refine (fairBernoulli_no_bhsMarkAfter_Ioc_le P (k + 1) (-(bhsLen P (k + 2) : ℤ))
      (bhsLen P (k + 2) / 2)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1le : (1 : ℝ) ≤ (2 * bhsQCount P (k + 3) : ℝ) := by
      have := one_le_bhsQCount P (k + 3); exact_mod_cast (by omega : 1 ≤ 2 * bhsQCount P (k + 3))
    have hpow0 : 0 ≤ (1 - bhsMarkProb P (k + 2)) ^
        ((bhsLen P (k + 2) / 2) / (bhsRunLen P (k + 2) + 2)) :=
      pow_nonneg (sub_nonneg.mpr (bhsMarkProb_le_one P (k + 2))) _
    calc (1 - bhsMarkProb P (k + 2)) ^ ((bhsLen P (k + 2) / 2) / (bhsRunLen P (k + 2) + 2))
        ≤ (2 * bhsQCount P (k + 3) : ℝ) *
            (1 - bhsMarkProb P (k + 2)) ^ ((bhsLen P (k + 2) / 2) / (bhsRunLen P (k + 2) + 2)) :=
          le_mul_of_one_le_left hpow0 h1le
      _ ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) + 6 : ℤ)) := bhsGapFail_le (by omega) (k + 1)
      _ = (2 : ℝ) ^ (-(k + 7 : ℤ)) := by
          rw [show -((k + 1 : ℕ) + 6 : ℤ) = -(k + 7 : ℤ) by push_cast; omega]
  have hsum2 : (∑' k : ℕ, μ (F₂ k)) ≠ ⊤ := by
    have hpow_sum : Summable (fun k : ℕ ↦ 2 * (2 : ℝ) ^ (-(k + 7 : ℤ))) :=
      ((summable_two_zpow_shift 7).congr fun k ↦ by congr 1; omega).mul_left 2
    refine tsum_ne_top_of_eventually_le_ofReal 0 (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      (fun _ ↦ mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _)) hpow_sum fun k _ ↦ ?_
    set Q₂ := bhsBegCap P (k + 2)
    set L₁ := bhsLen P (k + 1)
    have hL₁Q₂ : L₁ ≤ Q₂ := bhsLen_le_bhsBegCap_succ P (k + 1)
    have hQ₂pos : 0 < Q₂ := bhsBegCap_pos P (k + 2)
    have hQ₂_bound : (Q₂ : ℝ) * bhsMarkProb P (k + 2) ≤ (2 : ℝ) ^ (-(k + 7 : ℤ)) := by
      have h := bhsBegCap_mul_bhsMarkProb_le P (k + 1)
      have hexp : -(((k + 1 : ℕ) : ℤ) + 6) = -((k : ℤ) + 7) := by push_cast; omega
      rwa [hexp] at h
    calc μ (F₂ k) ≤ ∑ u ∈ Finset.Icc (-(Q₂ : ℤ) - (L₁ : ℤ) + 1) (-1),
            μ {y | bhsMark P (k + 2) y u} := measure_biUnion_finset_le _ _
      _ = ∑ _u ∈ Finset.Icc (-(Q₂ : ℤ) - (L₁ : ℤ) + 1) (-1),
            ENNReal.ofReal (bhsMarkProb P (k + 2)) :=
          Finset.sum_congr rfl fun u _ ↦ fairBernoulli_bhsMark P (k + 1) u
      _ = ((Finset.Icc (-(Q₂ : ℤ) - (L₁ : ℤ) + 1) (-1)).card : ℝ≥0∞) *
            ENNReal.ofReal (bhsMarkProb P (k + 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * Q₂ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (bhsMarkProb P (k + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [Int.card_Icc]
          exact_mod_cast (by omega : (-1 + 1 - (-(Q₂ : ℤ) - (L₁ : ℤ) + 1)).toNat ≤ 2 * Q₂)
      _ = ENNReal.ofReal (2 * ((Q₂ : ℝ) * bhsMarkProb P (k + 2))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          push_cast; rw [mul_assoc]
      _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(k + 7 : ℤ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQ₂_bound (by norm_num))
  have hsum3 : (∑' k : ℕ, μ (F₃ k)) ≠ ⊤ := by
    refine tsum_ne_top_of_eventually_le_ofReal 0 (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      (fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (bhsMarkProb_nonneg P (k + 2)))
        (zpow_nonneg (by norm_num) _))
      ((summable_bhsLen_mul_markProb_mul_two_pow hP).comp_injective Nat.succ_injective) fun k _ ↦ ?_
    exact fairBernoulli_bad_mark_in_Icc_le hP (k + 1)
  have hle : ∑' k : ℕ, μ {y : ℤ → Bool | ¬ bhsNested P k y} ≤
      (∑' k : ℕ, μ (F₀ k)) + (∑' k : ℕ, μ (F₁ k)) +
      (∑' k : ℕ, μ (F₂ k)) + (∑' k : ℕ, μ (F₃ k)) := by
    calc ∑' k : ℕ, μ {y : ℤ → Bool | ¬ bhsNested P k y}
        ≤ ∑' k : ℕ, (μ (F₀ k) + μ (F₁ k) + μ (F₂ k) + μ (F₃ k)) :=
          tsum_le_tsum fun k ↦ (measure_mono (hcover k)).trans
            ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
      _ = (∑' k : ℕ, μ (F₀ k)) + (∑' k : ℕ, μ (F₁ k)) +
          (∑' k : ℕ, μ (F₂ k)) + (∑' k : ℕ, μ (F₃ k)) := by
          rw [tsum_add, tsum_add, tsum_add]
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hsum0, hsum1⟩,
      hsum2⟩, hsum3⟩) hle

end SymbolicDynamics.FullShift
