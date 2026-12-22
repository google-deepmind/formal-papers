module

public import PaperLib.InformationTheory.Coding.DistributionMatching.ArithmeticCoding

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Constant-Composition Distribution Matching via Arithmetic Coding

This module specializes sequential arithmetic coding to fixed-length constant-composition
distribution matching (CCDM) over finite alphabets under standard Lean axioms:

1. **CCDM sequential probability model (`InformationTheory.ccdmProb`)**: normalizes remaining
   symbol counts `comp a - count a u` by their remaining sum when positive, and places unit mass on
   symbol `0` when the remaining sum vanishes. Proves `ccdmProb_nonneg`, `sum_ccdmProb_eq_one`,
   exact uniform interval width `((constCompWords N comp).card : ℝ)⁻¹` (and
   `(∏ a, (Nat.factorial (comp a) : ℝ)) / (Nat.factorial N : ℝ)`) on `constCompWords N comp`,
   vanishing width and empty intervals outside `constCompWords N comp`, and the exact partition
   `iUnion_acInterval_ccdmProb` of `Set.Ico 0 1` over `constCompWords N comp`.
2. **Fixed-length CCDM matching and dematching (`InformationTheory.ccdmMatch`,
   `InformationTheory.ccdmDematch`)**: for `2 ^ k ≤ (constCompWords N comp).card` (in particular
   the maximal input length `k = ⌊log₂ |(constCompWords N comp)|⌋₊`), maps binary words
   `v : Fin k → Fin 2` to the unique `x : Fin N → Fin A` with
   `dyadicVal v ∈ acInterval (ccdmProb comp ha) x`. Proves membership in `constCompWords N comp`,
   injectivity `ccdmMatch_injective`, left inversion `ccdmDematch_ccdmMatch`, partial inversion on
   the image of `ccdmMatch`, and the bundled equivalence `ccdmMatchRangeEquiv`.
3. **Concrete witnesses**: positive and sharpness witnesses for `comp = ![3, 2]` and `k = 3`.

## Main declarations

* `InformationTheory.ccdmProb`, `InformationTheory.ccdmProb_def`,
  `InformationTheory.ccdmProb_of_remSum_eq_zero`, `InformationTheory.ccdmProb_nonneg`,
  `InformationTheory.sum_ccdmProb_eq_one`,
  `InformationTheory.acWidth_ccdmProb_eq_factorial_div`,
  `InformationTheory.acWidth_ccdmProb_eq_inv_card`,
  `InformationTheory.acWidth_ccdmProb_eq_zero_of_not_mem`,
  `InformationTheory.acInterval_ccdmProb_eq_empty_of_not_mem`,
  `InformationTheory.iUnion_acInterval_ccdmProb`.
* `InformationTheory.ccdmMatch`, `InformationTheory.dyadicVal_mem_acInterval_ccdmMatch`,
  `InformationTheory.ccdmMatch_eq_iff`, `InformationTheory.ccdmMatch_mem_constCompWords`,
  `InformationTheory.eq_of_dyadicVal_mem_acInterval`, `InformationTheory.ccdmMatch_injective`,
  `InformationTheory.two_pow_natFloor_logb_card_le`,
  `InformationTheory.ccdmDematch`, `InformationTheory.ccdmDematch_ccdmMatch`,
  `InformationTheory.ccdmMatch_ccdmDematch_of_mem_range`,
  `InformationTheory.ccdmDematch_eq_of_dyadicVal_mem_acInterval`,
  `InformationTheory.ccdmDematch_eq_iff_of_mem_range`, `InformationTheory.ccdmMatchRangeEquiv`,
  `InformationTheory.ccdmMatchRangeEquiv_apply`,
  `InformationTheory.ccdmMatchRangeEquiv_symm_apply`.
* `InformationTheory.ccdmMatch_three_two_witness`, `InformationTheory.ccdmMatch_overflow_witness`.

## References

* Yunus Can Gültekin, Frans M. J. Willems, Alex Alvarado, *Log-CCDM: Distribution Matching via
  Multiplication-free Arithmetic Coding*, arXiv:2207.04040 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace InformationTheory

section CCDMModel

/-- Sequential CCDM probability model for target composition `comp : Fin A → ℕ` (with `ha : 0 < A`):
normalizes remaining symbol counts `comp a - count a u` by their sum when positive, and places
unit mass at symbol `0` when the remaining count sum vanishes. -/
noncomputable def ccdmProb {A : ℕ} (comp : Fin A → ℕ) (ha : 0 < A) (t : ℕ)
    (u : Fin t → Fin A) (a : Fin A) : ℝ :=
  if ∑ b : Fin A, (comp b - (Finset.univ.filter fun j : Fin t ↦ u j = b).card) = 0 then
    if a = ⟨0, ha⟩ then 1 else 0
  else
    ((comp a - (Finset.univ.filter fun j : Fin t ↦ u j = a).card : ℕ) : ℝ) /
      ((∑ b : Fin A, (comp b - (Finset.univ.filter fun j : Fin t ↦ u j = b).card) : ℕ) : ℝ)

/-- Definitional unfolding of `InformationTheory.ccdmProb`. -/
lemma ccdmProb_def {A : ℕ} (comp : Fin A → ℕ) (ha : 0 < A) (t : ℕ)
    (u : Fin t → Fin A) (a : Fin A) :
    ccdmProb comp ha t u a =
      if ∑ b : Fin A, (comp b - (Finset.univ.filter fun j : Fin t ↦ u j = b).card) = 0 then
        if a = ⟨0, ha⟩ then 1 else 0
      else
        ((comp a - (Finset.univ.filter fun j : Fin t ↦ u j = a).card : ℕ) : ℝ) /
          ((∑ b : Fin A,
            (comp b - (Finset.univ.filter fun j : Fin t ↦ u j = b).card) : ℕ) : ℝ) := by
  rfl

/-- When the remaining count sum vanishes, `InformationTheory.ccdmProb` places unit mass on
symbol `0`. -/
lemma ccdmProb_of_remSum_eq_zero {A : ℕ} (comp : Fin A → ℕ) (ha : 0 < A) {t : ℕ}
    (u : Fin t → Fin A) (a : Fin A)
    (hzero : ∑ b : Fin A, (comp b - (Finset.univ.filter fun j : Fin t ↦ u j = b).card) = 0) :
    ccdmProb comp ha t u a = if a.val = 0 then 1 else 0 := by
  rw [ccdmProb_def, hzero]
  simp only [↓reduceIte, Fin.ext_iff]

private lemma ccdmProb_of_remSum_pos {A : ℕ} (comp : Fin A → ℕ) (ha : 0 < A) {t : ℕ}
    (u : Fin t → Fin A) (a : Fin A)
    (hpos : 0 < ∑ b : Fin A, (comp b - (Finset.univ.filter fun j : Fin t ↦ u j = b).card)) :
    ccdmProb comp ha t u a =
      ((comp a - (Finset.univ.filter fun j : Fin t ↦ u j = a).card : ℕ) : ℝ) /
        ((∑ b : Fin A,
          (comp b - (Finset.univ.filter fun j : Fin t ↦ u j = b).card) : ℕ) : ℝ) := by
  rw [ccdmProb_def]
  simp only [hpos.ne', ↓reduceIte]

/-- Every probability assigned by `InformationTheory.ccdmProb` is nonnegative. -/
lemma ccdmProb_nonneg {A : ℕ} (comp : Fin A → ℕ) (ha : 0 < A) {t : ℕ}
    (u : Fin t → Fin A) (a : Fin A) :
    0 ≤ ccdmProb comp ha t u a := by
  rw [ccdmProb_def]
  split_ifs <;> positivity

/-- For every prefix `u : Fin t → Fin A`, `InformationTheory.ccdmProb comp ha t u` sums to `1`. -/
lemma sum_ccdmProb_eq_one {A : ℕ} (comp : Fin A → ℕ) (ha : 0 < A) {t : ℕ}
    (u : Fin t → Fin A) :
    ∑ a : Fin A, ccdmProb comp ha t u a = 1 := by
  simp_rw [ccdmProb_def]
  by_cases hzero :
      ∑ b : Fin A, (comp b - (Finset.univ.filter fun j : Fin t ↦ u j = b).card) = 0
  · simp only [hzero, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [hzero, ↓reduceIte, ← Finset.sum_div]
    rw [← Nat.cast_sum, div_self (Nat.cast_ne_zero.mpr hzero)]

private lemma sum_fiber_card_eq {A M : ℕ} (f : Fin M → Fin A) :
    ∑ a : Fin A, (Finset.univ.filter fun i : Fin M ↦ f i = a).card = M := by
  have hpart : (Finset.univ : Finset (Fin M)) =
      Finset.univ.biUnion fun a : Fin A ↦ Finset.univ.filter fun i : Fin M ↦ f i = a := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, exists_eq']
  have hdisj : ((Finset.univ : Finset (Fin A)) : Set (Fin A)).PairwiseDisjoint
      fun a : Fin A ↦ Finset.univ.filter fun i : Fin M ↦ f i = a := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hab (ha.symm.trans hb)
  conv_rhs => rw [← Fintype.card_fin M, ← Finset.card_univ, hpart]
  exact (Finset.card_biUnion hdisj).symm

private lemma card_filter_prefix_eq {A N : ℕ} (x : Fin N → Fin A) (t : Fin N) (b : Fin A) :
    (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ = b).card =
      ((Finset.univ.filter fun i : Fin N ↦ x i = b).filter (· < t)).card := by
  refine Finset.card_bij (fun j _ ↦ ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj ⊢
    exact ⟨hj, j.isLt⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (congrArg (Fin.val (n := N)) h)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
    exact ⟨⟨i.val, hi.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩, Fin.ext rfl⟩

private lemma prod_filter_ge_card_eq_factorial {α : Type*} [LinearOrder α] (S : Finset α) :
    ∏ t ∈ S, (S.filter (t ≤ ·)).card = Nat.factorial S.card := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [Finset.card_empty] at hcard
      subst hcard
      simp only [Finset.prod_empty, Nat.factorial_zero]
    · let m := S.min' hS
      have hm : m ∈ S := S.min'_mem hS
      let S' := S.erase m
      have hS'_card : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hm, hcard]
      have hm_filter : S.filter (m ≤ ·) = S := by
        rw [Finset.filter_eq_self]
        intro x hx
        exact S.min'_le x hx
      have hrest : ∀ t ∈ S', (S.filter (t ≤ ·)).card = (S'.filter (t ≤ ·)).card := fun t ht ↦ by
        have ht_mem : t ∈ S := Finset.mem_of_mem_erase ht
        have hmt : m < t := lt_of_le_of_ne (S.min'_le t ht_mem) (Finset.ne_of_mem_erase ht).symm
        have hnot : ¬ t ≤ m := not_le_of_gt hmt
        have hfeq : S.filter (t ≤ ·) = S'.filter (t ≤ ·) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, S']
          constructor
          · rintro ⟨hx, htx⟩
            refine ⟨⟨?_, hx⟩, htx⟩
            rintro rfl
            exact hnot htx
          · rintro ⟨⟨_, hx⟩, htx⟩
            exact ⟨hx, htx⟩
        rw [hfeq]
      have hS_ins : S = insert m S' := (Finset.insert_erase hm).symm
      have hprod_ins : ∏ t ∈ insert m S', (S.filter (t ≤ ·)).card =
          (S.filter (m ≤ ·)).card * ∏ t ∈ S', (S.filter (t ≤ ·)).card :=
        Finset.prod_insert (Finset.notMem_erase m S)
      rw [← hS_ins] at hprod_ins
      calc
        ∏ t ∈ S, (S.filter (t ≤ ·)).card
          = (S.filter (m ≤ ·)).card * ∏ t ∈ S', (S.filter (t ≤ ·)).card := hprod_ins
        _ = n * ∏ t ∈ S', (S'.filter (t ≤ ·)).card := by
            rw [hm_filter, hcard, Finset.prod_congr rfl hrest]
        _ = n * Nat.factorial (n - 1) := by
            have hn_pos : 0 < n := hcard ▸ hS.card_pos
            rw [ih (n - 1) (Nat.sub_lt hn_pos Nat.one_pos) S' hS'_card]
        _ = Nat.factorial n := by
            have hn_pos : 0 < n := hcard ▸ hS.card_pos
            rw [← Nat.mul_factorial_pred hn_pos.ne']

private lemma prod_sub_fin_eq_factorial (N : ℕ) :
    ∏ t : Fin N, (N - t.val) = Nat.factorial N := by
  induction N with
  | zero => simp only [Fin.prod_univ_zero, Nat.factorial_zero]
  | succ N ih =>
    rw [Fin.prod_univ_succ, Fin.val_zero, Nat.sub_zero, Nat.factorial_succ]
    simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]

/-- For `hsum : ∑ a, comp a = N` and `x ∈ constCompWords N comp`, the final arithmetic coding
interval width equals `(∏ a, (Nat.factorial (comp a) : ℝ)) / (Nat.factorial N : ℝ)`. -/
theorem acWidth_ccdmProb_eq_factorial_div {A N : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) {x : Fin N → Fin A} (hx : x ∈ constCompWords N comp) :
    acWidth (ccdmProb comp ha) x N =
      (∏ a : Fin A, (Nat.factorial (comp a) : ℝ)) / (Nat.factorial N : ℝ) := by
  rw [acWidth_eq_prod]
  let fiber : Fin A → Finset (Fin N) := fun b ↦ Finset.univ.filter fun i : Fin N ↦ x i = b
  have hfiber_card : ∀ b : Fin A, (fiber b).card = comp b := (mem_constCompWords.mp hx)
  have hsplit : ∀ (t : Fin N) (b : Fin A),
      ((fiber b).filter (· < t)).card + ((fiber b).filter (t ≤ ·)).card = comp b := by
    intro t b
    have hpart : fiber b = (fiber b).filter (· < t) ∪ (fiber b).filter (t ≤ ·) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hi ↦ (lt_or_ge i t).imp (fun h ↦ ⟨hi, h⟩) (fun h ↦ ⟨hi, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint ((fiber b).filter (· < t)) ((fiber b).filter (t ≤ ·)) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦
        not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← hfiber_card b]
    conv_rhs => rw [hpart]
    exact (Finset.card_union_of_disjoint hdisj).symm
  have hstep : ∀ t : Fin N,
      ccdmProb comp ha t.val (fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩) (x t) =
        (((fiber (x t)).filter (t ≤ ·)).card : ℝ) / ((N - t.val : ℕ) : ℝ) := by
    intro t
    have hrem_b : ∀ b : Fin A,
        comp b - (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ =
            b).card =
          ((fiber b).filter (t ≤ ·)).card := fun b ↦ by
      rw [card_filter_prefix_eq]
      exact Nat.sub_eq_of_eq_add ((hsplit t b).symm.trans (add_comm _ _))
    have hrem_sum :
        (∑ b : Fin A,
          (comp b -
            (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ =
                b).card)) =
          N - t.val := by
      have h1 :
          (∑ b : Fin A,
            (comp b -
              (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ =
                  b).card)) +
            (∑ b : Fin A,
              (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ =
                  b).card) =
            ∑ b : Fin A, comp b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hle : (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ =
            b).card ≤
            comp b := by
          rw [card_filter_prefix_eq]
          exact Nat.le.intro (hsplit t b)
        exact Nat.sub_add_cancel hle
      rw [sum_fiber_card_eq, hsum] at h1
      omega
    have hpos : 0 < ∑ b : Fin A, (comp b -
        (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ =
            b).card) := by
      rw [hrem_sum]
      exact Nat.sub_pos_of_lt t.isLt
    rw [ccdmProb_of_remSum_pos comp ha _ (x t) hpos, hrem_b (x t), hrem_sum]
  simp_rw [hstep, Finset.prod_div_distrib]
  congr 1
  · have hnat : ∏ t : Fin N, ((fiber (x t)).filter (t ≤ ·)).card =
        ∏ a : Fin A, Nat.factorial (comp a) := by
      have hfib := Finset.prod_fiberwise (Finset.univ : Finset (Fin N)) x
        (fun t ↦ ((fiber (x t)).filter (t ≤ ·)).card)
      rw [← hfib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hcongr : ∏ t ∈ fiber a, ((fiber (x t)).filter (t ≤ ·)).card =
          ∏ t ∈ fiber a, ((fiber a).filter (t ≤ ·)).card := by
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hxt : x t = a := (Finset.mem_filter.mp ht).2
        rw [hxt]
      rw [hcongr, prod_filter_ge_card_eq_factorial (fiber a), hfiber_card a]
    exact_mod_cast hnat
  · exact_mod_cast prod_sub_fin_eq_factorial N

/-- For `hsum : ∑ a, comp a = N` and `x ∈ constCompWords N comp`, the final arithmetic coding
interval width equals `((constCompWords N comp).card : ℝ)⁻¹`. -/
theorem acWidth_ccdmProb_eq_inv_card {A N : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) {x : Fin N → Fin A} (hx : x ∈ constCompWords N comp) :
    acWidth (ccdmProb comp ha) x N = ((constCompWords N comp).card : ℝ)⁻¹ := by
  rw [acWidth_ccdmProb_eq_factorial_div comp ha hsum hx]
  have hspec : (∏ a : Fin A, Nat.factorial (comp a)) * (constCompWords N comp).card =
      Nat.factorial N := by
    rw [card_constCompWords comp hsum]
    simpa only [hsum] using Nat.multinomial_spec Finset.univ comp
  have hspecR : (∏ a : Fin A, (Nat.factorial (comp a) : ℝ)) * ((constCompWords N comp).card : ℝ) =
      (Nat.factorial N : ℝ) := by
    exact_mod_cast hspec
  have hcard_pos : 0 < (constCompWords N comp).card := Finset.card_pos.mpr ⟨x, hx⟩
  have hcard_ne : ((constCompWords N comp).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hfac_ne : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne'
  rw [div_eq_iff hfac_ne]
  symm
  rw [inv_mul_eq_iff_eq_mul₀ hcard_ne, mul_comm]
  exact hspecR.symm

/-- For `hsum : ∑ a, comp a = N` and `x ∉ constCompWords N comp`, the final arithmetic coding
interval width vanishes: `acWidth (ccdmProb comp ha) x N = 0`. -/
theorem acWidth_ccdmProb_eq_zero_of_not_mem {A N : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) {x : Fin N → Fin A} (hx : x ∉ constCompWords N comp) :
    acWidth (ccdmProb comp ha) x N = 0 := by
  let fiber : Fin A → Finset (Fin N) := fun b ↦ Finset.univ.filter fun i : Fin N ↦ x i = b
  have hex_lt : ∃ a₀ : Fin A, comp a₀ < (fiber a₀).card := by
    by_contra hnone
    push Not at hnone
    have heq : ∀ a : Fin A, (fiber a).card = comp a := by
      have hsum_eq : ∑ a : Fin A, (fiber a).card = ∑ a : Fin A, comp a := by
        rw [sum_fiber_card_eq, hsum]
      exact fun a ↦
        (Finset.sum_eq_sum_iff_of_le (fun b _ ↦ hnone b)).mp hsum_eq a (Finset.mem_univ a)
    exact hx (mem_constCompWords.mpr heq)
  obtain ⟨a₀, ha₀⟩ := hex_lt
  let e : Fin (fiber a₀).card ≃o fiber a₀ := (fiber a₀).orderIsoOfFin rfl
  let k : Fin (fiber a₀).card := ⟨comp a₀, ha₀⟩
  let t : Fin N := (e k).val
  have hxt : x t = a₀ := (Finset.mem_filter.mp (e k).property).2
  have hpref_a₀ :
      (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ = a₀).card =
          comp a₀ := by
    rw [card_filter_prefix_eq]
    have hbij : ((fiber a₀).filter (· < t)).card =
        (Finset.univ.filter fun j : Fin (fiber a₀).card ↦ j < k).card := by
      refine Finset.card_bij (fun i hi ↦ e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hlt_sub : (⟨i, hi.1⟩ : fiber a₀) < e k := hi.2
        exact (e.symm_apply_lt).mpr hlt_sub
      · intro i₁ hi₁ i₂ hi₂ h
        have h' := congrArg (fun j ↦ (e j).val) h
        simpa only [OrderIso.apply_symm_apply] using h'
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨(e j).val, Finset.mem_filter.mpr ⟨(e j).property, ?_⟩, ?_⟩
        · exact e.lt_iff_lt.mpr hj
        · exact e.symm_apply_apply j
    have hcard_k : (Finset.univ.filter fun j : Fin (fiber a₀).card ↦ j < k).card = comp a₀ := by
      have hbij2 : (Finset.univ.filter fun j : Fin (fiber a₀).card ↦ j < k).card =
          (Finset.univ : Finset (Fin (comp a₀))).card := by
        refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h
          exact Fin.ext (congrArg (Fin.val (n := comp a₀)) h)
        · intro m _
          exact ⟨⟨m.val, Nat.lt_trans m.isLt ha₀⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, Fin.ext rfl⟩
      rw [hbij2, Finset.card_fin]
    exact hbij.trans hcard_k
  have hrem_pos : 0 < ∑ b : Fin A,
      (comp b - (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ =
          b).card) := by
    by_contra hnot_pos
    have hzero : ∑ b : Fin A,
        (comp b - (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ =
            b).card) =
        0 := Nat.eq_zero_of_not_pos hnot_pos
    rw [Finset.sum_eq_zero_iff] at hzero
    have hle : ∀ b : Fin A,
        comp b ≤ (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ =
            b).card :=
      fun b ↦ Nat.sub_eq_zero_iff_le.mp (hzero b (Finset.mem_univ b))
    have hsum_le : ∑ b : Fin A, comp b ≤
        ∑ b : Fin A,
          (Finset.univ.filter fun j : Fin t.val ↦ x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ = b).card :=
      Finset.sum_le_sum fun b _ ↦ hle b
    rw [hsum, sum_fiber_card_eq] at hsum_le
    exact absurd t.isLt (not_lt_of_ge hsum_le)
  rw [acWidth_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  rw [ccdmProb_of_remSum_pos comp ha _ (x t) hrem_pos, hxt, hpref_a₀, Nat.sub_self,
    CharP.cast_eq_zero, zero_div]

/-- For `hsum : ∑ a, comp a = N` and `x ∉ constCompWords N comp`, the arithmetic coding interval
`acInterval (ccdmProb comp ha) x` is empty. -/
theorem acInterval_ccdmProb_eq_empty_of_not_mem {A N : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) {x : Fin N → Fin A} (hx : x ∉ constCompWords N comp) :
    acInterval (ccdmProb comp ha) x = ∅ := by
  rw [acInterval_def, acWidth_ccdmProb_eq_zero_of_not_mem comp ha hsum hx, add_zero, Set.Ico_self]

/-- For `hsum : ∑ a, comp a = N`, the arithmetic coding intervals of `ccdmProb comp ha` indexed
by `constCompWords N comp` partition `Set.Ico 0 1`. -/
theorem iUnion_acInterval_ccdmProb {A N : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) :
    ⋃ x ∈ constCompWords N comp, acInterval (ccdmProb comp ha) x = Set.Ico 0 1 := by
  have hfull : ⋃ x : Fin N → Fin A, acInterval (ccdmProb comp ha) x = Set.Ico 0 1 :=
    iUnion_acInterval (ccdmProb comp ha) (fun _ _ _ _ ↦ ccdmProb_nonneg comp ha _ _)
      (fun _ _ _ ↦ sum_ccdmProb_eq_one comp ha _)
  rw [← hfull]
  refine Set.Subset.antisymm (Set.iUnion_subset fun x ↦ Set.iUnion_subset fun _ ↦
    Set.subset_iUnion _ x) (Set.iUnion_subset fun x y hy ↦ ?_)
  by_cases hx : x ∈ constCompWords N comp
  · exact Set.mem_biUnion hx hy
  · rw [acInterval_ccdmProb_eq_empty_of_not_mem comp ha hsum hx] at hy
    exact False.elim (Set.notMem_empty y hy)

end CCDMModel

section CCDMMatching

/-- Fixed-length CCDM matcher mapping a `k`-bit word `v : Fin k → Fin 2` to the unique sequence
`x : Fin N → Fin A` whose arithmetic coding interval `acInterval (ccdmProb comp ha) x` contains
`dyadicVal v`. -/
noncomputable def ccdmMatch {A : ℕ} (N : ℕ) (comp : Fin A → ℕ) (ha : 0 < A)
    {k : ℕ} (v : Fin k → Fin 2) : Fin N → Fin A :=
  Classical.choose
    (existsUnique_mem_acInterval (N := N) (ccdmProb comp ha)
      (fun _ _ _ _ ↦ ccdmProb_nonneg comp ha _ _)
      (fun _ _ _ ↦ sum_ccdmProb_eq_one comp ha _)
      ⟨dyadicVal_nonneg v, dyadicVal_lt_one v⟩).exists

/-- The dyadic point `dyadicVal v` lies in
`acInterval (ccdmProb comp ha) (ccdmMatch N comp ha v)`. -/
lemma dyadicVal_mem_acInterval_ccdmMatch {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (v : Fin k → Fin 2) :
    dyadicVal v ∈ acInterval (ccdmProb comp ha) (ccdmMatch N comp ha v) :=
  Classical.choose_spec
    (existsUnique_mem_acInterval (N := N) (ccdmProb comp ha)
      (fun _ _ _ _ ↦ ccdmProb_nonneg comp ha _ _)
      (fun _ _ _ ↦ sum_ccdmProb_eq_one comp ha _)
      ⟨dyadicVal_nonneg v, dyadicVal_lt_one v⟩).exists

/-- Characterization of `ccdmMatch N comp ha v = x`: it holds if and only if
`dyadicVal v ∈ acInterval (ccdmProb comp ha) x`. -/
lemma ccdmMatch_eq_iff {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (v : Fin k → Fin 2) (x : Fin N → Fin A) :
    ccdmMatch N comp ha v = x ↔ dyadicVal v ∈ acInterval (ccdmProb comp ha) x := by
  constructor
  · rintro rfl
    exact dyadicVal_mem_acInterval_ccdmMatch comp ha v
  · intro hx
    exact (existsUnique_mem_acInterval (N := N) (ccdmProb comp ha)
      (fun _ _ _ _ ↦ ccdmProb_nonneg comp ha _ _)
      (fun _ _ _ ↦ sum_ccdmProb_eq_one comp ha _)
      ⟨dyadicVal_nonneg v, dyadicVal_lt_one v⟩).unique
      (dyadicVal_mem_acInterval_ccdmMatch comp ha v) hx

/-- Whenever `∑ a, comp a = N`, `ccdmMatch N comp ha v` belongs to `constCompWords N comp`. -/
theorem ccdmMatch_mem_constCompWords {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) (v : Fin k → Fin 2) :
    ccdmMatch N comp ha v ∈ constCompWords N comp := by
  by_contra hx
  have hmem := dyadicVal_mem_acInterval_ccdmMatch (N := N) comp ha v
  rw [acInterval_ccdmProb_eq_empty_of_not_mem comp ha hsum hx] at hmem
  exact Set.notMem_empty (dyadicVal v) hmem

/-- Maximal fixed-length input length `k = ⌊log₂ |(constCompWords N comp)|⌋₊` satisfies
`2 ^ k ≤ (constCompWords N comp).card` whenever `∑ a, comp a = N`. -/
theorem two_pow_natFloor_logb_card_le {A N : ℕ} (comp : Fin A → ℕ)
    (hsum : ∑ a : Fin A, comp a = N) :
    2 ^ Nat.floor (Real.logb 2 ((constCompWords N comp).card : ℝ)) ≤
      (constCompWords N comp).card := by
  have hcard_pos : 0 < (constCompWords N comp).card := by
    rw [card_constCompWords comp hsum]
    have hspec := Nat.multinomial_spec Finset.univ comp
    have hfac : 0 < Nat.factorial (∑ a : Fin A, comp a) := Nat.factorial_pos _
    by_contra hzero
    have h0 : Nat.multinomial Finset.univ comp = 0 := Nat.eq_zero_of_not_pos hzero
    rw [h0, mul_zero] at hspec
    omega
  have hcard_posR : (0 : ℝ) < ((constCompWords N comp).card : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hcard_ge1 : (1 : ℝ) ≤ ((constCompWords N comp).card : ℝ) := by exact_mod_cast hcard_pos
  have hlog_nonneg : 0 ≤ Real.logb 2 ((constCompWords N comp).card : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hcard_ge1
  have hfloor_le : (Nat.floor (Real.logb 2 ((constCompWords N comp).card : ℝ)) : ℝ) ≤
      Real.logb 2 ((constCompWords N comp).card : ℝ) := Nat.floor_le hlog_nonneg
  have hrpow := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hcard_posR).mp hfloor_le
  rw [Real.rpow_natCast] at hrpow
  exact_mod_cast hrpow

/-- When `∑ a, comp a = N` and `2 ^ k ≤ (constCompWords N comp).card`, each arithmetic coding
interval `acInterval (ccdmProb comp ha) x` contains `dyadicVal v` for at most one
`v : Fin k → Fin 2`. -/
theorem eq_of_dyadicVal_mem_acInterval {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) (hk : 2 ^ k ≤ (constCompWords N comp).card)
    {x : Fin N → Fin A} {v₁ v₂ : Fin k → Fin 2}
    (hv₁ : dyadicVal v₁ ∈ acInterval (ccdmProb comp ha) x)
    (hv₂ : dyadicVal v₂ ∈ acInterval (ccdmProb comp ha) x) :
    v₁ = v₂ := by
  by_contra hne
  have hx_mem : x ∈ constCompWords N comp := by
    rw [← (ccdmMatch_eq_iff comp ha v₁ x).mpr hv₁]
    exact ccdmMatch_mem_constCompWords comp ha hsum v₁
  have hw : acWidth (ccdmProb comp ha) x N = ((constCompWords N comp).card : ℝ)⁻¹ :=
    acWidth_ccdmProb_eq_inv_card comp ha hsum hx_mem
  have hw_le : acWidth (ccdmProb comp ha) x N ≤ (2 : ℝ)⁻¹ ^ k := by
    rw [hw, inv_pow]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow_le : (2 : ℝ) ^ k ≤ ((constCompWords N comp).card : ℝ) := by
      exact_mod_cast hk
    exact (inv_le_inv₀ (hpow_pos.trans_le hpow_le) hpow_pos).mpr hpow_le
  rw [mem_acInterval] at hv₁ hv₂
  have habs_lt : |dyadicVal v₁ - dyadicVal v₂| < acWidth (ccdmProb comp ha) x N :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have habs_ge : (2 : ℝ)⁻¹ ^ k ≤ |dyadicVal v₁ - dyadicVal v₂| :=
    abs_sub_dyadicVal_ge_of_ne hne
  linarith

/-- Whenever `∑ a, comp a = N` and `2 ^ k ≤ (constCompWords N comp).card`, the fixed-length CCDM
matcher `ccdmMatch N comp ha` is injective on `Fin k → Fin 2`. -/
theorem ccdmMatch_injective {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) (hk : 2 ^ k ≤ (constCompWords N comp).card) :
    Function.Injective (ccdmMatch N comp ha (k := k)) := by
  intro v₁ v₂ heq
  have hv₁ := dyadicVal_mem_acInterval_ccdmMatch (N := N) comp ha v₁
  have hv₂ := dyadicVal_mem_acInterval_ccdmMatch (N := N) comp ha v₂
  rw [heq] at hv₁
  exact eq_of_dyadicVal_mem_acInterval comp ha hsum hk hv₁ hv₂

/-- Fixed-length CCDM dematcher mapping `x : Fin N → Fin A` to the `k`-bit word `v : Fin k → Fin 2`
whose `dyadicVal v` lies in `acInterval (ccdmProb comp ha) x` when such a word exists (and `0`
otherwise). -/
noncomputable def ccdmDematch {A : ℕ} (N : ℕ) (comp : Fin A → ℕ) (ha : 0 < A)
    (k : ℕ) (x : Fin N → Fin A) : Fin k → Fin 2 := by
  classical
  exact if h : ∃ v : Fin k → Fin 2, dyadicVal v ∈ acInterval (ccdmProb comp ha) x
    then Classical.choose h
    else fun _ ↦ 0

/-- Left inversion: whenever `∑ a, comp a = N` and `2 ^ k ≤ (constCompWords N comp).card`,
`ccdmDematch N comp ha k (ccdmMatch N comp ha v) = v` for all `v : Fin k → Fin 2`. -/
theorem ccdmDematch_ccdmMatch {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) (hk : 2 ^ k ≤ (constCompWords N comp).card)
    (v : Fin k → Fin 2) :
    ccdmDematch N comp ha k (ccdmMatch N comp ha v) = v := by
  classical
  rw [ccdmDematch]
  split_ifs with h
  · exact eq_of_dyadicVal_mem_acInterval comp ha hsum hk
      (Classical.choose_spec h) (dyadicVal_mem_acInterval_ccdmMatch comp ha v)
  · exact absurd ⟨v, dyadicVal_mem_acInterval_ccdmMatch comp ha v⟩ h

/-- Partial right inversion on the image of `ccdmMatch`: for every
`x ∈ Set.range (ccdmMatch N comp ha (k := k))`,
`ccdmMatch N comp ha (ccdmDematch N comp ha k x) = x`. -/
theorem ccdmMatch_ccdmDematch_of_mem_range {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    {x : Fin N → Fin A} (hx : x ∈ Set.range (ccdmMatch N comp ha (k := k))) :
    ccdmMatch N comp ha (ccdmDematch N comp ha k x) = x := by
  classical
  obtain ⟨v, rfl⟩ := hx
  rw [ccdmDematch]
  split_ifs with h
  · exact (ccdmMatch_eq_iff comp ha (Classical.choose h) (ccdmMatch N comp ha v)).mpr
      (Classical.choose_spec h)
  · exact absurd ⟨v, dyadicVal_mem_acInterval_ccdmMatch comp ha v⟩ h

/-- Whenever `∑ a, comp a = N`, `2 ^ k ≤ (constCompWords N comp).card`, and
`dyadicVal v ∈ acInterval (ccdmProb comp ha) x`, we have `ccdmDematch N comp ha k x = v`. -/
theorem ccdmDematch_eq_of_dyadicVal_mem_acInterval {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) (hk : 2 ^ k ≤ (constCompWords N comp).card)
    {x : Fin N → Fin A} {v : Fin k → Fin 2}
    (hv : dyadicVal v ∈ acInterval (ccdmProb comp ha) x) :
    ccdmDematch N comp ha k x = v := by
  rw [← (ccdmMatch_eq_iff comp ha v x).mpr hv]
  exact ccdmDematch_ccdmMatch comp ha hsum hk v

/-- On the image `Set.range (ccdmMatch N comp ha (k := k))`, `ccdmDematch` and `ccdmMatch` are
two-sided inverses whenever `∑ a, comp a = N` and `2 ^ k ≤ (constCompWords N comp).card`. -/
theorem ccdmDematch_eq_iff_of_mem_range {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) (hk : 2 ^ k ≤ (constCompWords N comp).card)
    {x : Fin N → Fin A} (hx : x ∈ Set.range (ccdmMatch N comp ha (k := k)))
    (v : Fin k → Fin 2) :
    ccdmDematch N comp ha k x = v ↔ ccdmMatch N comp ha v = x := by
  constructor
  · rintro rfl
    exact ccdmMatch_ccdmDematch_of_mem_range comp ha hx
  · rintro rfl
    exact ccdmDematch_ccdmMatch comp ha hsum hk v

/-- Bundled equivalence `(Fin k → Fin 2) ≃ Set.range (ccdmMatch N comp ha (k := k))` between
`k`-bit binary words and the image of the fixed-length CCDM matcher. -/
noncomputable def ccdmMatchRangeEquiv {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) (hk : 2 ^ k ≤ (constCompWords N comp).card) :
    (Fin k → Fin 2) ≃ Set.range (ccdmMatch N comp ha (k := k)) where
  toFun v := ⟨ccdmMatch N comp ha v, ⟨v, rfl⟩⟩
  invFun x := ccdmDematch N comp ha k x.val
  left_inv v := ccdmDematch_ccdmMatch comp ha hsum hk v
  right_inv x := Subtype.ext (ccdmMatch_ccdmDematch_of_mem_range comp ha x.property)

/-- Forward evaluation of `ccdmMatchRangeEquiv`. -/
@[simp] lemma ccdmMatchRangeEquiv_apply {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) (hk : 2 ^ k ≤ (constCompWords N comp).card)
    (v : Fin k → Fin 2) :
    (ccdmMatchRangeEquiv comp ha hsum hk v : Fin N → Fin A) = ccdmMatch N comp ha v := by
  rfl

/-- Inverse evaluation of `ccdmMatchRangeEquiv`. -/
@[simp] lemma ccdmMatchRangeEquiv_symm_apply {A N k : ℕ} (comp : Fin A → ℕ) (ha : 0 < A)
    (hsum : ∑ a : Fin A, comp a = N) (hk : 2 ^ k ≤ (constCompWords N comp).card)
    (x : Set.range (ccdmMatch N comp ha (k := k))) :
    (ccdmMatchRangeEquiv comp ha hsum hk).symm x = ccdmDematch N comp ha k x.val := by
  rfl

end CCDMMatching

section Witnesses

private lemma ccdmBase_three_two_zero_word :
    acBase (ccdmProb (![3, 2] : Fin 2 → ℕ) (by decide))
      (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) 5 = 0 := by
  let prob := ccdmProb (![3, 2] : Fin 2 → ℕ) (by decide)
  let x : Fin 5 → Fin 2 := ![0, 0, 0, 1, 1]
  have h1 : acBase prob x 1 = 0 := by
    rw [acBase_succ prob x (by decide), acBase_zero]
    have hempty : Finset.univ.filter (· < x ⟨0, by decide⟩) = (∅ : Finset (Fin 2)) := by
      decide
    rw [hempty, Finset.sum_empty, mul_zero, add_zero]
  have h2 : acBase prob x 2 = 0 := by
    rw [acBase_succ prob x (by decide), h1]
    have hempty : Finset.univ.filter (· < x ⟨1, by decide⟩) = (∅ : Finset (Fin 2)) := by
      decide
    rw [hempty, Finset.sum_empty, mul_zero, add_zero]
  have h3 : acBase prob x 3 = 0 := by
    rw [acBase_succ prob x (by decide), h2]
    have hempty : Finset.univ.filter (· < x ⟨2, by decide⟩) = (∅ : Finset (Fin 2)) := by
      decide
    rw [hempty, Finset.sum_empty, mul_zero, add_zero]
  have h4 : acBase prob x 4 = 0 := by
    rw [acBase_succ prob x (by decide), h3]
    have hfilt : Finset.univ.filter (· < x ⟨3, by decide⟩) = ({0} : Finset (Fin 2)) := by
      decide
    rw [hfilt, Finset.sum_singleton]
    have hp0 : prob 3 (fun j : Fin 3 ↦ x ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) 0 = 0 := by
      dsimp only [prob]
      rw [ccdmProb_of_remSum_pos _ _ _ _ (by decide)]
      rw [show ((![3, 2] : Fin 2 → ℕ) 0 -
          (Finset.univ.filter
            fun j : Fin 3 ↦ x ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ = 0).card) =
                0 from by decide,
        CharP.cast_eq_zero, zero_div]
    rw [hp0, mul_zero, add_zero]
  rw [acBase_succ prob x (by decide), h4]
  have hfilt : Finset.univ.filter (· < x ⟨4, by decide⟩) = ({0} : Finset (Fin 2)) := by
    decide
  rw [hfilt, Finset.sum_singleton]
  have hp0 : prob 4 (fun j : Fin 4 ↦ x ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) 0 = 0 := by
    dsimp only [prob]
    rw [ccdmProb_of_remSum_pos _ _ _ _ (by decide)]
    rw [show ((![3, 2] : Fin 2 → ℕ) 0 -
        (Finset.univ.filter
          fun j : Fin 4 ↦ x ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ = 0).card) = 0 from by decide,
      CharP.cast_eq_zero, zero_div]
  rw [hp0, mul_zero, add_zero]

/-- Positive witness for `comp = ![3, 2]` (`N = 5`, `k = 3`): `2 ^ 3 ≤ 10`, `ccdmMatch` maps
`Fin 3 → Fin 2` injectively into `constCompWords 5 ![3, 2]`, `ccdmDematch` left-inverts it on
all `3`-bit inputs, `![0, 0, 0, 1, 1]` has width `1 / 10`, and `![0, 0, 0]` matches to
`![0, 0, 0, 1, 1]` and dematches back to `![0, 0, 0]`. -/
theorem ccdmMatch_three_two_witness :
    2 ^ 3 ≤ (constCompWords 5 (![3, 2] : Fin 2 → ℕ)).card ∧
      Function.Injective (ccdmMatch 5 (![3, 2] : Fin 2 → ℕ) (by decide) (k := 3)) ∧
      (∀ v : Fin 3 → Fin 2,
        ccdmDematch 5 (![3, 2] : Fin 2 → ℕ) (by decide) 3
          (ccdmMatch 5 (![3, 2] : Fin 2 → ℕ) (by decide) v) = v) ∧
      acWidth (ccdmProb (![3, 2] : Fin 2 → ℕ) (by decide))
        (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) 5 = 1 / 10 ∧
      ccdmMatch 5 (![3, 2] : Fin 2 → ℕ) (by decide) (![0, 0, 0] : Fin 3 → Fin 2) =
        ![0, 0, 0, 1, 1] ∧
      ccdmDematch 5 (![3, 2] : Fin 2 → ℕ) (by decide) 3
        (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) = ![0, 0, 0] := by
  have hsum : ∑ a : Fin 2, (![3, 2] : Fin 2 → ℕ) a = 5 := by decide
  have hk : 2 ^ 3 ≤ (constCompWords 5 (![3, 2] : Fin 2 → ℕ)).card := by
    rw [constCompWords_three_two_witness.1]
    decide
  have hx_mem : (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) ∈ constCompWords 5 (![3, 2] : Fin 2 → ℕ) := by
    rw [mem_constCompWords]
    decide
  have hw : acWidth (ccdmProb (![3, 2] : Fin 2 → ℕ) (by decide))
      (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) 5 = 1 / 10 := by
    rw [acWidth_ccdmProb_eq_inv_card (![3, 2] : Fin 2 → ℕ) (by decide) hsum hx_mem,
      constCompWords_three_two_witness.1]
    norm_num
  have hmatch : ccdmMatch 5 (![3, 2] : Fin 2 → ℕ) (by decide) (![0, 0, 0] : Fin 3 → Fin 2) =
      ![0, 0, 0, 1, 1] := by
    rw [ccdmMatch_eq_iff, mem_acInterval, ccdmBase_three_two_zero_word, hw]
    have hd : dyadicVal (![0, 0, 0] : Fin 3 → Fin 2) = 0 := by
      rw [dyadicVal_def, Fin.sum_univ_three]
      norm_num
    rw [hd]
    norm_num
  have hdematch : ccdmDematch 5 (![3, 2] : Fin 2 → ℕ) (by decide) 3
      (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) = ![0, 0, 0] := by
    rw [← hmatch]
    exact ccdmDematch_ccdmMatch (![3, 2] : Fin 2 → ℕ) (by decide) hsum hk _
  exact ⟨hk, ccdmMatch_injective _ (by decide) hsum hk,
    ccdmDematch_ccdmMatch _ (by decide) hsum hk, hw, hmatch, hdematch⟩

/-- Sharpness witness for `comp = ![3, 2]`: the non-constant-composition word `![1, 1, 1, 0, 0]`
has zero width and empty interval, and `k = 4` exceeds the rate bound `2 ^ 4 ≤ 10`. -/
theorem ccdmMatch_overflow_witness :
    acWidth (ccdmProb (![3, 2] : Fin 2 → ℕ) (by decide))
      (![1, 1, 1, 0, 0] : Fin 5 → Fin 2) 5 = 0 ∧
      acInterval (ccdmProb (![3, 2] : Fin 2 → ℕ) (by decide))
        (![1, 1, 1, 0, 0] : Fin 5 → Fin 2) = ∅ ∧
      ¬ (2 ^ 4 ≤ (constCompWords 5 (![3, 2] : Fin 2 → ℕ)).card) := by
  have hsum : ∑ a : Fin 2, (![3, 2] : Fin 2 → ℕ) a = 5 := by decide
  have hnot : (![1, 1, 1, 0, 0] : Fin 5 → Fin 2) ∉ constCompWords 5 (![3, 2] : Fin 2 → ℕ) := by
    rw [mem_constCompWords]
    decide
  refine ⟨acWidth_ccdmProb_eq_zero_of_not_mem _ (by decide) hsum hnot,
    acInterval_ccdmProb_eq_empty_of_not_mem _ (by decide) hsum hnot, ?_⟩
  rw [constCompWords_three_two_witness.1]
  decide

end Witnesses

end InformationTheory
