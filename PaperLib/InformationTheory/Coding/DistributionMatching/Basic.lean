module

public import PaperLib.InformationTheory.Coding.Enumerative.Cover
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Constant-Composition Word Spaces and Dyadic Radix Representations

This module provides the combinatorial and real-analytic primitives for constant-composition
distribution matching over finite alphabets:

1. **Constant-composition word spaces (`InformationTheory.constCompWords`)**: for an alphabet size
   `A : ℕ`, block length `N : ℕ`, and target multiplicity profile `comp : Fin A → ℕ`, defines the
   finite set `constCompWords N comp : Finset (Fin N → Fin A)` of sequences in which each symbol
   `a : Fin A` occurs exactly `comp a` times. Proves emptiness when `∑ a, comp a ≠ N`, the exact
   multinomial cardinality formula `card_constCompWords`
   (`(constCompWords N comp).card = Nat.multinomial Finset.univ comp` when `∑ a, comp a = N`),
   the binary binomial specialization `card_constCompWords_finTwo`, and the explicit equivalence
   `constCompWordsFinTwoEquivConstWeight` with `InformationTheory.constWeightWords`.
2. **Dyadic index map (`InformationTheory.dyadicVal`)**: maps binary words `v : Fin k → Fin 2` to
   dyadic rationals `∑ i : Fin k, ((v i : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (i.1 + 1)` in `[0, 1)`. Proves
   nonnegativity, the sharp upper bound `dyadicVal v ≤ 1 - (2 : ℝ)⁻¹ ^ k`, strict upper bound
   `dyadicVal v < 1`, exact big-endian integer identity `dyadicVal_eq_bitsToNat_mul`, strict
   lexicographic monotonicity `dyadicVal_lt_of_lex`, pointwise strict monotonicity
   `dyadicVal_strictMono`, injectivity `dyadicVal_inj`, and minimum separation
   `(2 : ℝ)⁻¹ ^ k ≤ |dyadicVal v - dyadicVal w|` for distinct `v ≠ w`.
3. **Concrete witnesses**: positive, negative, and boundary witnesses for constant-composition
   cardinalities and dyadic index separation.

## Main declarations

* `InformationTheory.constCompWords`, `InformationTheory.constCompWords_def`,
  `InformationTheory.mem_constCompWords`, `InformationTheory.constCompWords_eq_empty_of_sum_ne`,
  `InformationTheory.card_constCompWords`, `InformationTheory.card_constCompWords_finTwo`,
  `InformationTheory.constCompWordsFinTwoEquivConstWeight`,
  `InformationTheory.constCompWordsFinTwoEquivConstWeight_apply`,
  `InformationTheory.constCompWordsFinTwoEquivConstWeight_symm_apply`.
* `InformationTheory.dyadicVal`, `InformationTheory.dyadicVal_def`,
  `InformationTheory.dyadicVal_zero`, `InformationTheory.dyadicVal_nonneg`,
  `InformationTheory.dyadicVal_le_one_sub`, `InformationTheory.dyadicVal_lt_one`,
  `InformationTheory.dyadicVal_eq_bitsToNat_mul`, `InformationTheory.dyadicVal_lt_of_lex`,
  `InformationTheory.dyadicVal_strictMono`, `InformationTheory.dyadicVal_inj`,
  `InformationTheory.abs_sub_dyadicVal_ge_of_ne`,
  `InformationTheory.exists_dyadicVal_mem_Ico_of_two_pow_inv_le`,
  `InformationTheory.exists_dyadicVal_mem_Ico_natCeil_neg_logb`.
* `InformationTheory.constCompWords_three_two_witness`,
  `InformationTheory.dyadicVal_three_bits_witness`,
  `InformationTheory.constCompWords_sum_mismatch_witness`.

## References

* Yunus Can Gültekin, Frans M. J. Willems, Alex Alvarado, *Log-CCDM: Distribution Matching via
  Multiplication-free Arithmetic Coding*, arXiv:2207.04040 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace InformationTheory

section ConstCompWords

/-- The finite set of length-`N` sequences over `Fin A` in which each symbol `a : Fin A` occurs
exactly `comp a` times. -/
def constCompWords {A : ℕ} (N : ℕ) (comp : Fin A → ℕ) : Finset (Fin N → Fin A) :=
  Finset.univ.filter fun x ↦ ∀ a : Fin A, (Finset.univ.filter fun i : Fin N ↦ x i = a).card = comp a

/-- Definitional unfolding of `InformationTheory.constCompWords`. -/
lemma constCompWords_def {A : ℕ} (N : ℕ) (comp : Fin A → ℕ) :
    constCompWords N comp =
      Finset.univ.filter fun x ↦
        ∀ a : Fin A, (Finset.univ.filter fun i : Fin N ↦ x i = a).card = comp a := by
  rfl

/-- Membership characterization for `InformationTheory.constCompWords`. -/
@[simp, grind =] lemma mem_constCompWords {A N : ℕ} {comp : Fin A → ℕ} {x : Fin N → Fin A} :
    x ∈ constCompWords N comp ↔
      ∀ a : Fin A, (Finset.univ.filter fun i : Fin N ↦ x i = a).card = comp a := by
  simp only [constCompWords_def, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma sum_card_fiber_eq {A N : ℕ} (x : Fin N → Fin A) :
    ∑ a : Fin A, (Finset.univ.filter fun i : Fin N ↦ x i = a).card = N := by
  have hpart : (Finset.univ : Finset (Fin N)) =
      Finset.univ.biUnion fun a : Fin A ↦ Finset.univ.filter fun i : Fin N ↦ x i = a := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, exists_eq']
  have hdisj : ((Finset.univ : Finset (Fin A)) : Set (Fin A)).PairwiseDisjoint
      fun a : Fin A ↦ Finset.univ.filter fun i : Fin N ↦ x i = a := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hab (ha.symm.trans hb)
  conv_rhs => rw [← Fintype.card_fin N, ← Finset.card_univ, hpart]
  exact (Finset.card_biUnion hdisj).symm

/-- If `∑ a, comp a ≠ N`, no length-`N` sequence can have composition `comp`, so
`constCompWords N comp = ∅`. -/
lemma constCompWords_eq_empty_of_sum_ne {A N : ℕ} {comp : Fin A → ℕ}
    (hne : ∑ a : Fin A, comp a ≠ N) :
    constCompWords N comp = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_constCompWords] at hx
  have hsum : ∑ a : Fin A, comp a = N := by
    calc
      ∑ a : Fin A, comp a
        = ∑ a : Fin A, (Finset.univ.filter fun i : Fin N ↦ x i = a).card :=
          Finset.sum_congr rfl fun a _ ↦ (hx a).symm
      _ = N := sum_card_fiber_eq x
  exact hne hsum

private lemma card_filter_finSucc_eq {A N : ℕ} (a₀ b : Fin A) (y : Fin N → Fin A) :
    (Finset.univ.filter fun i : Fin (N + 1) ↦ (Fin.cons a₀ y : Fin (N + 1) → Fin A) i = b).card =
      (if a₀ = b then 1 else 0) + (Finset.univ.filter fun j : Fin N ↦ y j = b).card := by
  rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, Finset.card_filter]

private lemma multinomial_univ_succ {A : ℕ} (comp : Fin A → ℕ) (hpos : ∃ a, 1 ≤ comp a) :
    Nat.multinomial Finset.univ comp =
      ∑ a ∈ Finset.univ.filter fun a : Fin A ↦ 1 ≤ comp a,
        Nat.multinomial Finset.univ (Function.update comp a (comp a - 1)) := by
  set S := ∑ a : Fin A, comp a
  obtain ⟨a₀, ha₀⟩ := hpos
  have hS_pos : 1 ≤ S :=
    ha₀.trans (Finset.single_le_sum (f := comp) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a₀))
  have hden_pos : 0 < ∏ a : Fin A, Nat.factorial (comp a) :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hden_pos ?_
  have hlhs : (∏ a : Fin A, Nat.factorial (comp a)) * Nat.multinomial Finset.univ comp =
      Nat.factorial S :=
    Nat.multinomial_spec Finset.univ comp
  have hsum_upd : ∀ a ∈ Finset.univ.filter fun a : Fin A ↦ 1 ≤ comp a,
      ∑ b : Fin A, Function.update comp a (comp a - 1) b = S - 1 := fun a ha ↦ by
    have h1 : ∑ b : Fin A, Function.update comp a (comp a - 1) b + 1 = ∑ b : Fin A, comp b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ comp (Finset.mem_univ a), Function.update_self]
      have hrest : ∑ b ∈ Finset.univ.erase a, Function.update comp a (comp a - 1) b =
          ∑ b ∈ Finset.univ.erase a, comp b :=
        Finset.sum_congr rfl fun b hb ↦ Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
      rw [hrest]
      have hca : 1 ≤ comp a := (Finset.mem_filter.mp ha).2
      omega
    change _ = (∑ b : Fin A, comp b) - 1
    omega
  have hterm : ∀ a ∈ Finset.univ.filter fun a : Fin A ↦ 1 ≤ comp a,
      (∏ b : Fin A, Nat.factorial (comp b)) *
          Nat.multinomial Finset.univ (Function.update comp a (comp a - 1)) =
        comp a * Nat.factorial (S - 1) := fun a ha ↦ by
    have hca : 1 ≤ comp a := (Finset.mem_filter.mp ha).2
    have hprod_b : ∏ b : Fin A, Nat.factorial (comp b) =
        comp a * ∏ b : Fin A, Nat.factorial (Function.update comp a (comp a - 1) b) := by
      rw [← Finset.mul_prod_erase _ (fun b ↦ Nat.factorial (comp b)) (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ (fun b ↦ Nat.factorial (Function.update comp a (comp a - 1) b))
          (Finset.mem_univ a),
        Function.update_self]
      have hrest : ∏ b ∈ Finset.univ.erase a,
          Nat.factorial (Function.update comp a (comp a - 1) b) =
          ∏ b ∈ Finset.univ.erase a, Nat.factorial (comp b) :=
        Finset.prod_congr rfl fun b hb ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      have hfac : Nat.factorial (comp a) = comp a * Nat.factorial (comp a - 1) := by
        rw [show comp a = (comp a - 1) + 1 by omega, Nat.factorial_succ, Nat.add_sub_cancel]
      rw [hrest, hfac, mul_assoc]
    calc
      (∏ b : Fin A, Nat.factorial (comp b)) *
          Nat.multinomial Finset.univ (Function.update comp a (comp a - 1))
        = comp a * ((∏ b : Fin A, Nat.factorial (Function.update comp a (comp a - 1) b)) *
            Nat.multinomial Finset.univ (Function.update comp a (comp a - 1))) := by
          rw [hprod_b, mul_assoc]
      _ = comp a * Nat.factorial (S - 1) := by
          rw [Nat.multinomial_spec Finset.univ (Function.update comp a (comp a - 1)),
            hsum_upd a ha]
  have hsum_comp : ∑ a ∈ Finset.univ.filter fun a : Fin A ↦ 1 ≤ comp a, comp a = S := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by
      split_ifs with h
      · rfl
      · omega
  rw [hlhs, Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_comp,
    show S = (S - 1) + 1 by omega, Nat.factorial_succ, Nat.add_sub_cancel]

/-- Exact multinomial cardinality of `constCompWords N comp` whenever `∑ a, comp a = N`. -/
theorem card_constCompWords {A N : ℕ} (comp : Fin A → ℕ) (hsum : ∑ a : Fin A, comp a = N) :
    (constCompWords N comp).card = Nat.multinomial Finset.univ comp := by
  induction N generalizing comp with
  | zero =>
    have hcomp0 : comp = 0 := by
      ext a
      have hle : comp a ≤ ∑ b : Fin A, comp b :=
        Finset.single_le_sum (f := comp) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      simp only [Pi.zero_apply]
      omega
    subst hcomp0
    have huniv : constCompWords 0 (0 : Fin A → ℕ) = Finset.univ := by
      ext x
      simp only [mem_constCompWords, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
        Pi.zero_apply, implies_true, Finset.mem_univ]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
    simp only [Nat.multinomial, Finset.sum_const_zero, Nat.factorial_zero, Pi.zero_apply,
      Finset.prod_const_one, Nat.div_one]
  | succ N ih =>
    have hex : ∃ a : Fin A, 1 ≤ comp a := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ a : Fin A, comp a = 0 := Finset.sum_eq_zero fun a _ ↦ by
        have ha := hnone a
        omega
      omega
    let Apos := Finset.univ.filter fun a : Fin A ↦ 1 ≤ comp a
    let consFn : Fin A → (Fin N → Fin A) → (Fin (N + 1) → Fin A) := fun a y ↦ Fin.cons a y
    let piece : Fin A → Finset (Fin (N + 1) → Fin A) := fun a ↦
      (constCompWords N (Function.update comp a (comp a - 1))).image (consFn a)
    have hpart : constCompWords (N + 1) comp = Apos.biUnion piece := by
      ext x
      simp only [mem_constCompWords, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image, Apos, piece, consFn]
      constructor
      · intro hx
        have hx0_pos : 1 ≤ comp (x 0) := by
          rw [← hx (x 0)]
          exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        refine ⟨x 0, hx0_pos, Fin.tail x, fun b ↦ ?_, Fin.cons_self_tail x⟩
        have hcf := card_filter_finSucc_eq (x 0) b (Fin.tail x)
        rw [Fin.cons_self_tail] at hcf
        have hxb := hx b
        by_cases hbx : x 0 = b
        · subst hbx
          simp only [↓reduceIte, Function.update_self] at hcf ⊢
          omega
        · simp only [hbx, ↓reduceIte, zero_add, Function.update_of_ne (Ne.symm hbx)] at hcf ⊢
          omega
      · rintro ⟨a, ha, y, hy, rfl⟩ b
        rw [card_filter_finSucc_eq a b y, hy b]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, Function.update_self]
          omega
        · simp only [hab, ↓reduceIte, zero_add, Function.update_of_ne (Ne.symm hab)]
    have hdisj : (Apos : Set (Fin A)).PairwiseDisjoint piece := by
      intro a _ b _ hab
      change Disjoint (piece a) (piece b)
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_image, piece] at hxa hxb
      obtain ⟨y₁, _, rfl⟩ := hxa
      obtain ⟨y₂, _, hy⟩ := hxb
      have h0 : consFn b y₂ 0 = consFn a y₁ 0 := congrArg (· 0) hy
      simp only [consFn, Fin.cons_zero] at h0
      exact hab h0.symm
    have hcons_inj : ∀ a : Fin A, Function.Injective (consFn a) := by
      intro a y₁ y₂ h
      ext j
      have hj : consFn a y₁ j.succ = consFn a y₂ j.succ := congrArg (· j.succ) h
      simp only [consFn, Fin.cons_succ] at hj
      exact congrArg Fin.val hj
    have hcard_piece : ∀ a ∈ Apos,
        (piece a).card = Nat.multinomial Finset.univ (Function.update comp a (comp a - 1)) := by
      intro a ha
      have hca : 1 ≤ comp a := (Finset.mem_filter.mp ha).2
      have hsum_upd : ∑ b : Fin A, Function.update comp a (comp a - 1) b = N := by
        have h1 : ∑ b : Fin A, Function.update comp a (comp a - 1) b + 1 = ∑ b : Fin A, comp b := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ comp (Finset.mem_univ a), Function.update_self]
          have hrest : ∑ b ∈ Finset.univ.erase a, Function.update comp a (comp a - 1) b =
              ∑ b ∈ Finset.univ.erase a, comp b :=
            Finset.sum_congr rfl fun b hb ↦ Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
          rw [hrest]
          omega
        omega
      rw [Finset.card_image_of_injective _ (hcons_inj a), ih _ hsum_upd]
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_piece,
      multinomial_univ_succ comp hex]

/-- In the binary case `A = 2` with counts `![n₀, n₁]`, `constCompWords (n₀ + n₁) ![n₀, n₁]` has
cardinality `(n₀ + n₁).choose n₁`. -/
theorem card_constCompWords_finTwo (n₀ n₁ : ℕ) :
    (constCompWords (n₀ + n₁) ![n₀, n₁]).card = (n₀ + n₁).choose n₁ := by
  have hsum : ∑ a : Fin 2, (![n₀, n₁] : Fin 2 → ℕ) a = n₀ + n₁ := by
    rw [Fin.sum_univ_two]
    rfl
  rw [card_constCompWords ![n₀, n₁] hsum]
  have hden : 0 < Nat.factorial n₀ * Nat.factorial n₁ :=
    Nat.mul_pos (Nat.factorial_pos n₀) (Nat.factorial_pos n₁)
  refine Nat.eq_of_mul_eq_mul_left hden ?_
  have hmult : (∏ a : Fin 2, Nat.factorial (![n₀, n₁] a)) *
      Nat.multinomial Finset.univ ![n₀, n₁] =
      Nat.factorial (∑ a : Fin 2, ![n₀, n₁] a) := Nat.multinomial_spec Finset.univ ![n₀, n₁]
  rw [Fin.prod_univ_two, hsum] at hmult
  change (Nat.factorial n₀ * Nat.factorial n₁) * Nat.multinomial Finset.univ ![n₀, n₁] =
    Nat.factorial (n₀ + n₁) at hmult
  rw [hmult]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n₁ n₀)
  rw [Nat.add_sub_cancel] at hchoose
  linarith

/-- Explicit equivalence between binary constant-composition functions
`constCompWords (n₀ + n₁) ![n₀, n₁]` and list-based constant-weight words
`constWeightWords (n₀ + n₁) n₁`. -/
def constCompWordsFinTwoEquivConstWeight (n₀ n₁ : ℕ) :
    {x : Fin (n₀ + n₁) → Fin 2 // x ∈ constCompWords (n₀ + n₁) ![n₀, n₁]} ≃
      {w : List (Fin 2) // w ∈ constWeightWords (n₀ + n₁) n₁} where
  toFun x := ⟨List.ofFn x.val, by
    rw [mem_constWeightWords, List.length_ofFn, List.count_ofFn]
    refine ⟨rfl, ?_⟩
    have hx1 := (mem_constCompWords.mp x.property) 1
    simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using hx1⟩
  invFun w :=
    ⟨fun i ↦ w.val.get ⟨i.val, (mem_constWeightWords.mp w.property).1.symm ▸ i.isLt⟩, by
      have hlen : w.val.length = n₀ + n₁ := (mem_constWeightWords.mp w.property).1
      have hcnt1 : w.val.count 1 = n₁ := (mem_constWeightWords.mp w.property).2
      rw [mem_constCompWords]
      intro a
      let f : Fin (n₀ + n₁) → Fin 2 := fun i ↦ w.val.get ⟨i.val, hlen.symm ▸ i.isLt⟩
      have hof : List.ofFn f = w.val := by
        refine List.ext_getElem? fun k ↦ ?_
        rw [List.getElem?_ofFn]
        split_ifs with hk
        · have hk' : k < w.val.length := hlen.symm ▸ hk
          rw [List.getElem?_eq_getElem hk']
          rfl
        · exact (List.getElem?_eq_none (hlen.symm ▸ Nat.not_lt.mp hk)).symm
      have h1 : (Finset.univ.filter fun i : Fin (n₀ + n₁) ↦ f i = 1).card = n₁ := by
        have hc := List.count_ofFn f 1
        rw [hof, hcnt1] at hc
        exact hc.symm
      fin_cases a
      · have hsum := sum_card_fiber_eq f
        rw [Fin.sum_univ_two] at hsum
        change (Finset.univ.filter fun i : Fin (n₀ + n₁) ↦ f i = 0).card = n₀
        omega
      · exact h1⟩
  left_inv x := Subtype.ext (funext fun i ↦ by
    simp only [List.get_eq_getElem, List.getElem_ofFn])
  right_inv w := Subtype.ext (by
    have hlen : w.val.length = n₀ + n₁ := (mem_constWeightWords.mp w.property).1
    refine List.ext_getElem? fun k ↦ ?_
    rw [List.getElem?_ofFn]
    split_ifs with hk
    · have hk' : k < w.val.length := hlen.symm ▸ hk
      rw [List.getElem?_eq_getElem hk']
      rfl
    · exact (List.getElem?_eq_none (hlen.symm ▸ Nat.not_lt.mp hk)).symm)

/-- Forward evaluation of `constCompWordsFinTwoEquivConstWeight`. -/
@[simp] lemma constCompWordsFinTwoEquivConstWeight_apply (n₀ n₁ : ℕ)
    (x : {x : Fin (n₀ + n₁) → Fin 2 // x ∈ constCompWords (n₀ + n₁) ![n₀, n₁]}) :
    (constCompWordsFinTwoEquivConstWeight n₀ n₁ x : List (Fin 2)) = List.ofFn x.val := by
  rfl

/-- Inverse evaluation of `constCompWordsFinTwoEquivConstWeight`. -/
@[simp] lemma constCompWordsFinTwoEquivConstWeight_symm_apply (n₀ n₁ : ℕ)
    (w : {w : List (Fin 2) // w ∈ constWeightWords (n₀ + n₁) n₁}) (i : Fin (n₀ + n₁)) :
    ((constCompWordsFinTwoEquivConstWeight n₀ n₁).symm w).val i =
      w.val.get ⟨i.val, (mem_constWeightWords.mp w.property).1.symm ▸ i.isLt⟩ := by
  rfl

end ConstCompWords

section DyadicVal

/-- Dyadic rational value `d(v) = ∑ i : Fin k, v i * 2 ^ (-(i + 1))` of a `k`-bit string
`v : Fin k → Fin 2` in `[0, 1)`. -/
noncomputable def dyadicVal {k : ℕ} (v : Fin k → Fin 2) : ℝ :=
  ∑ i : Fin k, ((v i : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (i.val + 1)

/-- Definitional unfolding of `InformationTheory.dyadicVal`. -/
lemma dyadicVal_def {k : ℕ} (v : Fin k → Fin 2) :
    dyadicVal v = ∑ i : Fin k, ((v i : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (i.val + 1) := by
  rfl

/-- The dyadic value of the empty `0`-bit word is `0`. -/
@[simp, grind =] lemma dyadicVal_zero (v : Fin 0 → Fin 2) : dyadicVal v = 0 := by
  simp only [dyadicVal_def, Finset.univ_eq_empty, Finset.sum_empty]

/-- Every dyadic value `dyadicVal v` is nonnegative. -/
lemma dyadicVal_nonneg {k : ℕ} (v : Fin k → Fin 2) : 0 ≤ dyadicVal v := by
  rw [dyadicVal_def]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- Sharp upper bound `dyadicVal v ≤ 1 - (2 : ℝ)⁻¹ ^ k` for every `k`-bit word `v`. -/
lemma dyadicVal_le_one_sub {k : ℕ} (v : Fin k → Fin 2) :
    dyadicVal v ≤ 1 - (2 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => simp only [dyadicVal_zero, pow_zero, sub_self, le_refl]
  | succ k ih =>
    rw [dyadicVal_def, Fin.sum_univ_castSucc]
    have hhead : ∑ i : Fin k, ((v i.castSucc : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (i.castSucc.val + 1) ≤
        1 - (2 : ℝ)⁻¹ ^ k := by
      simpa only [dyadicVal_def, Fin.val_castSucc] using ih (fun i ↦ v i.castSucc)
    have hvk : ((v (Fin.last k) : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.mp (v (Fin.last k)).isLt
    have hlast : ((v (Fin.last k) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ ((Fin.last k).val + 1) ≤
        (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [Fin.val_last]
      exact mul_le_of_le_one_left (by positivity) hvk
    linarith [show (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) by ring]

/-- Every dyadic value `dyadicVal v` lies strictly below `1`. -/
lemma dyadicVal_lt_one {k : ℕ} (v : Fin k → Fin 2) : dyadicVal v < 1 :=
  (dyadicVal_le_one_sub v).trans_lt (sub_lt_self 1 (by positivity))

/-- Exact big-endian integer identity:
`dyadicVal v = (bitsToNat (List.ofFn v) : ℝ) * (2 : ℝ)⁻¹ ^ k`. -/
lemma dyadicVal_eq_bitsToNat_mul {k : ℕ} (v : Fin k → Fin 2) :
    dyadicVal v = (bitsToNat (List.ofFn v) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => simp only [dyadicVal_zero, List.ofFn_zero, bitsToNat_nil, CharP.cast_eq_zero,
      pow_zero, mul_one]
  | succ k ih =>
    rw [dyadicVal_def, Fin.sum_univ_castSucc, List.ofFn_succ', List.concat_eq_append,
      bitsToNat_append_singleton]
    have hhead : ∑ i : Fin k, ((v i.castSucc : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (i.castSucc.val + 1) =
        (bitsToNat (List.ofFn fun i : Fin k ↦ v i.castSucc) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
      simpa only [dyadicVal_def, Fin.val_castSucc] using ih (fun i ↦ v i.castSucc)
    rw [hhead, Fin.val_last]
    push_cast
    ring

/-- Strict monotonicity of `dyadicVal` with respect to the lexicographic order on `Fin k → Fin 2`:
if `v` and `w` agree on all coordinates `< i` and `v i < w i`, then `dyadicVal v < dyadicVal w`. -/
lemma dyadicVal_lt_of_lex {k : ℕ} {v w : Fin k → Fin 2} (i : Fin k)
    (heq : ∀ j : Fin k, j < i → v j = w j) (hlt : v i < w i) :
    dyadicVal v < dyadicVal w := by
  have hvi0 : v i = 0 := by
    have h1 := (v i).isLt
    have h2 := (w i).isLt
    have hlt' : (v i).val < (w i).val := hlt
    exact Fin.ext (by omega)
  have hwi1 : w i = 1 := by
    have h1 := (v i).isLt
    have h2 := (w i).isLt
    have hlt' : (v i).val < (w i).val := hlt
    exact Fin.ext (by omega)
  let r := k - (i.val + 1)
  have hkr : i.val + 1 + r = k := Nat.add_sub_of_le i.isLt
  let e : Fin (i.val + 1 + r) ≃ Fin k := finCongr hkr
  have hdecomp : ∀ u : Fin k → Fin 2,
      dyadicVal u =
        (∑ j : Fin i.val, ((u ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^
            (j.val + 1)) +
          ((u i : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (i.val + 1) +
          (2 : ℝ)⁻¹ ^ (i.val + 1) *
            dyadicVal (fun t : Fin r ↦ u ⟨i.val + 1 + t.val, by omega⟩) := by
    intro u
    rw [dyadicVal_def, ← e.sum_comp, Fin.sum_univ_add (a := i.val + 1) (b := r),
      Fin.sum_univ_castSucc (n := i.val)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : e (Fin.castAdd r j.castSucc) = ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ :=
        Fin.ext (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc])
      rw [hj]
    · have hi' : e (Fin.castAdd r (Fin.last i.val)) = i :=
        Fin.ext (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_last])
      rw [hi']
    · rw [dyadicVal_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht : e (Fin.natAdd (i.val + 1) t) = ⟨i.val + 1 + t.val, by omega⟩ :=
        Fin.ext (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd])
      rw [ht]
      rw [show i.val + 1 + t.val + 1 = (i.val + 1) + (t.val + 1) by omega, pow_add]
      ring
  rw [hdecomp v, hdecomp w]
  have hpre :
      ∑ j : Fin i.val, ((v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j.val + 1) =
      ∑ j : Fin i.val, ((w ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j.val +
          1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heq ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ j.isLt]
  have htail_v : dyadicVal (fun t : Fin r ↦ v ⟨i.val + 1 + t.val, by omega⟩) < 1 :=
    dyadicVal_lt_one _
  have htail_w : 0 ≤ dyadicVal (fun t : Fin r ↦ w ⟨i.val + 1 + t.val, by omega⟩) :=
    dyadicVal_nonneg _
  rw [hpre, hvi0, hwi1]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_mul, add_zero, Fin.val_one]
  nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (i.val + 1) by positivity]

/-- Pointwise strict monotonicity of `dyadicVal` on `Fin k → Fin 2`. -/
lemma dyadicVal_strictMono {k : ℕ} : StrictMono (dyadicVal (k := k)) := by
  intro v w hvw
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hvw
  have hex : ∃ i : Fin k, v i ≠ w i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let i := Finset.min' (Finset.univ.filter fun j : Fin k ↦ v j ≠ w j)
    (let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  have hi_mem : i ∈ Finset.univ.filter fun j : Fin k ↦ v j ≠ w j := Finset.min'_mem _ _
  have hi_ne : v i ≠ w i := (Finset.mem_filter.mp hi_mem).2
  have hi_lt : v i < w i := lt_of_le_of_ne (hle i) hi_ne
  refine dyadicVal_lt_of_lex i (fun j hj ↦ ?_) hi_lt
  by_contra hj_ne
  have hj_ge : i ≤ j :=
    Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩)
  exact not_lt_of_ge hj_ge hj

/-- Any two distinct `k`-bit strings `v ≠ w` have dyadic values separated by at least
`(2 : ℝ)⁻¹ ^ k`. -/
lemma abs_sub_dyadicVal_ge_of_ne {k : ℕ} {v w : Fin k → Fin 2} (hne : v ≠ w) :
    (2 : ℝ)⁻¹ ^ k ≤ |dyadicVal v - dyadicVal w| := by
  rw [dyadicVal_eq_bitsToNat_mul v, dyadicVal_eq_bitsToNat_mul w, ← sub_mul, abs_mul,
    abs_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity)]
  have hnat_ne : bitsToNat (List.ofFn v) ≠ bitsToNat (List.ofFn w) := by
    intro heq
    apply hne
    have hlen : (List.ofFn v).length = (List.ofFn w).length := by
      simp only [List.length_ofFn]
    have hlist : List.ofFn v = List.ofFn w := by
      rw [← natToBits_bitsToNat (List.ofFn v), ← natToBits_bitsToNat (List.ofFn w), hlen, heq]
    exact List.ofFn_injective hlist
  have habs : (1 : ℝ) ≤ |(bitsToNat (List.ofFn v) : ℝ) - (bitsToNat (List.ofFn w) : ℝ)| := by
    rcases lt_or_gt_of_ne hnat_ne with h | h
    · have h1 : (bitsToNat (List.ofFn v) : ℝ) + 1 ≤ (bitsToNat (List.ofFn w) : ℝ) := by
        exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : (bitsToNat (List.ofFn w) : ℝ) + 1 ≤ (bitsToNat (List.ofFn v) : ℝ) := by
        exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  calc
    (2 : ℝ)⁻¹ ^ k = 1 * (2 : ℝ)⁻¹ ^ k := (one_mul _).symm
    _ ≤ |(bitsToNat (List.ofFn v) : ℝ) - (bitsToNat (List.ofFn w) : ℝ)| * (2 : ℝ)⁻¹ ^ k :=
      mul_le_mul_of_nonneg_right habs (by positivity)

/-- `InformationTheory.dyadicVal` is injective on `Fin k → Fin 2`. -/
lemma dyadicVal_inj {k : ℕ} : Function.Injective (dyadicVal (k := k)) := by
  intro v w heq
  by_contra hne
  have hsep := abs_sub_dyadicVal_ge_of_ne hne
  rw [heq, sub_self, abs_zero] at hsep
  linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]

/-- Every half-open subinterval `[b, b + w) ⊆ [0, 1)` of width `w ≥ 2 ^ (-k)` contains `dyadicVal v`
for some `k`-bit binary word `v : Fin k → Fin 2`. -/
theorem exists_dyadicVal_mem_Ico_of_two_pow_inv_le {b w : ℝ} {k : ℕ}
    (hb : 0 ≤ b) (hbw : b + w ≤ 1) (hw : (2 : ℝ)⁻¹ ^ k ≤ w) :
    ∃ v : Fin k → Fin 2, dyadicVal v ∈ Set.Ico b (b + w) := by
  let m : ℕ := Nat.ceil ((2 : ℝ) ^ k * b)
  have hm_ge : (2 : ℝ) ^ k * b ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt_add : (m : ℝ) < (2 : ℝ) ^ k * b + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by positivity) hb)
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ k * w := by
    have hmul := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    rwa [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow] at hmul
  have hm_lt_pow : m < 2 ^ k := by
    have hlt_real : (m : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    exact_mod_cast hlt_real
  let bs : List (Fin 2) := natToBits k m
  let v : Fin k → Fin 2 := fun i ↦ bs.get ⟨i.val, (length_natToBits k m).symm ▸ i.isLt⟩
  have hof : List.ofFn v = bs := by
    refine List.ext_getElem? fun j ↦ ?_
    rw [List.getElem?_ofFn]
    split_ifs with hj
    · have hj' : j < bs.length := (length_natToBits k m).symm ▸ hj
      rw [List.getElem?_eq_getElem hj']
      rfl
    · exact (List.getElem?_eq_none ((length_natToBits k m).symm ▸ Nat.not_lt.mp hj)).symm
  have hdv : dyadicVal v = (m : ℝ) * (2 : ℝ)⁻¹ ^ k := by
    rw [dyadicVal_eq_bitsToNat_mul, hof, bitsToNat_natToBits_of_lt hm_lt_pow]
  refine ⟨v, Set.mem_Ico.mpr ⟨?_, ?_⟩⟩
  · rw [hdv]
    have hmul := mul_le_mul_of_nonneg_right hm_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
    rwa [mul_comm ((2 : ℝ) ^ k) b, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at hmul
  · rw [hdv]
    have hlt_sum : (m : ℝ) < (2 : ℝ) ^ k * (b + w) := by linarith
    have hmul := mul_lt_mul_of_pos_right hlt_sum (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)
    rwa [mul_comm ((2 : ℝ) ^ k) (b + w), mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at hmul

/-- Variable-length arithmetic coding bound: for any half-open subinterval `[b, b + w) ⊆ [0, 1)` of
positive width `0 < w`, setting `k = ⌈-log₂ w⌉₊` yields a `k`-bit binary word `v : Fin k → Fin 2`
with `dyadicVal v ∈ [b, b + w)`. -/
theorem exists_dyadicVal_mem_Ico_natCeil_neg_logb {b w : ℝ}
    (hb : 0 ≤ b) (hw : 0 < w) (hbw : b + w ≤ 1) :
    ∃ v : Fin ⌈-Real.logb 2 w⌉₊ → Fin 2, dyadicVal v ∈ Set.Ico b (b + w) := by
  refine exists_dyadicVal_mem_Ico_of_two_pow_inv_le hb hbw ?_
  set k := ⌈-Real.logb 2 w⌉₊
  have hk_ge : -Real.logb 2 w ≤ (k : ℝ) := Nat.le_ceil (-Real.logb 2 w)
  have hlog_ge : -(k : ℝ) ≤ Real.logb 2 w := by linarith
  have hrpow := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hw).mp hlog_ge
  rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow] at hrpow

end DyadicVal

section Witnesses

/-- Positive witness: binary constant-composition space for `[3, 2]` has cardinality `10`, and
`![1, 0, 0, 1, 0]` belongs to `constCompWords 5 ![3, 2]`. -/
theorem constCompWords_three_two_witness :
    (constCompWords 5 ![3, 2]).card = 10 ∧
      (![1, 0, 0, 1, 0] : Fin 5 → Fin 2) ∈ constCompWords 5 ![3, 2] := by
  refine ⟨by rw [show (5 : ℕ) = 3 + 2 by rfl, card_constCompWords_finTwo]; decide, ?_⟩
  decide

/-- Positive witness for `dyadicVal`: for `v = ![1, 1, 0]`, `dyadicVal v = 3 / 4 < 1`, and distinct
`3`-bit strings `![1, 1, 0]` and `![1, 1, 1]` are separated by `1 / 8`. -/
theorem dyadicVal_three_bits_witness :
    dyadicVal (![1, 1, 0] : Fin 3 → Fin 2) = 3 / 4 ∧
      dyadicVal (![1, 1, 0] : Fin 3 → Fin 2) < 1 ∧
      (2 : ℝ)⁻¹ ^ 3 ≤
        |dyadicVal (![1, 1, 0] : Fin 3 → Fin 2) - dyadicVal (![1, 1, 1] : Fin 3 → Fin 2)| := by
  refine ⟨?_, dyadicVal_lt_one _, abs_sub_dyadicVal_ge_of_ne (by decide)⟩
  rw [dyadicVal_def, Fin.sum_univ_three]
  norm_num

/-- Sharpness witness: when `∑ a, comp a ≠ N`, `constCompWords N comp = ∅`. -/
theorem constCompWords_sum_mismatch_witness :
    constCompWords 4 ![3, 2] = ∅ :=
  constCompWords_eq_empty_of_sum_ne (by decide)

end Witnesses

end InformationTheory
